import Saved

namespace Tig.Probe

-- What prepare can do after the writer chooses its target ID.
-- These cases retain the exact bytes requested, including a cache hit.
def Review (dir : UInt32) (v : View) (b : Batch) (r : Row) (g : Option String)
    (t : Trace) (out : Result Proposal) :=
  (validRef r.name = false ∧ t = [] ∧ out = .error "invalid ref") ∨
  (validRef r.name = true ∧
    ((∃ e, out = .error e ∧ Decoded dir b r.next readSnapshot t (.error e)) ∨
     ∃ s, Decoded dir b r.next readSnapshot t (.ok s) ∧
       match check v.log (r.attach s) g with
       | .accept => ∃ p, out = .ok p ∧ p.prior = v ∧ p.row = r ∧ p.batch = b ∧
           p.target = s ∧ p.guardID = g
       | .conflict => out = .error "conflict"
       | .invalid => out = .error "invalid publication"))

attribute [local instance] probeLaws

theorem review {dir v b r g t out}
    (h : Script.Runs ((prepare v b r g).run dir) t out) : Review dir v b r g t out := by
  unfold prepare at h
  split at h
  · next invalid => cases h; exact .inl ⟨by simpa using invalid,rfl,rfl⟩
  · next valid =>
    refine .inr ⟨by simpa using valid,?_⟩
    simp only [pure_bind] at h
    rcases split_any h with ⟨e,eq,bad⟩ | ⟨s,left,right,rfl,good,done⟩
    · exact .inl ⟨e,eq,decoded bad⟩
    have read : Decoded dir b r.next readSnapshot left (.ok s) := decoded good
    split at done <;> rename_i eq <;> cases done <;> rw [List.append_nil] <;>
      refine .inr ⟨s,read,?_⟩ <;> simp only [eq]
    · exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- All failure branches stop exactly at the specified stage. An unequal
-- required ID forbids even a target read for the final review.
def Guarded (dir : UInt32) (v : View) (name id : String) (g : Option String)
    (pending : Batch) (key : String) (t : Trace) (out : Result Proposal) :=
  if g.any (· != key) then t = [] ∧ out = .error "conflict"
  else Review dir v pending ⟨name,id,key⟩ g t out

def Submitted (dir : UInt32) (v : View) (name id other : String) (g : Option String)
    (b : Batch) (tree : Entries) (dirty : Dirty) (t : Trace) (out : Result Proposal) :=
  (∃ e, out = .error e ∧ FailedBucket dir tree b dirty t e) ∨
  ∃ updated more staged rest,
    let sorted := sortedByKey updated
    let bytes := snapshot ⟨id,other,sorted⟩
    t = staged ++ rest ∧ Saved dir tree b dirty staged updated more ∧
      ((∃ e, out = .error e ∧ Children dir more buckets sorted rest (some e)) ∨
       ∃ checks tail, rest = checks ++ tail ∧ Children dir more buckets sorted checks none ∧
         ((∃ e, out = .error e ∧ Refused dir more bytes tail e) ∨
          ∃ pending calls last, tail = calls ++ last ∧
            Numbered.Trial.Ran dir ⟨more,bytes,address bytes,calls,pending⟩ ∧
            Guarded dir v name id g pending (address bytes) last out))

def EditTrace (dir : UInt32) (v : View) (name id other : String) (g : Option String)
    (b : Batch) (changes : Changes) (t : Trace) (out : Result Proposal) :=
  (seen v.log id = false ∧ t = [] ∧ out = .error "unpublished snapshot") ∨
  (seen v.log id = true ∧
   ((∃ e, out = .error e ∧ Decoded dir [] id readSnapshot t (.error e)) ∨
    ∃ root loaded rest, t = loaded ++ rest ∧ Decoded dir [] id readSnapshot loaded (.ok root) ∧
      ((∃ e, out = .error e ∧ FailedInput dir b root.tree [] changes rest e) ∨
       ∃ cache fetched tail, rest = fetched ++ tail ∧ Prefetched dir b root.tree [] changes fetched cache ∧
         ((∃ e, rebuild root.tree cache changes = .error e ∧ tail = [] ∧ out = .error e) ∨
          ∃ dirty, rebuild root.tree cache changes = .ok dirty ∧
            Submitted dir v name id other g b root.tree dirty tail out))))

theorem edit_trace {dir v name id other g b changes t out}
    (h : Script.Runs ((View.edit v name id other g b changes).run dir) t out) :
    EditTrace dir v name id other g b changes t out := by
  unfold View.edit View.root at h
  split at h
  · next published =>
    refine .inr ⟨published,?_⟩
    rcases split_any h with ⟨e,eq,bad⟩ | ⟨root,loaded,rest,rfl,good,h⟩
    · exact .inl ⟨e,eq,decoded bad⟩
    refine .inr ⟨root,loaded,rest,rfl,decoded good,?_⟩
    rcases split_any h with ⟨e,eq,bad⟩ | ⟨cache,calls,tail,rfl,ok,h⟩
    · exact .inl ⟨e,eq,failed_input bad⟩
    refine .inr ⟨cache,calls,tail,rfl,collected ok,?_⟩
    cases built : rebuild root.tree cache changes with
    | error e =>
      rw [built] at h
      cases h
      exact .inl ⟨e,rfl,rfl,rfl⟩
    | ok dirty =>
      rw [built] at h
      refine .inr ⟨dirty,rfl,?_⟩
      rcases split_any h with ⟨_,_,bad⟩ | ⟨_,_,_,rfl,pureStep,h⟩
      · cases bad
      cases pureStep
      rcases split_any h with ⟨e,eq,bad⟩ | ⟨⟨tree,more⟩,staged,after,rfl,written,h⟩
      · exact .inl ⟨e,eq,failed_bucket bad⟩
      refine .inr ⟨tree,more,staged,after,rfl,saved written,?_⟩
      rcases split_any h with ⟨e,eq,bad⟩ | ⟨_,checks,tail,rfl,scan,h⟩
      · exact .inl ⟨e,eq,check_buckets bad⟩
      refine .inr ⟨checks,tail,rfl,check_buckets scan,?_⟩
      rcases split_any h with ⟨e,eq,bad⟩ | ⟨⟨key,pending⟩,attempt,last,rfl,ran,h⟩
      · exact .inl ⟨e,eq,refused bad⟩
      have hash := (Numbered.Trial.single ran).1
      subst key
      refine .inr ⟨pending,attempt,last,rfl,ran,?_⟩
      dsimp only at h
      unfold Guarded
      split at h
      · next wrong => rw [if_pos wrong]; cases h; exact ⟨rfl,rfl⟩
      · next agree => rw [if_neg agree]; exact review h
  · next missing =>
    cases h
    exact .inl ⟨Bool.eq_false_iff.mpr missing,rfl,rfl⟩

def Precheck (v : View) (name id : String) : Option String :=
  if !hexWord 64 id then some "invalid expected ID"
  else if head name v.log != some id then some "conflict" else none

def PatchTrace (dir : UInt32) (v : View) (name id : String) (parse : Unit → Result Patch)
    (t : Trace) (out : Result Proposal) : Prop :=
  match Precheck v name id with
  | some e => t = [] ∧ out = .error e
  | none =>
    match parse () with
    | .error e => t = [] ∧ out = .error e
    | .ok edits =>
      (∃ e, out = .error e ∧ FailedBlob dir [] edits t e) ∨
      ∃ (xs : List Numbered.Trial) (pending : Batch) (tail : Trace), t = xs.flatMap Numbered.Trial.calls ++ tail ∧
        Numbered.Trial.Series dir [] xs pending ∧ xs.map Numbered.Trial.raw = Numbered.Trial.blobs edits ∧
        EditTrace dir v name id "" none pending (Numbered.Trial.expected edits) tail out

theorem patch_trace {dir v name id parse t out}
    (h : Script.Runs ((View.patch v name id parse).run dir) t out) :
    PatchTrace dir v name id parse t out := by
  unfold View.patch View.expect at h
  unfold PatchTrace Precheck
  split at h
  · next bad => cases h; rw [if_pos bad]; exact ⟨rfl,rfl⟩
  · next valid =>
    rw [if_neg valid]
    split at h
    · next stale => cases h; rw [if_pos stale]; exact ⟨rfl,rfl⟩
    · next current =>
      rw [if_neg current]
      cases parsed : parse () with
      | error => rw [parsed] at h; cases h; exact ⟨rfl,rfl⟩
      | ok edits =>
        rw [parsed] at h
        simp only [pure_bind,lift] at h
        rcases split_any h with ⟨_,_,bad⟩ | ⟨_,_,_,rfl,parsedStep,h⟩
        · cases bad
        cases parsedStep
        rcases split_any h with ⟨e,eq,bad⟩ | ⟨⟨changes,pending⟩,left,tail,rfl,good,ending⟩
        · exact .inl ⟨e,eq,failed_blob bad⟩
        obtain ⟨rfl,xs,series,keys,rfl⟩ := Numbered.Trial.staged good
        exact .inr ⟨xs,pending,tail,rfl,series,keys,edit_trace ending⟩

-- Each manifest either consumes the rest of the trace with an
-- error, or passes its actual decoded entries to the next stage.
def Manifest (dir : UInt32) (v : View) (key : String) (t : Trace) (out : Result Proposal)
    (k : Entries → Trace → Prop) :=
  (∃ e, out = .error e ∧ Script.Runs ((v.entries key).run dir) t (.error e)) ∨
    ∃ items calls rest, t = calls ++ rest ∧ Script.Runs ((v.entries key).run dir) calls (.ok items) ∧
      k items rest

def MergeTrace (dir : UInt32) (v : View) (name id other : String) (g : Option String)
    (t : Trace) (out : Result Proposal) : Prop :=
  match Precheck v name id with
  | some e => t = [] ∧ out = .error e
  | none =>
    if g.any (fun key => !hexWord 64 key) then t = [] ∧ out = .error "invalid required ID"
    else match base v.log id other with
    | .error e => t = [] ∧ out = .error e
    | .ok shared =>
      Manifest dir v shared t out fun b afterBase =>
      Manifest dir v id afterBase out fun x afterLeft =>
      Manifest dir v other afterLeft out fun y afterRight =>
      match plan b x y with
      | .error e => afterRight = [] ∧ out = .error e
      | .ok changes => EditTrace dir v name id other g [] changes afterRight out

theorem merge_trace {dir v name id other g t out}
    (h : Script.Runs ((View.mergeInto v name id other g).run dir) t out) :
    MergeTrace dir v name id other g t out := by
  unfold View.mergeInto View.expect at h
  unfold MergeTrace Precheck
  split at h
  · next bad => cases h; rw [if_pos bad]; exact ⟨rfl,rfl⟩
  · next valid =>
    rw [if_neg valid]
    split at h
    · next stale => cases h; rw [if_pos stale]; exact ⟨rfl,rfl⟩
    · next current =>
      rw [if_neg current]
      simp only [pure_bind] at h
      split at h
      · next bad =>
        cases h
        simp [bad]
      · next good =>
        simp only [good] at h ⊢
        cases shared : base v.log id other with
        | error => rw [shared] at h; cases h; exact ⟨rfl,rfl⟩
        | ok key =>
          rw [shared] at h
          rcases split_any h with ⟨_,_,bad⟩ | ⟨_,_,_,rfl,first,a⟩
          · cases bad
          cases first
          rcases split_any a with ⟨e,eq,bad⟩ | ⟨b,read,tail,rfl,got,c⟩
          · exact .inl ⟨e,eq,bad⟩
          refine .inr ⟨b,read,tail,rfl,got,?_⟩
          rcases split_any c with ⟨e,eq,bad⟩ | ⟨x,left,more,rfl,one,d⟩
          · exact .inl ⟨e,eq,bad⟩
          refine .inr ⟨x,left,more,rfl,one,?_⟩
          rcases split_any d with ⟨e,eq,bad⟩ | ⟨y,right,rest,rfl,two,f⟩
          · exact .inl ⟨e,eq,bad⟩
          refine .inr ⟨y,right,rest,rfl,two,?_⟩
          dsimp only
          cases calculated : plan b x y with
          | error => rw [calculated] at f; cases f; exact ⟨rfl,rfl⟩
          | ok changes =>
            rw [calculated] at f
            rcases split_any f with ⟨_,_,bad⟩ | ⟨_,_,_,rfl,computed,ending⟩
            · cases bad
            cases computed
            exact edit_trace ending

end Tig.Probe

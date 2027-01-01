import Probe

namespace Tig

inductive Step where
  | cleanup | create | write (data : ByteArray) | flush | close | rename (leaf : String)
  | barrier (reason : String)
  deriving Repr

namespace Step

def request (dir tmp : UInt32) : Step → Request
  | .cleanup => ⟨.unlink, dir, utf8 "pending"⟩
  | .create => ⟨.create, dir, utf8 "pending"⟩
  | .write data => ⟨.write, tmp, data⟩
  | .flush => ⟨.sync, tmp, []⟩
  | .close => ⟨.close, tmp, []⟩
  | .rename leaf => ⟨.rename, dir, utf8 leaf⟩
  | .barrier _ => ⟨.sync, dir, []⟩

def reason : Step → String
  | .cleanup => "staging cleanup failed"
  | .create => "cannot stage file"
  | .write _ => "short write"
  | .flush => "file sync failed"
  | .close => "close failed"
  | .rename _ => "atomic rename failed"
  | .barrier e => e

def ok (r : Reply) : Step → Bool
  | .cleanup => r.errno == 0 || r.errno == 2
  | _ => r.errno == 0

def advance (tmp : UInt32) (r : Reply) : Step → UInt32
  | .create => r.value
  | _ => tmp

def ownsTemp : Step → Bool
  | .write _ | .flush => true
  | _ => false

def abort (tmp : UInt32) (s : Step) : Script (Result Unit) :=
  if s.ownsTemp then .ask ⟨.close,tmp,[]⟩ (fun _ => .done (.error s.reason))
  else .done (.error s.reason)

def play (dir tmp : UInt32) : List Step → Script (Result Unit)
  | [] => .done (.ok ())
  | s::ss => .ask (s.request dir tmp) fun r =>
    if s.ok r then play dir (s.advance tmp r) ss else s.abort tmp

def replaceRaw (leaf : String) (data : ByteArray) : List Step :=
  [.cleanup, .create, .write data, .flush, .close, .rename leaf]

def replace (leaf : String) (data : Bytes) : List Step :=
  [.cleanup, .create, .write (pack data), .flush, .close, .rename leaf]

def programRaw (batch : Batch) (journal : ByteArray) :=
  (batch.mergeSort (fun a b => a.1 ≤ b.1)).flatMap (fun x => replace x.1 x.2) ++
  [.barrier "object directory sync failed"] ++ replaceRaw "journal" journal ++
  [.barrier "uncertain commit, inspect history"]

def program (batch : Batch) (journal : Bytes) :=
  (batch.mergeSort (fun a b => a.1 ≤ b.1)).flatMap (fun x => replace x.1 x.2) ++
  [.barrier "object directory sync failed"] ++ replace "journal" journal ++
  [.barrier "uncertain commit, inspect history"]

theorem packed_program (batch : Batch) (raw : ByteArray) :
    program batch (unpack raw) = programRaw batch raw := by
  simp only [program,replace,pack_unpack]
  rfl

-- A completed prefix certifies each argument, return code and descriptor handoff.
inductive Completed (dir : UInt32) : UInt32 → List Step → Trace → UInt32 → Prop where
  | nil (tmp) : Completed dir tmp [] [] tmp
  | cons {tmp s r ss t last} : ok r s = true →
    Completed dir (advance tmp r s) ss t last →
    Completed dir tmp (s::ss) ((s.request dir tmp,r)::t) last

theorem acknowledged {dir tmp ss t} (run : Script.Runs (play dir tmp ss) t (.ok ())) :
    ∃ last, Completed dir tmp ss t last := by
  induction ss generalizing tmp t with
  | nil => cases run; exact ⟨_, .nil _⟩
  | cons s ss ih =>
    rw [play] at run
    cases run with
    | ask h =>
      dsimp only at h
      split at h
      · next good =>
        obtain ⟨last, tail⟩ := ih h
        exact ⟨last, .cons good tail⟩
      · unfold abort at h
        split at h
        · cases h with | ask h => cases h
        · cases h

theorem interrupted {dir tmp ss t e} (run : Script.Runs (play dir tmp ss) t (.error e)) :
    ∃ pre s rest before fd r tail, ss = pre ++ s :: rest ∧ Completed dir tmp pre before fd ∧
      t = before ++ (s.request dir fd,r)::tail ∧ s.ok r = false ∧
      Script.Runs (s.abort fd) tail (.error e) ∧ e = s.reason := by
  induction ss generalizing tmp t with
  | nil => cases run
  | cons s ss ih =>
    rw [play] at run
    cases run with
    | @ask _ _ r tail _ h =>
      dsimp only at h
      split at h
      · next good =>
        obtain ⟨pre,bad,rest,first,fd,q,last,es,done,eq,failed,stop,msg⟩ := ih h
        exact ⟨s::pre,bad,rest,(s.request dir tmp,r)::first,fd,q,last,by rw [es]; rfl,
               .cons good done, by rw [eq]; rfl, failed,stop,msg⟩
      · next bad =>
        refine ⟨[],s,ss,[],tmp,r,tail,rfl,.nil _,rfl,Bool.eq_false_iff.mpr bad,h,?_⟩
        unfold abort at h
        split at h
        · cases h with | ask h => cases h; rfl
        · cases h; rfl

theorem cut {dir tmp left right t last}
    (h : Completed dir tmp (left ++ right) t last) :
    ∃ before after fd, t = before ++ after ∧ Completed dir tmp left before fd ∧
      Completed dir fd right after last := by
  induction left generalizing t tmp with
  | nil => exact ⟨[],t,tmp,rfl,.nil _,h⟩
  | cons s ss ih =>
    cases h with
    | cons good more =>
      obtain ⟨a,b,c,eq,ok,rest⟩ := ih more
      exact ⟨_::a,b,c,by rw [eq]; rfl,.cons good ok,rest⟩

theorem barriers {dir batch bytes t}
    (run : Script.Runs (play dir 0 (program batch bytes)) t (.ok ())) :
    ∃ objects fd first journal last sync,
      t = objects ++ (⟨.sync,dir,[]⟩,first) :: (journal ++ [(⟨.sync,dir,[]⟩,sync)]) ∧
      first.errno = 0 ∧ Completed dir fd (replace "journal" bytes) journal last ∧
      sync.errno = 0 := by
  obtain ⟨last,h⟩ := acknowledged run
  unfold program at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨objects,_,fd,eq,_,tail⟩ := cut h
  cases tail with
  | @cons _ _ first _ _ _ good more =>
    obtain ⟨journal,_,tmp,split,done,rest⟩ := cut (left := replace "journal" bytes) (right := [.barrier "uncertain commit, inspect history"]) more
    cases rest with
    | @cons _ _ sync _ _ _ final empty =>
      cases empty
      exact ⟨objects,fd,first,journal,tmp,sync,by rw [eq,split]; rfl,
             eq_of_beq good,done,eq_of_beq final⟩

end Step
end Tig

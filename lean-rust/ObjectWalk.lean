import Invocation
import Planning

namespace Tig.Probe

-- Unlike a directory walk, every physical open here has a validated
-- object name. A cached object does not issue a request.
inductive ObjectWalk (dir : UInt32) : Trace → Prop where
  | still : ObjectWalk dir []
  | denied {key f tail} : hexWord 64 key = true → Reply.errno f ≠ 0 → ObjectWalk dir tail →
      ObjectWalk dir ((⟨.file,dir,utf8 key⟩,f)::tail)
  | opened {key f r cl tail} : hexWord 64 key = true → Reply.errno f = 0 → ObjectWalk dir tail →
      ObjectWalk dir ((⟨.file,dir,utf8 key⟩,f)::(⟨.read,f.value,[]⟩,r)::
        (⟨.close,f.value,[]⟩,cl)::tail)

inductive Loading (dir : UInt32) (key : String) : Trace → Request → Prop where
  | file : Loading dir key [] ⟨.file,dir,utf8 key⟩
  | read {f} : Reply.errno f = 0 →
      Loading dir key [(⟨.file,dir,utf8 key⟩,f)] ⟨.read,f.value,[]⟩
  | close {f r} : Reply.errno f = 0 →
      Loading dir key [(⟨.file,dir,utf8 key⟩,f),(⟨.read,f.value,[]⟩,r)] ⟨.close,f.value,[]⟩

def Active (dir : UInt32) (t : Trace) (q : Request) :=
  ∃ pre key current, t = pre ++ current ∧ ObjectWalk dir pre ∧
    hexWord 64 key = true ∧ Loading dir key current q

variable {dir : UInt32} {t u : Trace} {q : Request}

theorem ObjectWalk.walk (h : ObjectWalk dir t) : Walk dir t := by
  induction h with
  | still => exact .still
  | denied _ bad _ ih => exact .denied bad ih
  | opened _ good _ ih => exact .opened good ih

theorem ObjectWalk.join (h : ObjectWalk dir t) (more : ObjectWalk dir u) :
    ObjectWalk dir (t ++ u) := by
  induction h with
  | still => exact more
  | denied valid bad _ ih => exact .denied valid bad ih
  | opened valid good _ ih => exact .opened valid good ih

theorem Probed.objects {b key out} (h : Probed dir b key t out) : ObjectWalk dir t := by
  cases h with
  | invalid | cached => exact .still
  | missing _ valid _ absent => exact .denied valid (by rw [absent]; decide) .still
  | denied _ valid _ _ bad => exact .denied valid bad .still
  | opened _ _ _ valid _ good => exact .opened valid good .still

theorem Decoded.objects {α b key out} {parse : Bytes → Result α}
    (h : Decoded dir b key parse t out) : ObjectWalk dir t := by
  obtain ⟨_,read,_⟩ := h
  exact read.objects

theorem Active.prepend (past : ObjectWalk dir t) (now : Active dir u q) :
    Active dir (t ++ u) q := by
  obtain ⟨pre,key,current,rfl,earlier,valid,loading⟩ := now
  exact ⟨t ++ pre,key,current,(List.append_assoc ..).symm,past.join earlier,valid,loading⟩

theorem ObjectWalk.pending {reply rest}
    (h : ObjectWalk dir (t ++ (q,reply)::rest)) : Active dir t q := by
  generalize eq : t ++ (q,reply)::rest = all at h
  induction h generalizing t with
  | still => simp at eq
  | @denied key f tail valid bad _ ih =>
    cases t with
    | nil => cases eq; exact ⟨[],key,[],rfl,.still,valid,.file⟩
    | cons h t =>
      obtain ⟨rfl,same⟩ := List.cons.inj eq
      exact Active.prepend (ObjectWalk.denied valid bad .still) (ih same)
  | @opened key f r cl tail valid good _ ih =>
    cases t with
    | nil => cases eq; exact ⟨[],key,[],rfl,.still,valid,.file⟩
    | cons h t =>
      obtain ⟨rfl,first⟩ := List.cons.inj eq
      cases t with
      | nil => cases first; exact ⟨[],key,_,rfl,.still,valid,.read good⟩
      | cons h t =>
        obtain ⟨rfl,second⟩ := List.cons.inj first
        cases t with
        | nil => cases second; exact ⟨[],key,_,rfl,.still,valid,.close good⟩
        | cons h t =>
          obtain ⟨rfl,third⟩ := List.cons.inj second
          exact Active.prepend (ObjectWalk.opened valid good .still) (ih third)

def Objects {α} (p : Probe α) :=
  ∀ {dir t out}, Script.Runs (p.run dir) t out → ObjectWalk dir t

namespace Objects
variable {α β} {p : Probe α}

theorem done {a : α} : Objects (.done a) := by intro _ _ _ run; cases run; exact .still
theorem fail {e} : Objects (α := α) (.fail e) := by intro _ _ _ run; cases run; exact .still
theorem lift {r : Result α} : Objects (Probe.lift r) := by
  cases r
  · exact fail
  · exact done

theorem bind {k : α → Probe β} (first : Objects p) (later : ∀ a, Objects (k a)) :
    Objects (p >>= k) := by
  intro _ _ _ run
  rcases split_any run with ⟨_,_,bad⟩ | ⟨a,_,_,rfl,l,r⟩
  · exact first bad
  · exact (first l).join (later a r)

theorem pointed {reply} (safe : Objects p)
    (cut : Script.Partial (p.run dir) (t ++ [(q,reply)])) : Active dir t q := by
  obtain ⟨_,_,run⟩ := cut.extension
  rw [List.append_assoc,List.singleton_append] at run
  exact (safe run).pending

-- Choose a reply only for the structural extension of the free script.
-- No return, host progress or successful transfer is assumed.
theorem pending {w k v} (safe : Objects p)
    (h : Script.At (p.run dir) w t (.ask q k) v) :
    Active dir t q ∧ ∃ calls, Script.Issuances w t calls v := by
  have cut : Script.Partial (p.run dir) (t ++ [(q,⟨1,0,ByteArray.empty⟩)]) :=
    h.extend (.next (.stop _))
  exact ⟨safe.pointed cut,h.issued⟩

-- If a logical read does return, every interior physical read is on
-- the live descriptor. Earlier bytes are exactly the accumulated input.
theorem transfer {w k v fd pre buf reply rest result z} (safe : Objects p)
    (h : Script.At (p.run dir) w t (.ask ⟨.read,fd,[]⟩ k) v)
    (io : Script.Issued ⟨.read,fd,[]⟩ v (pre ++ (buf,reply)::rest) result z) :
    ∃ before key f u acc, ObjectWalk dir before ∧ hexWord 64 key = true ∧
      t = before ++ [(⟨.file,dir,utf8 key⟩,f)] ∧ f.errno = 0 ∧ f.value = fd ∧
      Script.During .read fd Transfer.input ByteArray.empty v pre acc u ∧
      unpack acc = Transfer.bytesIn pre ∧ buf = ByteArray.empty ∧
      Script.Direct .read fd u ((buf,reply)::rest) z := by
  obtain ⟨⟨before,key,_,rfl,prior,valid,active⟩,_⟩ := safe.pending h
  obtain ⟨u,acc,read⟩ := io.read_cut rfl
  cases active with
  | @read f opened => exact ⟨before,key,f,u,acc,prior,valid,rfl,opened,rfl,read⟩

attribute [local instance] probeLaws

theorem fold {op : β → α → Probe β} {xs : List α} {acc : β}
    (h : ∀ b a, Objects (op b a)) : Objects (xs.foldlM op acc) := by
  induction xs generalizing acc with
  | nil => exact done
  | cons a xs ih =>
    rw [List.foldlM_cons]
    exact bind (h _ _) fun _ => ih

theorem mapM {xs : List α} {k : α → Probe β} (h : ∀ a, Objects (k a)) :
    Objects (xs.mapM k) := by
  induction xs with
  | nil => exact done
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact bind (h a) fun _ => bind ih fun _ => done

theorem snapshot (batch id) : Objects (loadSnapshot batch id) :=
  fun run => (decoded (parse := readSnapshot) run).objects

theorem root (v : View) (id) : Objects (v.root id) := by
  unfold View.root
  split
  · exact snapshot _ _
  · exact fail

theorem bucket (batch tag key) : Objects (child batch tag key) :=
  fun run => (decoded (parse := buckets tag) run).objects

theorem blob (batch key) : Objects (payload batch key) :=
  fun run => (decoded (parse := strip "blob") run).objects

theorem children {b xs out} {parse : String → Bytes → Result α}
    (h : Children dir b parse xs t out) : ObjectWalk dir t := by
  induction h with
  | nil => exact .still
  | step got _ ih => exact got.objects.join ih
  | failed bad => exact bad.objects

theorem check (batch items) : Objects (checkBlobs batch items) :=
  fun run => children (check_blobs run)

theorem entries (v : View) (key) : Objects (v.entries key) :=
  bind (root _ _) fun _ =>
    bind (mapM fun _ => bind (bucket _ _ _) fun _ => bind (check _ _) fun _ => done) fun _ => done

theorem data (visited item) : Objects (visitBlob visited item) := by
  simp only [visitBlob,pure_bind]
  split
  · exact done
  · exact bind (blob _ _) fun _ => done

theorem group (visited item) : Objects (visitBucket visited item) := by
  simp only [visitBucket,pure_bind]
  split
  · exact done
  · exact bind (bucket _ _ _) fun _ => fold data

theorem audit (v : View) : Objects v.audit :=
  bind (fold fun _ _ => bind (root _ _) fun _ => fold group) fun _ => done

end Objects
end Tig.Probe

import Unicode
import Decoded
import Cut
import Materialize

namespace Tig.Probe

-- A complete probe consumes whole exchanges. Even a failed read is
-- followed by a close on the descriptor returned by this particular open.
inductive Walk (dir : UInt32) : Trace → Prop where
  | still : Walk dir []
  | denied {name f tail} : Reply.errno f ≠ 0 → Walk dir tail →
      Walk dir ((⟨.file,dir,name⟩,f)::tail)
  | opened {name f r cl tail} : Reply.errno f = 0 → Walk dir tail →
      Walk dir ((⟨.file,dir,name⟩,f)::(⟨.read,f.value,[]⟩,r)::(⟨.close,f.value,[]⟩,cl)::tail)

theorem Walk.join {dir a b} (first : Walk dir a) (last : Walk dir b) : Walk dir (a ++ b) := by
  induction first with
  | still => exact last
  | denied bad _ ih => exact .denied bad ih
  | opened ok _ ih => exact .opened ok ih

theorem Probed.walk {dir b key t seen} (got : Probed dir b key t seen) : Walk dir t := by
  cases got with
  | invalid | cached => exact .still
  | missing _ _ _ absent => exact .denied (by rw [absent]; decide) .still
  | denied _ _ _ _ failed => exact .denied failed .still
  | opened _ _ _ _ _ good => exact .opened good .still

theorem Decoded.walk {α dir b key t out} {parse : Bytes → Result α}
    (read : Decoded dir b key parse t out) : Walk dir t := by
  obtain ⟨_,got,_⟩ := read
  exact got.walk

theorem walk {α dir t result} {p : Probe α} (run : Script.Runs (p.run dir) t result) :
    Walk dir t := by
  induction p generalizing t with
  | done | fail => cases run; exact .still
  | read key next ih =>
    simp only [Probe.run,Bind.bind,Script.thenDo,Script.call,Pure.pure] at run
    cases run with
    | @ask _ _ f _ _ tail =>
      by_cases good : f.errno = 0
      · simp [good] at tail
        cases tail with
        | ask tail =>
          cases tail with
          | ask tail =>
            apply Walk.opened good
            dsimp only at tail
            split at tail
            · cases tail; exact .still
            · exact ih _ tail
      · apply Walk.denied good
        by_cases missing : f.errno = 2
        · simp [missing] at tail
          exact ih _ tail
        · simp [good,missing] at tail
          cases tail; exact .still

def Walking (dir : UInt32) (t : Trace) :=
  Walk dir t ∨ ∃ pre name f, Walk dir pre ∧ Reply.errno f = 0 ∧
    (t = pre ++ [(⟨.file,dir,name⟩,f)] ∨
      ∃ r, t = pre ++ [(⟨.file,dir,name⟩,f),(⟨.read,f.value,[]⟩,r)])

theorem Walk.prefix {dir t} (ok : Walk dir t) {pre} (part : pre <+: t) :
    Walking dir pre := by
  induction ok generalizing pre with
  | still => simp at part; exact part.symm ▸ Or.inl .still
  | @denied name f tail failed _ ih =>
    cases pre with
    | nil => exact .inl .still
    | cons h pre =>
      obtain ⟨suffix,eq⟩ := part
      obtain ⟨rfl,same⟩ := List.cons.inj eq
      rcases ih ⟨suffix,same⟩ with full | ⟨left,n,d,w,gap,stop⟩
      · exact .inl (.denied failed full)
      · exact .inr ⟨(⟨.file,dir,name⟩,f)::left,n,d,.denied failed w,gap,by simpa using stop⟩
  | @opened name f r cl tail good _ ih =>
    obtain ⟨suffix,eq⟩ := part
    cases pre with
    | nil => exact .inl .still
    | cons h pre =>
      obtain ⟨rfl,first⟩ := List.cons.inj eq
      cases pre with
      | nil => exact .inr ⟨[],name,f,.still,good,.inl rfl⟩
      | cons h pre =>
        obtain ⟨rfl,second⟩ := List.cons.inj first
        cases pre with
        | nil => exact .inr ⟨[],name,f,.still,good,.inr ⟨r,rfl⟩⟩
        | cons h pre =>
          obtain ⟨rfl,third⟩ := List.cons.inj second
          rcases ih ⟨suffix,third⟩ with full | ⟨left,n,d,w,gap,stop⟩
          · exact .inl (.opened good full)
          · exact .inr ⟨(⟨.file,dir,name⟩,f)::(⟨.read,f.value,[]⟩,r)::(⟨.close,f.value,[]⟩,cl)::left,n,d,.opened good w,gap,by simpa using stop⟩

theorem walking {α dir t} {p : Probe α} (cut : Script.Partial (p.run dir) t) :
    Walking dir t := by
  obtain ⟨suffix,_,full⟩ := cut.extension
  exact (walk full).prefix ⟨suffix,rfl⟩

theorem Reads.split {dir f a b} (ok : Reads dir f (a ++ b)) (left : Walk dir a) :
    Reads dir f a ∧ Reads dir f b := by
  induction left with
  | still => exact ⟨.nil,ok⟩
  | @denied name fd xs failed _ ih =>
    rw [List.cons_append] at ok
    generalize same : xs ++ b = rest at ok
    cases ok with
    | absent file bad tail =>
      rw [← same] at tail
      obtain ⟨first,last⟩ := ih tail
      exact ⟨.absent file bad first,last⟩
    | present _ openOK => exact False.elim (failed openOK)
  | opened good _ ih =>
    cases ok with
    | absent _ bad => rw [good] at bad; contradiction
    | present file h r c tail =>
      obtain ⟨first,last⟩ := ih tail
      exact ⟨.present file h r c first,last⟩

-- Only successful physical reads of object names constrain this map.
def Stable (dir : UInt32) (f : Files) (t : Trace) :=
  ∀ left mid right, t = left ++ mid ++ right → Walk dir left → Walk dir right →
    ∀ key value, hexWord 64 key = true →
      Script.Runs ((get key).run dir) mid (.ok value) → f key = value

theorem Reads.stable {dir f t} (ok : Reads dir f t) : Stable dir f t := by
  rintro left mid right rfl before _ key value _ ran
  rw [List.append_assoc] at ok
  have middle := ((ok.split before).2.split (walk ran)).1
  have names : Names f := fun _ _ h => congrArg f (utf8_injective h)
  simpa using reads_refine _ names ran middle

theorem Stable.between {dir f a b c} (ok : Stable dir f (a ++ b ++ c))
    (first : Walk dir a) (last : Walk dir c) : Stable dir f b := by
  rintro left mid right rfl before after
  exact ok (a ++ left) mid (right ++ c) (by simp [List.append_assoc])
    (first.join before) (after.join last)

theorem Stable.split {dir f a b} (ok : Stable dir f (a ++ b)) (first : Walk dir a)
    (last : Walk dir b) : Stable dir f a ∧ Stable dir f b := by
  have whole : Stable dir f (a ++ b ++ []) := by simpa using ok
  exact ⟨Stable.between (a := []) ok .still last,whole.between first .still⟩

theorem Stable.probe {dir f t b key v} (ok : Stable dir f t)
    (got : Probed dir b key t (.ok v)) : overlay f b key = v := by
  generalize eq : Except.ok v = seen at got
  cases got with
  | cached valid hit => cases eq; simp [overlay,hit]
  | missing f valid miss err =>
    cases eq
    simp only [overlay,miss,Option.none_or]
    apply ok [] _ [] (List.append_nil _).symm .still .still _ _ valid
    simp only [get,run,Bind.bind,Script.thenDo,Script.call,Pure.pure]
    exact .ask (by simp [err]; exact .done _)
  | opened fd r cl valid miss opened =>
    split at eq
    · contradiction
    · next good =>
      cases eq
      simp only [overlay,miss,Option.none_or]
      apply ok [] _ [] (List.append_nil _).symm .still .still _ _ valid
      simp only [get,run,Bind.bind,Script.thenDo,Script.call,Pure.pure]
      apply Script.Runs.ask
      simp [opened]
      exact .ask (.ask (by simp [good]; exact .done _))
  | _ => cases eq

theorem Stable.inspect {dir f t b key raw} (ok : Stable dir f t)
    (run : Script.Runs ((loadObject b key).run dir) t (.ok raw)) :
    overlay f b key = some raw ∧ key = address raw := by
  obtain ⟨(_ | (_ | bytes)),got,same⟩ := read_object run
  · contradiction
  · contradiction
  · change Except.ok raw = verified key bytes at same
    unfold verified at same
    split at same
    · next hash => cases same; exact ⟨ok.probe got,hash.symm⟩
    · contradiction

theorem Stable.reservation {dir f t b key raw after} (ok : Stable dir f t)
    (run : Script.Runs ((stage b raw).run dir) t (.ok (key,after))) :
    Probe.inspect f (stage b raw) = .ok (key,after) := by
  obtain ⟨seen,got,same⟩ := reserved run
  cases seen with
  | error => contradiction
  | ok prior =>
    have read : Probe.inspect f (probeFile b (address raw)) = .ok prior := by
      rw [← ok.probe got]
      unfold probeFile overlay
      rw [address_valid]
      cases b.lookup (address raw) <;> simp [Probe.inspect,Option.or]
    rw [same]
    simp only [stage,inspect_bind,read,inspect_lift,inspect_pure]
    simp only [Probe.reservation,Bind.bind,Except.bind]
    cases reserveFile prior raw b (address raw) <;> rfl

theorem Stable.reserve {dir f t b key raw after} (ok : Stable dir f t) (fresh : Fresh f b)
    (run : Script.Runs ((stage b raw).run dir) t (.ok (key,after))) :
    Fresh f after ∧ Extends (overlay f b) (overlay f after) ∧ overlay f after key = some raw := by
  obtain ⟨_,new,sub,file⟩ := Tig.reserved fresh (ok.reservation run)
  exact ⟨new,new.grows sub,file.materialized⟩

end Tig.Probe

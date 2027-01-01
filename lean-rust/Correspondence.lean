import Renaming
import Families
import Seals

namespace Tig.Numbered.Correspondence
open Renaming

-- Keep all five wire fields independent on unaudited input.
structure WireEvent where
  name : Bytes
  expected : Bytes
  next : Bytes
  stamp : Bytes
  calculated : Bytes

def prior (es : List WireEvent) := (es.head?.map WireEvent.stamp).getD []

structure Fields (a : Dictionary) (e : WireEvent) (es : List WireEvent) (r : Entry) : Prop where
  name : a.lookup e.name = some r.name
  expected : a.lookup e.expected = some r.expected
  next : a.lookup e.next = some r.next
  seq : r.seq = es.length + 1
  previous : a.lookup (prior es) = some r.previous
  stamp : a.lookup e.stamp = some r.stamp
  calculated : a.lookup e.calculated = some r.calculated

inductive Aligned (a : Dictionary) : List WireEvent → List Entry → Prop where
  | nil : Aligned a [] []
  | cons {e es r rs} : Fields a e es r → Aligned a es rs → Aligned a (e::es) (r::rs)

-- A forward traversal appends one numbered entry at a time.
inductive RowFields (a : Dictionary) (events : List WireEvent) :
    List WireEvent → List Entry → Bytes → Prop where
  | start : RowFields a events events [] []
  | step {e tail rs prev} (r : Entry) : RowFields a events (e::tail) rs prev →
      a.lookup e.name = some r.name → a.lookup e.expected = some r.expected →
      a.lookup e.next = some r.next → r.seq = rs.length + 1 →
      a.lookup prev = some r.previous → a.lookup e.stamp = some r.stamp →
      a.lookup e.calculated = some r.calculated → RowFields a events tail (rs ++ [r]) e.stamp

variable {a b : Dictionary} {e : WireEvent} {es : List WireEvent} {r s : Entry}
  {rs ss : List Entry} {f g : Probe.Files}

theorem align {rest last} (h : RowFields a es rest rs last) :
    ∃ used, es.reverse = rest.reverse ++ used ∧ prior used = last ∧
      used.length = rs.length ∧ Aligned a used rs.reverse := by
  induction h with
  | start => exact ⟨[],by simp,rfl,rfl,.nil⟩
  | @step e tail rows prev r _ name was next seq stamp given computed ih =>
    obtain ⟨used,eq,rfl,size,old⟩ := ih
    refine ⟨e::used,by simpa using eq,rfl,by simp [size],?_⟩
    rw [List.reverse_append]
    exact .cons ⟨name,was,next,by rw [seq,size],stamp,given,computed⟩ old

theorem complete {last} (h : RowFields a es [] rs last) : Aligned a es.reverse rs.reverse := by
  obtain ⟨_,eq,_,_,all⟩ := align h
  rw [eq]
  exact all

def Backed (f : Probe.Files) (a : Dictionary) (rs : List Entry) :=
  ∀ r ∈ rs, Continuity.ObservedRow a f r

theorem paired (one : Fields a e es r) (two : Fields b e es s)
    (x : Continuity.ObservedRow a f r) (y : Continuity.ObservedRow b f s) : Pair a b r s := by
  obtain ⟨i,u,id,left,first,second,kind,width⟩ := x
  obtain ⟨j,v,key,right,fst,snd,tag,size⟩ := y
  have eq := utf8_injective ((Dictionary.unique_token id one.next).trans
    (Dictionary.unique_token key two.next).symm)
  subst j
  cases left.same right
  exact ⟨⟨_,one.name,two.name⟩,⟨_,one.expected,two.expected⟩,⟨_,one.next,two.next⟩,
    kind.trans tag.symm,⟨_,first,fst⟩,⟨_,second,snd⟩,width.trans size.symm,
    one.seq.trans two.seq.symm,⟨_,one.previous,two.previous⟩,⟨_,one.stamp,two.stamp⟩,
    ⟨_,one.calculated,two.calculated⟩⟩

theorem matching (left : a.Seeded) (right : b.Seeded)
    (x : Aligned a es rs) (y : Aligned b es ss) : Views a b rs ss := by
  induction x generalizing ss with
  | nil => cases y; exact (start left right).2
  | cons one _ ih =>
    cases y with
    | cons two tail =>
      exact views (ih tail) ⟨_,one.name,two.name⟩ ⟨_,one.next,two.next⟩
        (one.seq.trans two.seq.symm) ⟨_,one.stamp,two.stamp⟩

theorem renamed (left : a.Seeded) (right : b.Seeded) (x : Aligned a es rs)
    (y : Aligned b es ss) (old : Backed f a rs) (new : Backed f b ss) :
    Agreement a b rs ss := by
  induction x generalizing ss with
  | nil => cases y; exact start left right
  | cons one _ ih =>
    cases y with
    | cons two tail =>
      obtain ⟨p,ps⟩ := List.forall_mem_cons.mp old
      obtain ⟨q,qs⟩ := List.forall_mem_cons.mp new
      exact advance left right (ih tail ps qs) (paired one two p q)

def Admits (f : Probe.Files) (es : List WireEvent) :=
  ∀ g, Extends f g → ∀ (b : Dictionary) ss, b.Seeded →
    Aligned b es.reverse ss → Backed g b ss → audit ss = true

theorem preserve (grow : Extends f g) (ok : Admits f es) : Admits g es :=
  fun _ later => ok _ (grow.trans later)

theorem Backed.lift (old : Backed f a rs) (grow : Extends f g) : Backed g a rs := by
  intro r mem
  obtain ⟨id,u,key,auth,fields⟩ := old r mem
  exact ⟨id,u,key,grow.auth auth,fields⟩

theorem admits (seed : a.Seeded) (first : Aligned a es.reverse rs)
    (old : Backed f a rs) (ok : audit rs = true) : Admits f es := by
  intro g grow b ss right second loaded
  exact (renamed seed right first second (old.lift grow) loaded).1.symm.trans ok

-- Connect the general relation to actual journal entries.
def event (r : Row) (prev : String) : WireEvent :=
  let digest := utf8 (r.seal prev)
  ⟨utf8 r.name,utf8 r.expected,utf8 r.next,digest,digest⟩

def sequence : List Row → List WireEvent
  | [] => []
  | r :: rest => event r (lastSeal "" rest.reverse) :: sequence rest

theorem last (xs : List Row) : prior (sequence xs) = utf8 (lastSeal "" xs.reverse) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have step (ys : List Row) (p : String) : lastSeal p (ys ++ [x]) = x.seal (lastSeal p ys) := by
      induction ys generalizing p with
      | nil => rfl
      | cons y ys ih => exact ih (y.seal p)
    rw [List.reverse_cons,step]
    rfl

theorem actual (seed : a.Seeded) {bs} (all : a.Covers bs) :
    Aligned a (sequence (bs.map Prod.fst)) (entries (a.index seed) bs) := by
  induction bs with
  | nil => exact .nil
  | cons p ps ih =>
    have tail : a.Covers ps := fun s h => all s (by simp [Dictionary.symbols,h])
    obtain ⟨seq,prev⟩ := Permit.frame seed tail
    have length (xs) : (entries (a.index seed) xs).length = xs.length := by
      induction xs <;> simp [entries, *]
    have count (xs) : (sequence xs).length = xs.length := by
      induction xs <;> simp [sequence, *]
    have stamp := (Dictionary.sealed_row seed all).2
    rw [List.map_cons,sequence,entries]
    refine .cons ⟨?_,?_,?_,?_,?_,?_,?_⟩ (ih tail)
    · exact (all p.1.name (by simp [Dictionary.symbols,bindEvent,Row.attach])).assigned.1
    · exact Dictionary.optional seed _ (fun s h => all s (by
        simp [Dictionary.symbols,bindEvent,Row.attach,h]))
    · exact (all p.1.next (by simp [Dictionary.symbols,bindEvent,Row.attach])).assigned.1
    · simp [number,seq,length,count]
    · rw [last,← List.map_reverse]
      exact prev
    · rw [← List.map_reverse]
      exact stamp
    · rw [← List.map_reverse]
      exact stamp

theorem replay (seed : a.Seeded) {bs} (all : a.Covers bs) (ground : Grounded f bs)
    (ok : audit (entries (a.index seed) bs) = true) :
    Admits f (sequence (bs.map Prod.fst)).reverse := by
  exact admits seed (by rw [List.reverse_reverse]; exact actual seed all)
    (Continuity.rows seed all ground) ok

end Tig.Numbered.Correspondence

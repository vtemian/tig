import AuditTrace

namespace Tig.Numbered.WireMaps
open Correspondence WireFrame

abbrev Pair := Bytes × Bytes

-- Reference names are ASCII. Relate the actual String sorter to the
-- byte comparator, so pointwise lookup suffices for ordered JSON.
def ascii (xs : List Char) := ∀ c ∈ xs, c.val.toNat ≤ 127

theorem name_ascii {s : String} (ok : validRef s = true) : ascii s.data := by
  intro c mem
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c mem
  simp [Char.isAlphanum,Char.isAlpha,Char.isDigit,Char.isUpper,Char.isLower,
    ge_iff_le,UInt32.le_iff_toNat_le] at good
  rcases good with yes | other
  · omega
  · rcases other with rfl | rfl | rfl | rfl <;> decide

private theorem single (c : Char) (small : c.val.toNat ≤ 127) :
    String.utf8EncodeChar c = [UInt8.ofNat c.val.toNat] := by
  simp only [String.utf8EncodeChar]
  split
  · rfl
  · omega

theorem lex {a b : List Char} (lt : List.Lex (· < ·) a b) (x : ascii a) (y : ascii b) :
    compare (a.flatMap String.utf8EncodeChar) (b.flatMap String.utf8EncodeChar) = .lt := by
  induction lt with
  | nil => rw [List.flatMap_cons,single _ (y _ (.head _))]; rfl
  | @rel c cs d ds less =>
    have left := x _ (.head _)
    have right := y _ (.head _)
    have cmp : compare (UInt8.ofNat c.val.toNat) (UInt8.ofNat d.val.toNat) = .lt := by
      apply compareOfLessAndEq_eq_lt.mpr
      have := UInt32.lt_iff_toNat_lt.mp (Char.lt_iff_val_lt_val.mp less)
      simp [UInt8.lt_iff_toNat_lt,Nat.mod_eq_of_lt (by omega : c.val.toNat < 256),
        Nat.mod_eq_of_lt (by omega : d.val.toNat < 256),this]
    simp only [List.flatMap_cons,single _ left,single _ right,List.cons_append,
      List.nil_append,List.compare_cons_cons,cmp]
    rfl
  | cons _ ih =>
    have rest := ih (fun c h => x c (.tail _ h)) (fun c h => y c (.tail _ h))
    simp [single _ (x _ (.head _)),rest]

def Ascends (xs : List Pair) := xs.Pairwise (fun a b => compare a.1 b.1 = .lt)

theorem identical {xs ys} (left : Ascends xs) (right : Ascends ys)
    (same : ∀ q, q ∈ xs ↔ q ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => cases (same b).mpr (.head _)
  | cons a xs ih =>
    cases ys with
    | nil => cases (same a).mp (.head _)
    | cons b ys =>
      obtain ⟨lx,ls⟩ := List.pairwise_cons.mp left
      obtain ⟨ry,rs⟩ := List.pairwise_cons.mp right
      have equal : a = b := by
        by_cases eq : a = b
        · exact eq
        have ab := lx b ((List.mem_cons.mp ((same b).mpr (.head _))).resolve_left (Ne.symm eq))
        have ba := ry a ((List.mem_cons.mp ((same a).mp (.head _))).resolve_left eq)
        rw [Std.OrientedOrd.eq_swap,ba] at ab
        contradiction
      subst b
      congr 1
      apply ih ls rs
      intro q
      by_cases eq : q = a
      · subst q
        have l : a ∉ xs := fun h => by simpa using lx a h
        have r : a ∉ ys := fun h => by simpa using ry a h
        simp [l,r]
      · simpa [eq] using same q

def encoded (p : String × String) : Pair := (utf8 p.1,utf8 p.2)
def journal (v : View) := (written (v.rows.map Prod.fst)).reverse

theorem name_of_hit {bs : List BoundRow} {q id}
    (hit : (refs (sequence (bs.map Prod.fst)).reverse)[q]? = some id) :
    ∃ name : String, utf8 name = q := by
  unfold refs at hit
  rw [List.reverse_reverse] at hit
  induction bs with
  | nil => simp [sequence,index] at hit
  | cons b bs ih =>
    rw [List.map_cons,sequence,inserted] at hit
    split at hit
    · next eq => exact ⟨_,eq.symm⟩
    · exact ih hit

theorem pairs (v : View) (q : Pair) :
    q ∈ v.refs.map encoded ↔ q ∈ (refs (journal v)).toList := by
  have same : journal v = (sequence (v.rows.reverse.map Prod.fst)).reverse :=
    by simp [journal,written]
  obtain ⟨name,id⟩ := q
  rw [same,Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · intro mem
    obtain ⟨⟨k,s⟩,inside,eq⟩ := List.mem_map.mp mem
    cases eq
    rw [view,member_lookup (strict_keys (Tig.refs_sorted v)) inside]
    rfl
  · intro hit
    obtain ⟨key,rfl⟩ := name_of_hit hit
    rw [view] at hit
    obtain ⟨value,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact List.mem_map.mpr ⟨_,lookup_member found,rfl⟩

theorem order {v : View} {data} (read : readLog data = .ok (v.rows.map Prod.fst)) :
    v.refs.map encoded = (refs (journal v)).toList := by
  have valid (x) (mem : x ∈ v.refs) : ascii x.1.data := by
    obtain ⟨name,found,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨value,_,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨ev,inside,rfl⟩ := List.mem_map.mp ((unique_exact _).2 name |>.mp found)
    obtain ⟨b,source,rfl⟩ := List.mem_map.mp inside
    have row := decoded_rows read b.1 (List.mem_map.mpr ⟨_,List.mem_reverse.mp source,rfl⟩)
    exact name_ascii (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1).1
  refine identical ?_ (refs_sorted _) (pairs v)
  apply List.pairwise_map.mpr
  apply (Tig.refs_sorted v).imp_of_mem
  intro x y left right lt
  exact lex (String.lt_iff.mp lt) (valid x left) (valid y right)

def quote (raw : Bytes) := 34 :: (raw.flatMap escapeByte ++ [34])
def object (entries : List Pair) :=
  line (123 :: (comma (entries.map (fun p => quote p.1 ++ 58 :: quote p.2)) ++ [125]))

theorem exact_bytes {v : View} {data} (read : readLog data = .ok (v.rows.map Prod.fst)) :
    jsonObject v.refs = object (refs (journal v)).toList := by
  rw [← order read,object,List.map_map]
  rfl

theorem answered_audit {v : View} {dir t u f out}
    (loaded : WireCache.Loaded dir u v) (closed : Continuity.Closed f (v.rows.map Prod.fst))
    (reads : Probe.Available dir f t) (run : Script.Runs ((Scan.answer v).run dir) t out) :
    out = .ok (object (refs (journal v)).toList) := by
  obtain ⟨_,_,_,_,_,read,_⟩ := loaded
  rw [(Scan.answered closed reads run).1,exact_bytes read]

-- The typed audit does not perform a fallible spelling lookup.
-- Replay the two reference folds independently to prove that neither
-- missing-name nor missing-tip exits are reachable on these rows.
def refMap (a : Dictionary) : List Entry → Option Map
  | [] => some ∅
  | r::rs => do
    let name ← a.names[r.name]?
    let tip ← a.names[r.next]?
    return (← refMap a rs).insert name tip

def rootMap (a : Dictionary) : List Entry → Option Map
  | [] => some ∅
  | r::rs => do
    let tip ← a.names[r.next]?
    return (← rootMap a rs).insert tip []

theorem spelled {a : Dictionary} {es rs} (h : Correspondence.Aligned a es rs) :
    refMap a rs = some (refs es.reverse) ∧ rootMap a rs = some (roots es.reverse) := by
  simp only [refs,roots,List.reverse_reverse]
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons fields _ ih =>
    simp [refMap,rootMap,index,(a.faithful _ _).mp fields.name,
      (a.faithful _ _).mp fields.next,ih.1,ih.2]

theorem maps {dir t v} (h : WireCache.Loaded dir t v) :
    ∃ a : Dictionary, ∃ seed : a.Seeded,
      let rs := entries (a.index seed) v.rows.reverse
      refMap a rs = some (refs (journal v)) ∧ rootMap a rs = some (roots (journal v)) := by
  obtain ⟨_,_,_,_,_,_,_,_,a,seed,_,opened,_⟩ := h
  exact ⟨a,seed,spelled opened.aligned⟩

end Tig.Numbered.WireMaps

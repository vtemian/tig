import Unicode
import LogReader

namespace Tig.LogCodec

-- The reference admits raw bytes. Derive a Lean string, its exact
-- spelling and the framing bound directly from the byte alphabet.
def allowed (ref : Bool) (x : UInt8) : Bool :=
  (48 ≤ x && x ≤ 57) || (97 ≤ x && x ≤ (if ref then 122 else 102)) ||
    (ref && ((65 ≤ x && x ≤ 90) || (45 ≤ x && x ≤ 47) || x == 95))

def StringField (xs : Bytes) := ∃ s, utf8 s = xs ∧ Fits s

set_option maxRecDepth 4096 in
private theorem ascii {ref xs} (valid : List.all xs (allowed ref) = true) :
    (xs.map (fun x => Char.ofNat x.toNat)).flatMap String.utf8EncodeChar = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at valid
    obtain ⟨hit,more⟩ := valid
    have small : x.toNat < 128 := by
      have check : ∀ i : Fin 256, ∀ b : Bool, allowed b i.val.toUInt8 = true → i.val < 128 := by
        decide
      exact check ⟨x.toNat,x.toNat_lt⟩ ref (by simpa using hit)
    have byte : ∀ i : Fin 128, String.utf8EncodeChar (Char.ofNat i.val) = [i.val.toUInt8] := by
      decide
    have eq : String.utf8EncodeChar (Char.ofNat x.toNat) = [x] := by
      simpa using byte ⟨x.toNat,small⟩
    rw [List.map_cons,List.flatMap_cons,eq,ih more]
    rfl

theorem alphabet {xs : Bytes} {ref} (valid : xs.all (allowed ref) = true)
    (bound : xs.length ≤ 128) : StringField xs := by
  let s := String.mk (xs.map fun x => Char.ofNat x.toNat)
  exact ⟨s,ascii valid,short_strings s (by simpa [s,String.length] using bound)⟩

theorem hex_text {xs : Bytes} {n} (width : n = 64 ∨ n = 2)
    (ok : (xs.length == n && xs.all (allowed false)) = true) : StringField xs := by
  obtain ⟨len,good⟩ := Bool.and_eq_true_iff.mp ok
  have := eq_of_beq len
  exact alphabet good (by omega)

theorem name_text {xs : Bytes}
    (ok : (!xs.isEmpty && (xs.length ≤ 128 && xs.all (allowed true))) = true) : StringField xs := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact alphabet ok.2.2 ok.2.1

theorem piece {input value rest} (ok : text input = .ok (value,rest)) :
    ∃ part : Bytes, input = part ++ rest ∧ 0 < part.length ∧
      ∀ tail, text (part ++ tail) = .ok (value,tail) := by
  obtain ⟨size,valid⟩ := decoded_fits ok
  exact ⟨frame value,text_inverse ok,by simp [frame,field]; omega,fun t => text_exact _ t size valid⟩

theorem options {α : Type} (x : Option α) {P : Prop} (absent : x = none → P)
    (present : ∀ a, x = some a → P) : P := by
  cases x with
  | none => exact absent rfl
  | some a => exact present a rfl

theorem same_self (q : Bytes) : (q == q) = true := by simp

-- A saved prefix accepts every continuation that itself decodes from
-- the previous seal. No file, transaction or successful audit is assumed.
def Ready (front : Bytes) (rows : List Row) (prior : String) :=
  ∀ suffix more, (∀ fuel, suffix.length < fuel → readRows prior suffix fuel = .ok more) →
    readLog (front ++ suffix) = .ok (rows ++ more)

theorem initial : Ready magic [] "" := by
  intro suffix more read
  have ok := read (suffix.length+1) (by omega)
  have ne : suffix ≠ [] := by
    intro eq
    subst suffix
    contradiction
  simpa [readLog,ne] using ok

theorem advance {front rows prior} (ready : Ready front rows prior) {r : Row}
    (valid : r.valid = true) :
    Ready (front ++ (r.command ++ frame (r.seal prior))) (rows ++ [r]) (r.seal prior) := by
  intro suffix more read
  rw [List.append_assoc,List.append_assoc rows,List.singleton_append]
  apply ready
  intro fuel enough
  cases fuel with
  | zero => omega
  | succ n =>
    obtain ⟨name,a,b,c,d,good,_⟩ := encode_valid (rows := [r]) short_strings
      (by simpa using valid) prior (by simp)
    have size : suffix.length < n := by
      simp only [List.length_append,frame,field,little_size] at enough
      omega
    rw [readRows,Row.command]
    simp [List.append_assoc,Bind.bind,Except.bind,text_exact r.name _ a.1 a.2,name,
      text_exact r.expected _ b.1 b.2,text_exact r.next _ c.1 c.2,
      text_exact (r.seal prior) _ d.1 d.2,good,read n size,pure,Except.pure]

theorem extend {front rows prior} (ready : Ready front rows prior) {rs : List Row}
    (valid : ∀ r ∈ rs, r.valid = true) :
    Ready (front ++ prefixRows prior rs) (rows ++ rs) (lastSeal prior rs) := by
  induction rs generalizing front rows prior with
  | nil => simpa [prefixRows,lastSeal] using ready
  | cons r rs ih =>
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp valid
    simpa [prefixRows,lastSeal,List.append_assoc] using ih (advance ready head) more

theorem anchored {data rs} (read : readLog data = .ok rs) :
    rs ≠ [] ∧ data = (magic ++ prefixRows "" rs) ++ (frame "" ++ frame (lastSeal "" rs)) := by
  obtain ⟨eq,ne⟩ := log_canonical read
  have ext := log_extension rs [] ""
  rw [List.append_nil,encodeRows] at ext
  exact ⟨ne,by rw [eq,encodeLog,ext,List.append_assoc]⟩

theorem recognized {data rs} (read : readLog data = .ok rs) :
    Ready (magic ++ prefixRows "" rs) rs (lastSeal "" rs) ∧ Encodable "" rs := by
  have valid := decoded_rows read
  exact ⟨by simpa using extend initial valid,
    encode_valid short_strings valid "" (fun h => False.elim ((anchored read).1 h))⟩

theorem appended {front rows prior} (ready : Ready front rows prior) {r : Row}
    (valid : r.valid = true) :
    let kept := front ++ (r.command ++ frame (r.seal prior))
    Ready kept (rows ++ [r]) (r.seal prior) ∧
      readLog (kept ++ (frame "" ++ frame (r.seal prior))) = .ok (rows ++ [r]) := by
  have next := advance ready valid
  refine ⟨next,?_⟩
  have stamp : hexWord 64 (r.seal prior) = true := address_valid _
  have ok := encode_valid (rows := []) short_strings (by simp) (r.seal prior) (fun _ => stamp)
  simpa using next (encodeRows (r.seal prior) []) [] (fun fuel size =>
    rows_exact [] _ (short_strings "" (by decide)) ok fuel (by simp; omega))

theorem packed {rs} (image : Packed.Image rs) (valid : ∀ r ∈ rs, r.valid = true)
    {r : Row} (ok : r.valid = true) :
    Packed.logAt (Packed.appendLog image.raw image.stamp r) = .ok (Packed.canonical (rs ++ [r])) := by
  have ready : Ready (magic ++ prefixRows "" rs) rs (lastSeal "" rs) := by
    simpa using extend initial valid
  have read := (appended ready ok).2
  rw [Packed.logAt_exact,Packed.append_exact,encodeLog,log_extension]
  simp only [encodeRows,List.append_assoc] at read ⊢
  rw [read]
  rfl

end Tig.LogCodec

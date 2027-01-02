import Lean
import Main

open Lean
namespace Tig.CompilerCheck

-- A missing definition, forbidden operation or unapproved foreign call
-- is represented by none. Accept a finite set only if it is closed
-- under all references, including closures and both arms of every case.
abbrev Graph := Name → Option (List Name)

def check (g : Graph) (root : Name) (nodes : List Name) : Bool :=
  nodes.contains root && nodes.all fun n =>
    match g n with
    | none => false
    | some refs => refs.all nodes.contains

inductive Reached (g : Graph) (root : Name) : Name → Prop where
  | start : Reached g root root
  | step {n refs child} : Reached g root n → g n = some refs → child ∈ refs → Reached g root child

theorem approved {g root nodes} (verified : check g root nodes = true)
    {n} (path : Reached g root n) :
    n ∈ nodes ∧ ∃ refs, g n = some refs ∧ ∀ child ∈ refs, child ∈ nodes := by
  obtain ⟨entry,all⟩ := Bool.and_eq_true_iff.mp verified
  have closed (x) (mem : x ∈ nodes) : ∃ refs, g x = some refs ∧ ∀ child ∈ refs, child ∈ nodes := by
    have ok := List.all_eq_true.mp all x mem
    cases h : g x with
    | none => simp [h] at ok
    | some refs => exact ⟨refs,rfl,by simpa [h] using ok⟩
  suffices n ∈ nodes from ⟨this,closed n this⟩
  induction path with
  | start => simpa using entry
  | step _ eq edge ih =>
    obtain ⟨_,h,more⟩ := closed _ ih
    rw [eq] at h
    cases h
    exact more _ edge

-- Only these standard, all-backend bindings are admitted. Check each
-- Lean name and its actual external symbol together, including tig_call.
def bindings : List (String × String) :=
  [("Array.getInternalBorrowed","lean_array_fget_borrowed"),
   ("Array.mk","lean_array_mk"),
   ("Array.mkEmpty","lean_mk_empty_array_with_capacity"),
   ("Array.push","lean_array_push"),
   ("Array.replicate","lean_mk_array"),
   ("Array.size","lean_array_get_size"),
   ("Array.toList","lean_array_to_list"),
   ("ByteArray.copySlice","lean_byte_array_copy_slice"),
   ("ByteArray.data","lean_byte_array_data"),
   ("ByteArray.emptyWithCapacity","lean_mk_empty_byte_array"),
   ("ByteArray.get","lean_byte_array_fget"),
   ("ByteArray.mk","lean_byte_array_mk"),
   ("ByteArray.push","lean_byte_array_push"),
   ("ByteArray.size","lean_byte_array_size"),
   ("ByteArray.uget","lean_byte_array_uget"),
   ("Char.ofNatAux","lean_uint32_of_nat"),
   ("Nat.add","lean_nat_add"),
   ("Nat.decEq","lean_nat_dec_eq"),
   ("Nat.decLe","lean_nat_dec_le"),
   ("Nat.decLt","lean_nat_dec_lt"),
   ("Nat.mod","lean_nat_mod"),
   ("Nat.mul","lean_nat_mul"),
   ("Nat.pow","lean_nat_pow"),
   ("Nat.shiftRight","lean_nat_shiftr"),
   ("Nat.sub","lean_nat_sub"),
   ("String.append","lean_string_append"),
   ("String.atEnd","lean_string_utf8_at_end"),
   ("String.data","lean_string_data"),
   ("String.decEq","lean_string_dec_eq"),
   ("String.decidableLT","lean_string_dec_lt"),
   ("String.extract","lean_string_utf8_extract"),
   ("String.fromUTF8","lean_string_from_utf8_unchecked"),
   ("String.get","lean_string_utf8_get"),
   ("String.length","lean_string_length"),
   ("String.mk","lean_string_mk"),
   ("String.next","lean_string_utf8_next"),
   ("String.push","lean_string_push"),
   ("String.toUTF8","lean_string_to_utf8"),
   ("String.utf8ByteSize","lean_string_utf8_byte_size"),
   ("String.validateUTF8","lean_string_validate_utf8"),
   ("System.Platform.getNumBits","lean_system_platform_nbits"),
   ("Thunk.get","lean_thunk_get_own"),
   ("Thunk.mk","lean_mk_thunk"),
   ("UInt32.add","lean_uint32_add"),
   ("UInt32.complement","lean_uint32_complement"),
   ("UInt32.decEq","lean_uint32_dec_eq"),
   ("UInt32.decLe","lean_uint32_dec_le"),
   ("UInt32.land","lean_uint32_land"),
   ("UInt32.lor","lean_uint32_lor"),
   ("UInt32.ofBitVec","lean_uint32_of_nat_mk"),
   ("UInt32.ofNat","lean_uint32_of_nat"),
   ("UInt32.shiftLeft","lean_uint32_shift_left"),
   ("UInt32.shiftRight","lean_uint32_shift_right"),
   ("UInt32.sub","lean_uint32_sub"),
   ("UInt32.toNat","lean_uint32_to_nat"),
   ("UInt32.toUInt8","lean_uint32_to_uint8"),
   ("UInt32.xor","lean_uint32_xor"),
   ("UInt64.ofNat","lean_uint64_of_nat"),
   ("UInt64.shiftLeft","lean_uint64_shift_left"),
   ("UInt64.shiftRight","lean_uint64_shift_right"),
   ("UInt64.toUInt32","lean_uint64_to_uint32"),
   ("UInt8.decEq","lean_uint8_dec_eq"),
   ("UInt8.decLe","lean_uint8_dec_le"),
   ("UInt8.decLt","lean_uint8_dec_lt"),
   ("UInt8.land","lean_uint8_land"),
   ("UInt8.ofNat","lean_uint8_of_nat"),
   ("UInt8.shiftRight","lean_uint8_shift_right"),
   ("UInt8.toNat","lean_uint8_to_nat"),
   ("UInt8.toUInt32","lean_uint8_to_uint32"),
   ("USize.add","lean_usize_add"),
   ("USize.decLt","lean_usize_dec_lt"),
   ("USize.ofNat","lean_usize_of_nat"),
   ("USize.sub","lean_usize_sub"),
   ("_private.Transport.0.Tig.Script.host","tig_call")]

private partial def edges (b : IR.FnBody) (acc : Array Name := #[]) : Array Name :=
  match b with
  | .vdecl _ _ e tail => match e with
    | .fap n _ | .pap n _ => edges tail (acc.push n)
    | _ => edges tail acc
  | .jdecl _ _ value tail => edges tail (edges value acc)
  | .set _ _ _ tail | .setTag _ _ tail | .uset _ _ _ tail
  | .sset _ _ _ _ _ tail | .inc _ _ _ _ tail | .dec _ _ _ _ tail
  | .del _ tail => edges tail acc
  | .case _ _ _ alts => alts.foldl (fun seen alt => match alt with
    | .ctor _ body | .default body => edges body seen) acc
  | .ret _ | .jmp _ _ => acc
  | .unreachable => acc.push `forbiddenUnreachable

def rejected (n : Name) :=
  n == `forbiddenUnreachable || (n.toString.toLower.splitOn "panic").length > 1

private def resolve (env : Environment) (n : Name) : Option (List Name) := do
  match ← IR.findEnvDecl env n with
  | .fdecl _ _ _ body info =>
    guard info.sorryDep?.isNone
    return (edges body).toList
  | .extern _ _ _ attr =>
    let [.standard backend fn] := attr.entries | none
    guard (backend == `all && bindings.contains (n.toString,fn))
    return []

def calls (env : Environment) (n : Name) : Option (List Name) :=
  if rejected n then none else resolve env n

theorem no_panic_symbol {env nodes} (verified : check (calls env) `main nodes = true)
    {n} (path : Reached (calls env) `main n) : rejected n = false := by
  obtain ⟨_,_,resolved,_⟩ := approved verified path
  cases h : rejected n with
  | false => rfl
  | true => simp [calls,h] at resolved

private partial def collect (g : Graph) (todo : List Name) (seen : NameSet := {}) :
    CoreM NameSet := do
  match todo with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then return ← collect g rest seen
    let some children := g n | throwError "disallowed or missing IR at {n}"
    collect g (children ++ rest) (seen.insert n)

-- Evaluate the same predicate as in approved on this compiler's imported
-- IR. This is a build check. Reading the environment is metaprogramming.
run_meta do
  let env ← getEnv
  let graph := calls env
  let nodes := (← collect graph [`main]).toList
  unless check graph `main nodes do throwError "IR closure is incomplete"
  let external := nodes.filter (fun n => (IR.findEnvDecl env n).any IR.Decl.isExtern)
  unless external.any (fun n => n.toString == "_private.Transport.0.Tig.Script.host") do
    throwError "no reachable Tig host"
  logInfo m!"checked IR from main, {nodes.length} declarations, {external.length} external"

end Tig.CompilerCheck

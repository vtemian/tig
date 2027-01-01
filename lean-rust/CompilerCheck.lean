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

-- The only allowed externals are these Lean 4.24 primitives and the
-- exact tig_call binding. No extra opaque/imported module is trusted.
private def primitives : List Name :=
  [`Array.getInternalBorrowed,`Array.mk,`Array.mkEmpty,`Array.push,`Array.replicate,
   `Array.size,`Array.toList,`ByteArray.copySlice,`ByteArray.data,`ByteArray.emptyWithCapacity,
   `ByteArray.get,`ByteArray.mk,`ByteArray.push,`ByteArray.size,`ByteArray.uget,`Char.ofNatAux,
   `Nat.add,`Nat.decEq,`Nat.decLe,`Nat.decLt,`Nat.mod,`Nat.mul,`Nat.pow,`Nat.shiftRight,
   `Nat.sub,`String.append,`String.atEnd,`String.data,`String.decEq,`String.decidableLT,
   `String.extract,`String.fromUTF8,`String.get,`String.length,`String.mk,`String.next,
   `String.push,`String.toUTF8,`String.utf8ByteSize,`String.validateUTF8,
   `System.Platform.getNumBits,`Thunk.get,`Thunk.mk,`UInt32.add,`UInt32.complement,
   `UInt32.decEq,`UInt32.decLe,`UInt32.land,`UInt32.lor,`UInt32.ofBitVec,`UInt32.ofNat,
   `UInt32.shiftLeft,`UInt32.shiftRight,`UInt32.sub,`UInt32.toNat,`UInt32.toUInt8,`UInt32.xor,
   `UInt64.ofNat,`UInt64.shiftLeft,`UInt64.shiftRight,`UInt64.toUInt32,`UInt8.decEq,
   `UInt8.decLe,`UInt8.decLt,`UInt8.land,`UInt8.ofNat,`UInt8.shiftRight,`UInt8.toNat,
   `UInt8.toUInt32,`USize.add,`USize.decLt,`USize.ofNat,`USize.sub]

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
    if n.toString == "_private.Transport.0.Tig.Script.host" then
      guard (attr.entries == [.standard `all "tig_call"])
    else
      guard (primitives.contains n)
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

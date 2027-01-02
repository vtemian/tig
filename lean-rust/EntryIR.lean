import IRSafety

namespace Tig.IRSafety
open Lean

-- Only these standard, all-backend bindings are admitted. Check each
-- Lean name and its actual external symbol together, including tig_call.
def bindings : Bindings :=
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

namespace Extract

private inductive Use where
  | direct (name : Name)
  | partialApp (name : Name)
  | other (s : Site)
  deriving Inhabited

private partial def scan (body : IR.FnBody) (acc : Array Use := #[]) : Array Use :=
  match body with
  | .vdecl _ _ e tail => match e with
    | .fap n _ => scan tail (acc.push (.direct n))
    | .pap n _ => scan tail (acc.push (.partialApp n))
    | .ap .. => scan tail (acc.push (.other .invoke))
    | .ctor .. | .reset .. | .reuse .. | .proj .. | .uproj .. | .sproj ..
    | .box .. | .unbox .. | .lit .. | .isShared .. => scan tail acc
  | .jdecl _ _ value tail => scan tail (scan value acc)
  | .set _ _ _ tail | .setTag _ _ tail | .uset _ _ _ tail
  | .sset _ _ _ _ _ tail | .inc _ _ _ _ tail | .dec _ _ _ _ tail | .del _ tail => scan tail acc
  | .case _ _ _ alts => alts.foldl (fun seen alt => match alt with
    | .ctor _ b | .default b => scan b seen) acc
  | .ret _ | .jmp _ _ => acc
  | .unreachable => acc.push (.other (.trap .unreachable))

private def row (env : Environment) (n : Name) : List Use :=
  if CompilerCheck.rejected n then [.other (.trap .panic)] else
  match IR.findEnvDecl env n with
  | none => [.other (.trap .missing)]
  | some (.fdecl _ _ _ body info) =>
    if info.sorryDep?.isSome then [.other (.trap .tainted)] else (scan body).toList
  | some (.extern _ _ _ data) =>
    match data.entries with
    | [.standard backend fn] =>
      if backend == `all then
        [.other (.foreign (bindings.idxOf (n.toString,fn)) n.toString fn)]
      else [.other (.trap .external)]
    | _ => [.other (.trap .external)]

private def ref? : Use → Option Name
  | .direct n | .partialApp n => some n
  | .other _ => none

-- Number declarations at first visit, beginning with the actual entry.
private partial def gather (env : Environment) (todo : List Name)
    (ids : NameMap Nat := {}) (rows : Array (List Use) := #[]) :
    NameMap Nat × Array (List Use) :=
  match todo with
  | [] => (ids,rows)
  | n :: rest =>
    if ids.contains n then gather env rest ids rows else
    let body := row env n
    gather env (body.filterMap ref? ++ rest) (ids.insert n rows.size) (rows.push body)

private def reason : Failure → Name
  | .panic => ``Failure.panic
  | .unreachable => ``Failure.unreachable
  | .tainted => ``Failure.tainted
  | .missing => ``Failure.missing
  | .external => ``Failure.external

private def quoteSite : Site → Expr
  | .call n => mkApp (mkConst ``Site.call) (mkNatLit n)
  | .capture n => mkApp (mkConst ``Site.capture) (mkNatLit n)
  | .invoke => mkConst ``Site.invoke
  | .foreign i label fn => mkApp3 (mkConst ``Site.foreign) (mkNatLit i) (mkStrLit label) (mkStrLit fn)
  | .trap f => mkApp (mkConst ``Site.trap) (mkConst (reason f))

-- Emit operation tags, literal targets and bindings. The kernel checks
-- the resulting data. No Boolean answer from this traversal is trusted.
elab "compiledMainSites" : term => do
  let (ids,rows) := gather (← getEnv) [`main]
  let resolve (n : Name) := (ids.find? n).getD rows.size
  let site : Use → Site
    | .direct n => .call (resolve n)
    | .partialApp n => .capture (resolve n)
    | .other s => s
  let data ← rows.toList.mapM fun r => Meta.mkListLit (mkConst ``Site) (r.map (quoteSite ∘ site))
  logInfo m!"reified {rows.size} declarations and {(rows.toList.map List.length).sum} sites from main"
  Meta.mkListLit (mkApp (mkConst ``List [.zero]) (mkConst ``Site)) data

end Extract

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
noncomputable def compiled : Table := compiledMainSites

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certified : check bindings 1019 compiled = true := by decide +kernel

theorem main_safe (reason : Failure) : ¬ Fails bindings compiled reason :=
  safe certified reason

end Tig.IRSafety

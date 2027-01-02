import IRSafety

namespace Tig.IRSafety
open Lean

def bindings : Bindings := CompilerCheck.bindings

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

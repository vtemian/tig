import Core

open Tig

-- Render exhaustive matches, so Rust type-checks every outcome and its arity.
private def table (name ty : String) (args : List String) (f : List Bool → String) : IO Unit := do
  let join := String.intercalate ", "
  let params := join (args.map (· ++ ": bool"))
  IO.println (s!"pub fn {name}({params}) -> {ty}" ++ " {")
  IO.println (s!"    match ({join args})" ++ " {")
  for i in [:2 ^ args.length] do
    let bits := (List.range args.length).map (i.testBit ·)
    IO.println s!"        ({join (bits.map toString)}) => {f bits},"
  IO.println "    }\n}"

def main : IO Unit := do
  table "resolve" "Choice" ["ours_base", "theirs_base", "agree"] fun b =>
    match resolve b[0]! b[1]! b[2]! with
    | .ours => "Choice::Ours" | .theirs => "Choice::Theirs" | .conflict => "Choice::Conflict"
  table "reserve" "Install" ["occupied", "equal"] fun b =>
    match reserve b[0]! b[1]! with
    | .insert => "Install::Insert" | .reuse => "Install::Reuse" | .reject => "Install::Reject"
  table "eligible" "bool" ["initial", "creation", "genesis", "published", "first", "second", "changed"]
    fun b => toString (eligible b[0]! b[1]! b[2]! b[3]! b[4]! b[5]! b[6]!)
  table "decide" "Verdict" ["cas", "guard", "valid"] fun b =>
    match decideWrite b[0]! b[1]! b[2]! with
    | .accept => "Verdict::Accept" | .conflict => "Verdict::Conflict" | .invalid => "Verdict::Invalid"

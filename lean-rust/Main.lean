import Merge
import Transaction
import Stream
import Transport

namespace Tig

def status (e : String) : UInt32 :=
  if e == "usage" then 2 else if e == "conflict" then 3 else 1

def emit (fd : UInt32) (bytes : Bytes) (code : UInt32) : Script UInt32 :=
  .ask ⟨.write,fd,bytes⟩ fun r =>
    .done (if r.errno != 0 && code == 0 then 1 else code)

def report : Result Bytes → Script UInt32
  | .error e => emit 2 (line (utf8 e)) (status e)
  | .ok bytes => emit 1 bytes 0

theorem delivery {fd data code t result}
    (h : Script.Runs (emit fd data code) t result) :
    ∃ r, t = [(⟨.write,fd,data⟩,r)] ∧
      result = if r.errno != 0 && code == 0 then 1 else code := by
  cases h with | ask h => cases h; exact ⟨_,rfl,rfl⟩

theorem diagnostic {e t result} (h : Script.Runs (report (.error e)) t result) :
    result = status e := by
  obtain ⟨_,_,eq⟩ := delivery h
  rw [eq]
  unfold status
  split <;> first | simp | skip
  all_goals split <;> simp

theorem lost_output {data t code} (h : Script.Runs (report (.ok data)) t code) :
    ∃ r, t = [(⟨.write,1,data⟩,r)] ∧ code = if r.errno == 0 then 0 else 1 := by
  obtain ⟨r,trace,eq⟩ := delivery h
  exact ⟨r,trace,by rw [eq]; simp⟩

def help := utf8 "tig [-d DIR] COMMAND
  init | recover | head REF | log REF | branch REF ID
  put REF EXPECTED PATH < bytes | rm REF EXPECTED PATH
  snapshot REF EXPECTED < patch.json
  merge REF EXPECTED INCOMING [--require RESULT]
  cat ID PATH | ls ID\n"

def labelsOK : Bool :=
  let bad := ["","/","/x","x/","a//b",".","..","a/../b","a/.","a\x00b"]
  let repeatChar := fun n ch => String.mk (List.replicate n ch)
  !bad.any validPath && validPath ".../.a/λ./..b" &&
  validRef "a/Z_0.-" && !validRef "" && !validRef "a b" && !validRef "zλ" &&
  validRef (repeatChar 128 'x') && !validRef (repeatChar 129 'x') &&
  hexWord 2 "0f" && !hexWord 2 "0F" && !hexWord 64 "00" &&
  !hexWord 64 (repeatChar 64 '/') && !hexWord 64 (repeatChar 64 'g')

-- Keep the diagnostic out of the global initializers of every other command.
set_option compiler.extract_closed false in
@[noinline] def codecCheck (_ : Unit) : Result Unit := do
  if !labelsOK then throw "invalid identifier check"
  if (text (field [0xc0,0x80])).isOk then throw "accepted overlong UTF-8"
  if (splitField (List.replicate 8 255)).isOk then throw "invalid length"
  let data := tagged "blob" [0,255,17]
  if (← strip "blob" data) != [0,255,17] then throw "blob roundtrip"
  let tag := slot "a/λ"
  let id := address data
  let items := bucket [("a/λ",id)]
  if (strip "blob" items).isOk || (readBucket (bucket []) tag).isOk ||
      (readSnapshot items).isOk then throw "object tag or shape"
  if bucket (← readBucket items tag) != items then throw "bucket roundtrip"
  if (List.range items.length).any (fun n => (readBucket (items.take n) tag).isOk) then
    throw "accepted truncation"
  if (readBucket (items ++ pairs [("a/λ",id)]) tag).isOk then throw "accepted duplicate"
  if (readBucket (items ++ pairs [("a",id)]) tag).isOk then throw "accepted decreasing key"
  let childID := address items
  if (readSnapshot (snapshot ⟨"",childID,[]⟩)).isOk then throw "missing first parent"
  let root : Snapshot := ⟨childID,"",[(tag,childID)]⟩
  let bytes := snapshot root
  let decoded ← readSnapshot bytes
  if snapshot decoded != bytes then throw "snapshot roundtrip"
  if decoded.tree.length != 1 then throw "snapshot width"
  if (readSnapshot (bytes ++ [0])).isOk then throw "trailing bytes"

def dispatch (path : String) (cmd : List String) : Script (Result Bytes) :=
  let query := fun (f : View → Probe Bytes) => repository path false fun _ => do
    return .answer (← f (← openView))
  let update := fun (f : View → Probe Proposal) => repository path false fun _ => do
    return .publish (← f (← openView))
  let input := fun (f : Bytes → View → Probe Proposal) => do
    let r ← Script.call .read 0
    if r.errno != 0 then return .error "input error"
    update (f r.bytes)
  match cmd with
  | ["init"] => repository path true fun _ => do return .publish (← init)
  | ["head",name] => query fun v => do return idLine (← v.current name)
  | ["log",name] => query (·.history name)
  | ["recover"] => query fun v => do return jsonObject (← v.audit)
  | ["ls",id] => query fun v => do return jsonObject (← v.entries id)
  | ["cat",id,key] => query (·.cat id key)
  | ["branch",name,id] => update fun v => fork v name id
  | ["put",name,id,key] => input fun bs v => v.patch name id fun _ => .ok [(key,some bs)]
  | ["rm",name,id,key] => update fun v => v.patch name id fun _ => .ok [(key,none)]
  | ["snapshot",name,id] => input fun bs v => v.patch name id fun _ => parsePatch bs
  | ["merge",name,id,other] => update (·.mergeInto name id other none)
  | ["merge",name,id,other,"--require",guardID] =>
    update (·.mergeInto name id other (some guardID))
  | _ => .done (.error "usage")

set_option compiler.extract_closed false in
def choose : List String → Script UInt32
  | [] | ["-h"] | ["--help"] => report (.ok help)
  | ["check-codec"] => .done (if (codecCheck ()).isOk then 0 else 1)
  | ["sha256"] => do
    let input ← Script.call .read 0
    if input.errno != 0 then return 1
    report (.ok (idLine (Packed.addressBytes input.raw)))
  | "-d"::dir::cmd | "--database"::dir::cmd => dispatch dir cmd >>= report
  | words => dispatch "tig.db" words >>= report

-- Include argv[0] in validation. Never use a lossy runtime conversion.
def arguments (index : UInt32) (acc : List String) : Nat → Script UInt32
  | 0 => .done 2
  | n+1 => .ask ⟨.arg,index,[]⟩ fun r =>
    if r.errno == 2 then choose acc.reverse.tail
    else if r.errno != 0 then .done 2
    else match string? r.bytes with
      | none => .done 2
      | some s => arguments (index+1) (s::acc) n

def program := arguments 0 [] (2^32)

#guard (codecCheck ()).isOk
#guard status "conflict" == 3 && status "usage" == 2 && status "missing journal" == 1

end Tig

def main : IO UInt32 := do
  return (← Tig.Script.execute Tig.program).val

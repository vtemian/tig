import Fields

namespace Tig

abbrev Entries := List (String × String)
def pairs : Entries → Bytes
  | [] => []
  | (key,id) :: more => frame key ++ frame id ++ pairs more

structure Snapshot where
  first : String := ""
  second : String := ""
  tree : Entries := []
  deriving Repr, BEq, Inhabited

def snapshot (s : Snapshot) :=
  tagged "snapshot" (frame s.first ++ frame s.second ++ pairs s.tree)
def bucket (items : Entries) := tagged "bucket" (pairs items)

namespace Packed

private def tree (a : ByteArray) : Entries → ByteArray
  | [] => a
  | (key,id) :: more => tree (emit (emit a key) id) more

private theorem tree_exact (a : ByteArray) (es : Entries) :
    unpack (tree a es) = unpack a ++ pairs es := by
  induction es generalizing a with
  | nil => simp [tree,pairs]
  | cons p tail ih =>
    cases p
    simp [tree,pairs,ih,emit_exact]

def encodeSnapshot (s : Snapshot) :=
  let a := pack (tagged "snapshot" [])
  unpack (tree (emit (emit a s.first) s.second) s.tree)

@[csimp] theorem compiled_snapshot : snapshot = encodeSnapshot := by
  funext s
  simp [snapshot,encodeSnapshot,tree_exact,emit_exact,tagged]

end Packed

def entryCheck (root : Bool) (last key value : String) : Result Unit :=
  if !(last < key) || !hexWord 64 value then .error "invalid or unordered entry"
  else if root && !hexWord 2 key then .error "invalid bucket slot"
  else if !root && !validPath key then .error "invalid key"
  else .ok ()

def readPairs (root : Bool) (prev : String) (data : Bytes) : Nat → Result Entries
  | 0 => .error "truncated field"
  | n+1 =>
    if data.isEmpty then .ok []
    else do
      let (key, tail) ← text data
      let (value, rest) ← text tail
      entryCheck root prev key value
      return (key, value) :: (← readPairs root key rest n)

def readBucket (xs : Bytes) (slotName : String) : Result Entries := do
  let data ← strip "bucket" xs
  let entries ← readPairs false "" data (data.length+1)
  if entries.isEmpty then throw "empty bucket"
  if !entries.all (fun kv => slot kv.1 == slotName) then throw "wrong bucket slot"
  return entries

def parentsOK (x y : String) :=
  (x.isEmpty || hexWord 64 x) && (y.isEmpty || (!x.isEmpty && hexWord 64 y))

def readSnapshot (xs : Bytes) : Result Snapshot := do
  let body ← strip "snapshot" xs
  let (x, tail) ← text body
  let (y, data) ← text tail
  if !parentsOK x y then throw "invalid snapshot parent"
  return ⟨x, y, ← readPairs true "" data (data.length+1)⟩

def Fits (s : String) : Prop :=
  (utf8 s).length < 2^64 ∧ string? (utf8 s) = some s

def Ordered (root : Bool) (prev : String) : Entries → Prop
  | [] => True
  | (k,v) :: more =>
    Fits k ∧ Fits v ∧ entryCheck root prev k v = .ok () ∧ Ordered root k more

private theorem next_pair (k v : String) (more : Entries) :
    pairs ((k,v)::more) = frame k ++ (frame v ++ pairs more) := by
  simp [pairs]

private theorem nonempty (k : String) (bs : Bytes) : (frame k ++ bs).isEmpty = false := by
  simp [frame, field, little]

theorem pairs_exact {items : Entries} {root : Bool} {last : String}
    (ordered : Ordered root last items) {fuel : Nat} (enough : items.length < fuel) :
    readPairs root last (pairs items) fuel = .ok items := by
  induction items generalizing last fuel with
  | nil => cases fuel <;> simp_all [readPairs, pairs]
  | cons kv more ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rcases kv with ⟨k,v⟩
      obtain ⟨⟨a,b⟩,⟨c,d⟩,check,tail⟩ := ordered
      simp only [List.length_cons] at enough
      rw [readPairs, next_pair, nonempty, text_exact k _ a b]
      simp [text_exact v _ c d, check, ih tail (fuel := n) (by omega), Bind.bind, Except.bind]
      rfl

theorem budget (items : Entries) : items.length < (pairs items).length + 1 := by
  induction items with
  | nil => simp
  | cons kv more ih =>
    rcases kv with ⟨k,v⟩
    rw [next_pair]
    simp only [frame, field, List.length_append, little_size, List.length_cons]
    omega

theorem snapshot_exact (s : Snapshot) (a : Fits s.first) (b : Fits s.second)
    (p : parentsOK s.first s.second = true) (order : Ordered true "" s.tree) :
    readSnapshot (snapshot s) = .ok s := by
  unfold readSnapshot snapshot
  rw [tag_exact, List.append_assoc]
  simp [Bind.bind, Except.bind, text_exact s.first _ a.1 a.2, text_exact s.second _ b.1 b.2,
        p, pairs_exact order (budget s.tree), pure, Except.pure]

theorem bucket_exact {items : Entries} {tag : String} (order : Ordered false "" items)
    (present : items.isEmpty = false) (same : items.all (fun kv => slot kv.1 == tag) = true) :
    readBucket (bucket items) tag = .ok items := by
  unfold readBucket bucket
  rw [tag_exact]
  simp [Bind.bind, Except.bind, pairs_exact order (budget items), present, same, pure, Except.pure]

#guard address (snapshot {}) == "38c742f4b63413e7d809f3896ca1a97c150cf67129a70e18696d67a943d55d52"

end Tig

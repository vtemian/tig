import Core
import Objects

namespace Tig

structure Row where
  name : String
  expected : String
  next : String
  deriving BEq, Repr

def Row.command (r : Row) := frame r.name ++ (frame r.expected ++ frame r.next)
def Row.seal (r : Row) (prior : String) := address (tagged "event" (frame prior ++ r.command))
def Row.valid (r : Row) :=
  validRef r.name && hexWord 64 r.next && (r.expected.isEmpty || hexWord 64 r.expected)

def Row.attach (r : Row) (target : Snapshot) : Event :=
  ⟨r.name, if r.expected.isEmpty then none else some r.expected, r.next,
   if target.first.isEmpty then none else some target.first,
   if target.second.isEmpty then none else some target.second, target.tree.isEmpty⟩

def magic := utf8 "Tig 1\n"

-- On disk the oldest event comes first. The proof model prepends new events.
def encodeRows (prior : String) : List Row → Bytes
  | [] => frame "" ++ frame prior
  | r :: rs => r.command ++ (frame (r.seal prior) ++ encodeRows (r.seal prior) rs)

def encodeLog (rs : List Row) := magic ++ encodeRows "" rs

namespace Packed

def command (a : ByteArray) (r : Row) : ByteArray :=
  emit (emit (emit a r.name) r.expected) r.next

theorem command_exact (a : ByteArray) (r : Row) :
    unpack (command a r) = unpack a ++ r.command := by
  simp [command,emit_exact,Row.command]

def eventSeal (r : Row) (prior : String) :=
  addressOf (command (emit (pack (tagged "event" [])) prior) r)

@[csimp] theorem compiled_seal : Row.seal = eventSeal := by
  funext r prior
  simp [eventSeal,address_exact,command_exact,emit_exact,tagged,Row.seal]

private def writeRows (a : ByteArray) (prior : String) : List Row → ByteArray
  | [] => emit (emit a "") prior
  | r :: rs =>
    let stamp := r.seal prior
    writeRows (emit (command a r) stamp) stamp rs

private theorem write_exact (a : ByteArray) (prior : String) (rs : List Row) :
    unpack (writeRows a prior rs) = unpack a ++ encodeRows prior rs := by
  induction rs generalizing a prior with
  | nil => simp [writeRows,emit_exact,encodeRows]
  | cons r rs ih => simp [writeRows,ih,emit_exact,command_exact,encodeRows]

def logBytes (rs : List Row) := unpack (writeRows (pack magic) "" rs)

@[csimp] theorem compiled_log : encodeLog = logBytes := by
  funext rs
  rw [logBytes,write_exact,unpack_pack,encodeLog]

end Packed

def verifyRow (prior : String) (r : Row) (stamp : String) : Result Unit :=
  if !(r.valid && hexWord 64 stamp) then .error "invalid event"
  else if stamp != r.seal prior then .error "event seal mismatch"
  else .ok ()

theorem seal_bound {p r s} (ok : verifyRow p r s = .ok ()) :
    r.valid = true ∧ hexWord 64 s = true ∧ s = r.seal p := by
  unfold verifyRow at ok
  split at ok
  · contradiction
  · split at ok <;> simp_all

def readRows (prior : String) (xs : Bytes) : Nat → Result (List Row)
  | 0 => .error "missing journal footer"
  | n+1 => do
    let (name, tail) ← text xs
    if name.isEmpty then
      let (last, rest) ← text tail
      if !rest.isEmpty then throw "trailing journal data"
      if prior.isEmpty || last != prior then throw "invalid journal footer"
      return []
    let (expected, tail) ← text tail
    let (next, tail) ← text tail
    let (stamp, tail) ← text tail
    let r : Row := ⟨name,expected,next⟩
    verifyRow prior r stamp
    return r :: (← readRows stamp tail n)

def readLog (xs : Bytes) : Result (List Row) :=
  let rest := xs.drop magic.length
  if xs.take magic.length != magic then .error "unknown Tig format"
  else if rest.isEmpty then .error "missing journal footer"
  else readRows "" rest (rest.length + 1)

def Encodable (p : String) : List Row → Prop
  | [] => p.isEmpty = false ∧ Fits p
  | r::rs => r.name.isEmpty = false ∧ Fits r.name ∧ Fits r.expected ∧ Fits r.next ∧
    Fits (r.seal p) ∧ verifyRow p r (r.seal p) = .ok () ∧ Encodable (r.seal p) rs

private theorem end_exact (p : String) (h : Fits p) :
    text (frame p) = .ok (p, []) := by
  simpa using text_exact p [] h.1 h.2


theorem rows_exact (rs : List Row) (p : String) (emptyFits : Fits "") (ok : Encodable p rs)
    (fuel : Nat) (size : rs.length < fuel) :
    readRows p (encodeRows p rs) fuel = .ok rs := by
  induction rs generalizing p fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨present, fit⟩ := ok
      rw [readRows, encodeRows, text_exact "" _ emptyFits.1 emptyFits.2]
      have haveName : "".isEmpty = true := rfl
      simp only [Bind.bind, Except.bind, haveName, ↓reduceIte, end_exact _ fit, present]
      simp
      rfl
  | cons r rs ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨name, a,b,c,d,good,tail⟩ := ok
      simp only [List.length_cons] at size
      rw [readRows, encodeRows, Row.command, List.append_assoc, List.append_assoc]
      simp [Bind.bind, Except.bind, text_exact r.name _ a.1 a.2, name,
            text_exact r.expected _ b.1 b.2, text_exact r.next _ c.1 c.2,
            text_exact (r.seal p) _ d.1 d.2, good, ih _ tail n (by omega), pure, Except.pure]

theorem rows_budget (rs : List Row) (p : String) : rs.length < (encodeRows p rs).length := by
  induction rs generalizing p with
  | nil => simp [encodeRows, frame, field]; omega
  | cons r rs ih =>
    have := ih (r.seal p)
    simp only [encodeRows, Row.command, List.length_append, List.length_cons]
    have h : 0 < (frame r.name).length := by simp [frame, field]; omega
    omega

theorem log_exact (emptyFits : Fits "") {rs} (h : Encodable "" rs) : readLog (encodeLog rs) = .ok rs := by
  have size := rows_budget rs ""
  have present : (encodeRows "" rs).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro eq
    simp [eq] at size
  simp [readLog, encodeLog, present]
  exact rows_exact rs "" emptyFits h _ (by omega)

-- The raw prefix before the old footer is preserved byte for byte.
def prefixRows (p : String) : List Row → Bytes
  | [] => []
  | r::rs => r.command ++ (frame (r.seal p) ++ prefixRows (r.seal p) rs)

def lastSeal (p : String) : List Row → String
  | [] => p
  | r::rs => lastSeal (r.seal p) rs

theorem log_extension (rs more : List Row) (p : String) :
    encodeRows p (rs ++ more) = prefixRows p rs ++ encodeRows (lastSeal p rs) more := by
  induction rs generalizing p with
  | nil => simp [prefixRows, lastSeal]
  | cons r rs ih => simp [encodeRows, prefixRows, lastSeal, ih, List.append_assoc]

#guard (match readLog (encodeLog [⟨"main","",address (snapshot {})⟩]) with
        | .ok [_] => true | _ => false)
#guard (match readLog ((encodeLog [⟨"main","",address (snapshot {})⟩]).dropLast) with
        | .error "truncated field" => true | _ => false)

#guard (match verifyRow "" ⟨"main","",address (snapshot {})⟩ (address []) with
        | .error "event seal mismatch" => true | _ => false)

end Tig

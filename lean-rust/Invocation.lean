import PartialIO

namespace Tig

-- One assumption at the adapter boundary. The argument vector is fixed
-- for the process, including the program name. No assumption on which
-- indexes the CLI requests, or on any other operation.
def HostArgs (given : List Bytes) :=
  ∀ (i : UInt32) w v r, Script.Direct .arg i w [(pack [],r)] v →
    match given[i.toNat]? with
    | none => r.errno = 2
    | some bytes => r.errno = 0 ∧ r.bytes = bytes

namespace Script

theorem Issuances.argv {given w t calls v} (h : Issuances w t calls v)
    (host : HostArgs given) : Argv given t := by
  induction h with
  | nil => intro i r h; contradiction
  | @next q w first r u tail later v issued _ ih =>
    intro i reply mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      cases issued with
      | read wrong _ _ | write wrong _ _ _ | empty wrong _ => contradiction
      | other _ _ ret => exact host i w u r (.next ret (.nil _))
    · exact ih i reply mem

theorem At.extend {α} {p rest : Script α} {w t u more}
    (cut : At p w t rest u) (next : Partial rest more) : Partial p (t ++ more) := by
  induction cut with
  | here => exact next
  | next _ _ ih => exact .next (ih next)

theorem At.executing {given w t rest u} (here : At program w t rest u)
    (fit : List.length given < 2^32) (host : HostArgs given) : Executing given t := by
  obtain ⟨_,actual⟩ := here.issued
  exact argv_cut fit (actual.argv host) here.prefix.1

-- The next operation is fixed even if it never returns. For any
-- compatible hypothetical reply the extended trace is a legal cut.
theorem At.pending {given w t q k u} (here : At program w t (.ask q k) u)
    (fit : List.length given < 2^32) (host : HostArgs given) (r : Reply)
    (compatible : Argv given [(q,r)]) : Executing given (t ++ [(q,r)]) := by
  obtain ⟨_,actual⟩ := here.issued
  refine argv_cut fit ?_ (here.extend (.next (.stop _)))
  intro i x mem
  rcases List.mem_append.mp mem with first | last
  · exact actual.argv host i x first
  · exact compatible i x last

theorem At.transfer {given w t q k u} (here : At program w t (.ask q k) u)
    (fit : List.length given < 2^32) (host : HostArgs given) (r : Reply)
    (data : q.op = .read ∨ q.op = .write) : Executing given (t ++ [(q,r)]) := by
  apply here.pending fit host
  intro i x mem
  cases List.mem_singleton.mp mem
  rcases data with h | h <;> contradiction

end Script

-- Both clauses use the same initial world, argv and executable main.
-- Error values in the denotational model may include nontermination.
structure RootIO (given : List Bytes) (w : IO.RealWorld) : Prop where
  always : ∀ {t p u}, Script.At program w t p u →
    Executing given t ∧ ∃ calls, Script.Issuances w t calls u
  pending : ∀ {t q k u}, Script.At program w t (.ask q k) u →
    ∀ r, Argv given [(q,r)] → Executing given (t ++ [(q,r)])
  ends : ∀ {code v}, main w = EStateM.Result.ok code v ↔
    ∃ t calls, Script.At program w t (.done code) v ∧ Script.Issuances w t calls v ∧
      Exited t code ∧ Invoked given t code
  error : ∀ {e v}, main w = EStateM.Result.error e v ↔
    ∃ t q k u, Script.At program w t (.ask q k) u ∧ Executing given t ∧
      Script.single q u = EStateM.Result.error e v

theorem root_contract {given} (fit : List.length given < 2^32)
    (host : HostArgs given) (w : IO.RealWorld) : RootIO given w where
  always here := ⟨here.executing fit host,here.issued⟩
  pending here := here.pending fit host
  ends := by
    intro code v
    constructor
    · intro ok
      obtain ⟨t,calls,here,exit,actual⟩ := main_calls ok
      exact ⟨t,calls,here,actual,exit,argv_outcome fit (actual.argv host) here.finished⟩
    · rintro ⟨_,_,here,_,exit,_⟩
      exact main_exit.mpr ⟨_,here,exit⟩
  error := by
    intro e v
    rw [main_error]
    constructor
    · rintro ⟨_,_,_,_,here,err⟩
      exact ⟨_,_,_,_,here,here.executing fit host,err⟩
    · rintro ⟨_,_,_,_,here,_,err⟩
      exact ⟨_,_,_,_,here,err⟩

end Tig

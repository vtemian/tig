import Wire

namespace Tig

inductive Op where
  | read | write | mkdir | directory | lock | file | unlink | create | sync | close | rename | arg
  deriving BEq, DecidableEq, Repr, Inhabited

structure Request where
  op : Op
  fd : UInt32
  bytes : Bytes := []
  deriving BEq, Repr

structure Reply where
  errno : UInt32
  value : UInt32
  raw : ByteArray

-- Retain the host's packed reply. Consumers choose when to materialize
-- a list. The file model still talks about the exact sequence of bytes.
def pack (xs : Bytes) : ByteArray := ⟨xs.toArray⟩
def unpack (buf : ByteArray) : Bytes := buf.data.toList
def Reply.bytes (r : Reply) := unpack r.raw

@[simp] theorem unpack_pack (xs : Bytes) : unpack (pack xs) = xs := by
  simp [unpack,pack]

@[simp] theorem pack_unpack (buf : ByteArray) : pack (unpack buf) = buf := by
  cases buf
  simp [unpack,pack]

abbrev Trace := List (Request × Reply)

-- A continuation describes all possible normal returns of one host request.
inductive Script (α : Type) where
  | done (a : α)
  | ask (r : Request) (next : Reply → Script α)

namespace Script
variable {α β : Type}

def thenDo (p : Script α) (f : α → Script β) : Script β :=
  match p with
  | .done a => f a
  | .ask req k => .ask req (fun answer => thenDo (k answer) f)

instance : Monad Script where
  pure := done
  bind := thenDo

def call (op : Op) (fd : UInt32) (bytes : Bytes := []) : Script Reply :=
  .ask ⟨op,fd,bytes⟩ done

inductive Runs : Script α → Trace → α → Prop where
  | done (a : α) : Runs (.done a) [] a
  | ask {q : Request} {k : Reply → Script α} {r tail a} :
    Runs (k r) tail a → Runs (.ask q k) ((q,r)::tail) a

theorem bind_runs (p : Script α) (k : α → Script β) {t b}
    (h : Runs (p >>= k) t b) :
    ∃ a left right, t = left ++ right ∧ Runs p left a ∧ Runs (k a) right b := by
  induction p generalizing t with
  | done a => exact ⟨a,[],t,rfl,.done a,h⟩
  | ask q f ih =>
    change Runs (.ask q (fun r => f r >>= k)) t b at h
    cases h with
    | @ask _ _ r tail _ run =>
      obtain ⟨a,l,u,eq,first,last⟩ := ih r run
      exact ⟨a,(q,r)::l,u,by rw [eq]; rfl,.ask first,last⟩

theorem call_runs {op fd data t r} (h : Runs (call op fd data) t r) :
    t = [(⟨op,fd,data⟩,r)] := by
  cases h with
  | ask rest => cases rest; rfl

-- The FFI returns (errno, result or byte count, bytes). Only this primitive
-- and Lean's runtime can cause external effects in the interpreter.
@[extern "tig_call"]
private opaque host (op fd : UInt32) (data : @& ByteArray) : IO (UInt32 × UInt32 × ByteArray)

def execute (p : Script α) : IO { a : α // ∃ t, Runs p t a } :=
  match p with
  | .done a => pure ⟨a, [], .done a⟩
  | .ask req k => do
    let (error, value, bytes) ← host req.op.ctorIdx.toUInt32 req.fd ⟨req.bytes.toArray⟩
    let r : Reply := ⟨error,value,bytes⟩
    let result ← execute (k r)
    return ⟨result.val, by
      obtain ⟨t, h⟩ := result.property
      exact ⟨(req,r)::t, .ask h⟩⟩

end Script
end Tig

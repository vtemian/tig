import Wire

namespace Tig

inductive Op where
  | read | write | mkdir | directory | lock | file | unlink | create | sync | close | rename | arg
  deriving BEq, DecidableEq, Repr, Inhabited

structure Reply where
  errno : UInt32
  value : UInt32
  raw : ByteArray

-- Retain the host's packed reply. Consumers choose when to materialize
-- a list. The file model still talks about the exact sequence of bytes.
def pack (xs : Bytes) : ByteArray := ⟨xs.toArray⟩
def unpack (buf : ByteArray) : Bytes := buf.data.toList
def Reply.bytes (r : Reply) := unpack r.raw

-- Only writes can carry a full replacement journal. Keep the existing
-- list representation for short arguments, including empty requests.
abbrev Payload : Op → Type
  | .write => ByteArray
  | _ => Bytes

scoped instance : Coe Bytes ByteArray := ⟨pack⟩
scoped instance : Repr ByteArray := ⟨fun a n => reprPrec (unpack a) n⟩

structure Request where
  op : Op
  fd : UInt32
  data : Payload op

abbrev Payload.ofBytes (op : Op) (xs : Bytes) : Payload op := by
  cases op <;> first | exact xs | exact pack xs

def Request.raw (q : Request) : ByteArray :=
  match q with
  | ⟨op,_,data⟩ => by cases op <;> first | exact data | exact pack data

def Request.bytes (q : Request) := unpack q.raw

@[simp] theorem unpack_pack (xs : Bytes) : unpack (pack xs) = xs := by
  simp [unpack,pack]

theorem Request.payload_exact (op : Op) (fd : UInt32) (xs : Bytes) :
    Request.bytes ⟨op,fd,Payload.ofBytes op xs⟩ = xs := by
  cases op <;> exact unpack_pack xs

@[simp] theorem pack_unpack (buf : ByteArray) : pack (unpack buf) = buf := by
  cases buf
  simp [unpack,pack]

-- Avoid boxing every byte in a temporary Array between the wire model
-- and the host buffer. Both loops are tail recursive and preserve order.
private def pushAll (a : ByteArray) : Bytes → ByteArray
  | [] => a
  | b::bs => pushAll (a.push b) bs

private theorem pushAll_exact (a : ByteArray) (bs : Bytes) :
    unpack (pushAll a bs) = unpack a ++ bs := by
  induction bs generalizing a with
  | nil => simp [pushAll]
  | cons b bs ih =>
    rw [pushAll,ih]
    cases a
    simp [ByteArray.push,unpack]

def packBytes (bs : Bytes) := pushAll ByteArray.empty bs

@[csimp] theorem compiled_pack : pack = packBytes := by
  funext bs
  have eq : unpack (packBytes bs) = bs := by
    rw [packBytes,pushAll_exact]
    rfl
  exact (congrArg pack eq).symm.trans (pack_unpack _)

private theorem previous (i : USize) (pos : 0 < i) :
    (i-1).toNat + 1 = i.toNat := by
  have h := USize.lt_iff_toNat_lt.mp pos
  have one : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt_32 (by decide)
  rw [USize.toNat_zero] at h
  rw [USize.toNat_sub_of_le i 1 (by rw [USize.le_iff_toNat_le,one]; omega),one]
  omega

private def collectBytes (a : ByteArray) (i : USize) (bound : i.toNat ≤ a.size)
    (tail : Bytes) : Bytes :=
  if pos : 0 < i then
    have step := previous i pos
    collectBytes a (i-1) (by omega) (a.uget (i-1) (by omega) :: tail)
  else tail
termination_by i.toNat
decreasing_by omega

private theorem collected (a : ByteArray) (i : USize) (bound : i.toNat ≤ a.size)
    (tail : Bytes) : collectBytes a i bound tail = (unpack a).take i.toNat ++ tail := by
  rw [collectBytes]
  split
  · next pos =>
    have step := previous i pos
    have n : (i-1).toNat < (unpack a).length := by
      have size : (unpack a).length = a.size := by cases a; simp [unpack,ByteArray.size]
      omega
    rw [collected,← step,List.take_succ_eq_append_getElem n,List.append_assoc]
    cases a
    rfl
  · next zero =>
    have eq : i = 0 := by
      apply USize.toNat_inj.mp
      rw [USize.lt_iff_toNat_lt,USize.toNat_zero] at zero
      rw [USize.toNat_zero]
      omega
    simp [eq]
termination_by i.toNat
decreasing_by omega

def unpackBytes (a : ByteArray) : Bytes :=
  if fit : a.size < USize.size then
    collectBytes a (USize.ofNat a.size) (Nat.le_of_eq (USize.toNat_ofNat_of_lt' fit)) []
  else a.data.toList

@[csimp] theorem compiled_unpack : unpack = unpackBytes := by
  funext a
  unfold unpackBytes
  split
  · next fit =>
    rw [collected,USize.toNat_ofNat_of_lt' fit,List.append_nil]
    rw [List.take_of_length_le (by cases a; simp [unpack,ByteArray.size])]
  · rfl

#guard show Bool from Id.run do
  let bytes := List.range 513 |>.map Nat.toUInt8
  return unpackBytes (packBytes bytes) == bytes && unpackBytes (packBytes []) == []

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
  .ask ⟨op,fd,Payload.ofBytes op bytes⟩ done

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
    t = [(⟨op,fd,Payload.ofBytes op data⟩,r)] := by
  cases h with
  | ask rest => cases rest; rfl

end Script
end Tig

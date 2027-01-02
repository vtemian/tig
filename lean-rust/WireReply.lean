import WireIndex
import Reply

namespace Tig.Numbered.WireReply
open Correspondence WireIndex

variable {a : Dictionary} {es : List WireEvent} {rs : List Entry}

def current (a : Dictionary) (rs : List Entry) (q : Bytes) : Result Bytes :=
  let n := refID a rs q
  if n = 0 then .error "unknown ref"
  else match a.names[n]? with
    | none => .error "invalid token"
    | some id => .ok (line id)

theorem head_from_events (seed : a.Seeded) (h : Correspondence.Aligned a es rs) (q) :
    current a rs q = if lastID q [] es.reverse = [] then .error "unknown ref"
      else .ok (line (lastID q [] es.reverse)) := by
  have found := replay_head seed h q
  have zero : refID a rs q = 0 ↔ lastID q [] es.reverse = [] :=
    ⟨fun eq => Dictionary.unique_token (found.trans (congrArg some eq)) seed.1,
     fun eq => Option.some.inj (found.symm.trans ((congrArg a.lookup eq).trans seed.1))⟩
  simp [current,zero,(a.faithful _ _).mp found]

def ids (a : Dictionary) (q : Bytes) (rs : List Entry) :=
  rs.filterMap fun r => if a.lookup q = some r.name then some a.names[r.next]? else none

def wire (q : Bytes) (es : List WireEvent) :=
  es.filterMap fun e => if q = e.name then some e.next else none

theorem spellings (h : Correspondence.Aligned a es rs) (q) :
    ids a q rs = (wire q es).map some := by
  induction h with
  | nil => rfl
  | @cons e es r rs p _ ih =>
    have iff : a.lookup q = some r.name ↔ q = e.name :=
      ⟨fun hit => Dictionary.unique_token hit p.name,fun eq => eq ▸ p.name⟩
    unfold ids wire at *
    simp only [List.filterMap_cons,iff,(a.faithful _ _).mp p.next]
    by_cases same : q = e.name
    · subst q; simp [ih]
    · simp [same,ih]

def array (xs : List Bytes) := 91 :: (comma (xs.map (fun bs =>
  34 :: (bs.flatMap escapeByte ++ [34]))) ++ [93])

-- Keep the final newline at the CLI boundary. Read earlier entries
-- first, checking each numeric spelling rather than silently skipping it.
def history (a : Dictionary) (rs : List Entry) (q : Bytes) : Result Bytes := do
  let _ ← current a rs q
  let some values := (ids a q rs).reverse.mapM id | .error "invalid token"
  return array values

private theorem sequence_some (xs : List Bytes) :
    ((xs.map some).mapM id : Option (List Bytes)) = some xs := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [List.mapM_cons,ih]

theorem log_from_events (seed : a.Seeded) (h : Correspondence.Aligned a es rs) (q) :
    history a rs q = if lastID q [] es.reverse = [] then .error "unknown ref"
      else .ok (array (wire q es.reverse)) := by
  rw [history,head_from_events seed h,spellings h,← List.map_reverse]
  have rev : wire q es.reverse = (wire q es).reverse := List.filterMap_reverse
  rw [rev,sequence_some]
  split <;> rfl

-- For the real CLI, wire IDs are the UTF-8 bytes of the decoded rows.
private theorem encoded_match {q name : String} : utf8 q = utf8 name ↔ name = q :=
  ⟨fun eq => (utf8_injective eq).symm,fun eq => eq ▸ rfl⟩

theorem last_view (bs : List BoundRow) (q : String) :
    lastID (utf8 q) [] (sequence (bs.map Prod.fst)).reverse =
      ((head q (Numbered.history bs)).map utf8).getD [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,sequence,List.reverse_cons,after,ih]
    simp [event,encoded_match,Numbered.history,head,bindEvent,Row.attach]
    split <;> rfl

theorem wire_view (bs : List BoundRow) (q : String) :
    wire (utf8 q) (sequence (bs.map Prod.fst)) =
      (bs.filter fun p => p.1.name == q).map (fun p => utf8 p.1.next) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold wire at *
    simp [sequence,event,encoded_match,List.filterMap_cons,List.filter_cons]
    by_cases same : b.1.name = q <;> simp [same,ih]

private theorem nonempty (seed : a.Seeded) {bs} (all : a.Covers bs) {q id}
    (hit : head q (Numbered.history bs) = some id) : utf8 id ≠ [] := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    change (if (bindEvent b).name == q then some (bindEvent b).next else _) = _ at hit
    split at hit
    · cases hit
      obtain ⟨n,named⟩ := all (bindEvent b).next (by simp [Dictionary.symbols])
      intro empty
      rw [empty,seed.1] at named
      cases named
    · exact ih (fun s m => all s (by simp [Dictionary.symbols,m])) hit

theorem replies (seed : a.Seeded) (v : View) (all : a.Covers v.rows.reverse) (q : String) :
    let rows := entries (a.index seed) v.rows.reverse
    current a rows (utf8 q) = tipReply v q ∧
      (history a rows (utf8 q)).map line = logReply v q := by
  dsimp only
  rw [head_from_events seed (actual seed all),log_from_events seed (actual seed all),last_view]
  have earlier (es) : wire (utf8 q) (List.reverse es) = (wire (utf8 q) es).reverse :=
    List.filterMap_reverse
  rw [earlier,wire_view,← List.map_reverse,← List.filter_reverse,List.reverse_reverse]
  unfold logReply tipReply
  have reflLog : v.log = Numbered.history v.rows.reverse := rfl
  rw [reflLog]
  cases hit : head q (Numbered.history v.rows.reverse) with
  | none => exact ⟨rfl,rfl⟩
  | some id =>
    have ne := nonempty seed all hit
    simp [ne,line,idLine,Except.map,array,jsonArray,quoted,Function.comp_def]

end Tig.Numbered.WireReply

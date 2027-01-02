import AppliedEdit

namespace Tig.Tx
open Numbered WireFrame

variable {c : Command} {args : List String} {dir : UInt32} {path : String}
  {t work rest : Trace} {p : Proposal} {data : Bytes} {v : View}

-- Keep the exact object installation separate from the journal
-- replacement and the two directory barriers in the receipt.
def Receipt (dir : UInt32) (p : Proposal) (ops t : Trace) :=
  ∃ mid first journal last sync closed out,
    t = ops ++ (⟨.sync,dir,[]⟩,first)::(journal ++
      [(⟨.sync,dir,[]⟩,sync),(⟨.close,dir,[]⟩,closed),(⟨.write,1,idLine p.row.next⟩,out)]) ∧
    Step.Completed dir 0 (objectSteps p.batch) ops mid ∧ first.errno = 0 ∧
    Step.Replacement.Installed dir "journal" p.bytes journal last ∧
    sync.errno = 0 ∧ out.errno = 0 ∧ Writing.Sent 1 (idLine p.row.next) out

theorem Receipt.objects {ops} (h : Receipt dir p ops t) :
    ∃ mid, Step.Completed dir 0 (objectSteps p.batch) ops mid := by
  obtain ⟨mid,_,_,_,_,_,_,_,done,_⟩ := h
  exact ⟨mid,done⟩

theorem receipt {bytes closed out} (good : Reply.errno out = 0)
    (last : Script.Runs (finish dir (.ok (.publish p))) rest (.ok bytes)) :
    ∃ ops, Receipt dir p ops (rest ++ [(⟨.close,dir,[]⟩,closed),(⟨.write,1,bytes⟩,out)]) := by
  obtain ⟨rfl,sync,⟨ops,first,journal,mid,fd,rfl,done,ok,placed,_⟩,valid⟩ :=
    OrderedInstall.receipt last
  exact ⟨ops,mid,first,journal,fd,sync,closed,out,by simp [List.append_assoc],
    done,ok,placed,valid,good,Writing.sent _ _ _⟩

structure Opened (dir : UInt32) (v : View) (replay load : Trace) (a : Dictionary)
    (seed : a.Seeded) (ids : List Nat) (front : Bytes) : Prop where
  loaded : WireCache.Loaded dir replay v
  journal : ∃ get raw, replay = get ++ load ∧
    Script.Runs ((Probe.get "journal").run dir) get (.ok (some raw)) ∧
    readLog raw = .ok (v.rows.map Prod.fst)
  walk : Probe.Walk dir load
  old : Prefix v front a seed
  cache : Cache dir load v a seed ids
  source : MergeDecision.Source dir replay v a seed
  ground : ∀ f, Probe.Stable dir f load → Grounded f v.rows

theorem opened_receipt {replay} (loaded : WireCache.Loaded dir replay v) :
    ∃ load ids front, ∃ (a : Dictionary) (seed : a.Seeded), Opened dir v replay load a seed ids front := by
  have ⟨get,load,raw,eq,file,read,walk,rows,a,seed,cover,prior,table,ids,cache,history⟩ := loaded
  refine ⟨load,ids,_,a,seed,loaded,⟨get,raw,eq,file,read⟩,walk,⟨cover,prior⟩,
    ⟨⟨table,cache⟩,history⟩,⟨cover,get,load,table,ids,eq,cache,history⟩,?_⟩
  intro f stable
  obtain ⟨_,idx,h⟩ := WireCache.attach rows
  exact fun pair mem => ((Power.visited h).2 stable).1 pair (List.mem_reverse.mpr mem)

def Success (c : Command) (path : String) (t : Trace) (dir : UInt32) (data : Bytes)
    (v : View) (load work ops : Trace) (a : Dictionary) (seed : a.Seeded) (ids : List Nat)
    (front : Bytes) (p : Proposal) :=
  ∃ setup replay rest, t = setup ++ replay ++ work ++ rest ∧ Attached c path data dir setup ∧
    Opened dir v replay load a seed ids front ∧ Receipt dir p ops rest

-- Only the writer and its dispatch equality are parameters. Reconstruct
-- the cache, exact planning calls and both barriers from CLI status zero.
theorem success (old : c.create = false) (writer : Bytes → View → Probe Proposal)
    (command : ∀ data v, Existing.after c data v = Writing.submit (writer data v))
    (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t 0) :
    ∃ dir data v load work ops ids front p, ∃ (a : Dictionary) (seed : a.Seeded),
      Success c path t dir data v load work ops a seed ids front p ∧
      Script.Runs ((writer data v).run dir) work (.ok p) := by
  obtain ⟨dir,v,data,work,action,bytes,input,opening,lock,replay,rest,closed,out,valid,
    stdin,opened,held,_,loaded,ran,last,rfl,good,_⟩ := Existing.success old which run
  rw [command] at ran
  obtain ⟨result,probed,eq⟩ := Writing.planned ran
  cases result with
  | error => contradiction
  | ok p =>
    cases eq
    obtain ⟨ops,receipt⟩ := receipt (closed := closed) good last
    obtain ⟨load,ids,front,a,seed,src⟩ := opened_receipt loaded
    rw [← old] at opened
    let setup := input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ []
    exact ⟨dir,data,v,load,work,ops,ids,front,p,a,seed,
      ⟨setup,replay,_,by simp [setup,List.append_assoc],⟨input,opening,lock,[],stdin,
        valid,opened,held,by simp [old],rfl⟩,src,receipt⟩,probed⟩

end Tig.Tx

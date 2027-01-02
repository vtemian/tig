import Access

namespace Tig

-- Index the actual repository forms, including both spellings of merge.
inductive Command where
  | init
  | head (ref : String)
  | log (ref : String)
  | recover
  | list (id : String)
  | cat (id path : String)
  | branch (name id : String)
  | edit (cmd : EditCommand) (name expected : String)
  | merge (name expected incoming : String) (guard : Option String)

namespace Command

def words : Command → List String
  | .init => ["init"]
  | .head ref => ["head",ref]
  | .log ref => ["log",ref]
  | .recover => ["recover"]
  | .list id => ["ls",id]
  | .cat id path => ["cat",id,path]
  | .branch name id => ["branch",name,id]
  | .edit (.put key) name expected => ["put",name,expected,key]
  | .edit (.rm key) name expected => ["rm",name,expected,key]
  | .edit .snapshot name expected => ["snapshot",name,expected]
  | .merge name expected incoming none => ["merge",name,expected,incoming]
  | .merge name expected incoming (some id) => ["merge",name,expected,incoming,"--require",id]

def create : Command → Bool
  | .init => true
  | _ => false

def consumes : Command → Bool
  | .edit (.put _) _ _ | .edit .snapshot _ _ => true
  | _ => false

def plan (c : Command) (data : Bytes) : Probe Plan :=
  match c with
  | .init => do return .publish (← Tig.init)
  | .head ref => do
    let v ← openView
    return .answer (← (fun v : View => do return idLine (← v.current ref)) v)
  | .log ref => do return .answer (← (← openView).history ref)
  | .recover => recoverPlan
  | .list id => do
    let v ← openView
    return .answer (← (fun v : View => do return jsonObject (← v.entries id)) v)
  | .cat id key => catPlan id key
  | .branch name id => do return .publish (← fork (← openView) name id)
  | .edit cmd name expected => cmd.plan name expected data
  | .merge name expected other guard => mergePlan name expected other guard

def call (c : Command) (path : String) : Script (Result Bytes) :=
  if c.consumes then do
    let r ← Script.call .read 0
    if r.errno != 0 then return .error "input error"
    repository path c.create (fun _ => c.plan r.bytes)
  else repository path c.create (fun _ => c.plan [])

theorem dispatch_exact (c : Command) (path : String) : dispatch path c.words = c.call path := by
  cases c with
  | edit cmd _ _ => cases cmd <;> rfl
  | merge _ _ _ guard => cases guard <;> rfl
  | _ => rfl

-- Conversely reject every argument list outside the indexed language.
theorem complete (path : String) (cmd : List String) :
    (∃ c : Command, c.words = cmd) ∨ dispatch path cmd = .done (.error "usage") := by
  simp only [dispatch]
  split
  · exact .inl ⟨.init,rfl⟩
  · exact .inl ⟨.head _,rfl⟩
  · exact .inl ⟨.log _,rfl⟩
  · exact .inl ⟨.recover,rfl⟩
  · exact .inl ⟨.list _,rfl⟩
  · exact .inl ⟨.cat _ _,rfl⟩
  · exact .inl ⟨.branch _ _,rfl⟩
  · exact .inl ⟨.edit (.put _) _ _,rfl⟩
  · exact .inl ⟨.edit (.rm _) _ _,rfl⟩
  · exact .inl ⟨.edit .snapshot _ _,rfl⟩
  · exact .inl ⟨.merge _ _ _ none,rfl⟩
  · exact .inl ⟨.merge _ _ _ (some _),rfl⟩
  · exact .inr rfl

def Input (c : Command) (data : Bytes) (t : Trace) :=
  if c.consumes then ∃ r, Reply.errno r = 0 ∧ data = r.bytes ∧ t = [(⟨.read,0,[]⟩,r)]
  else data = [] ∧ t = []

theorem supplied {c : Command} {path t answer}
    (h : Script.Runs (dispatch path c.words) t answer) :
    (c.consumes = true ∧ answer = .error "input error" ∧
      ∃ r, Reply.errno r ≠ 0 ∧ t = [(⟨.read,0,[]⟩,r)]) ∨
    ∃ data input ops, c.Input data input ∧ t = input ++ ops ∧
      Script.Runs (repository path c.create (fun _ => c.plan data)) ops answer := by
  rw [dispatch_exact,call] at h
  split at h
  · next takes =>
    obtain ⟨r,_,ops,rfl,stdin,rest⟩ := Script.bind_runs _ _ h
    rw [Script.call_runs stdin]
    split at rest
    · next failed =>
      cases rest
      exact .inl ⟨takes,rfl,r,by simpa using failed,rfl⟩
    · next good =>
      exact .inr ⟨r.bytes,_,ops,by rw [Input,if_pos takes]; exact ⟨r,by simpa using good,rfl,rfl⟩,rfl,rest⟩
  · next skipped => exact .inr ⟨[],[],_,by simp [Input,skipped],rfl,h⟩

-- The fd, input bytes and both subtraces are extracted from this CLI
-- execution, not assumed as independent runs. In particular every zero
-- status comes from a successfully reported plan after directory close.
theorem completed {c : Command} {args path t}
    (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t 0) :
    directoryPath path ∧ ∃ data input dir opening lock parent before rest closed action bytes out,
      c.Input data input ∧ OpenedDir path c.create dir opening ∧ Reply.errno lock = 0 ∧
      (if c.create then Script.Runs (syncParent dir) parent true else parent = []) ∧
      t = input ++ opening ++ [(⟨.lock,dir,[]⟩,lock)] ++ parent ++ before ++ rest ++
        [(⟨.close,dir,[]⟩,closed),(⟨.write,1,bytes⟩,out)] ∧ Reply.errno out = 0 ∧
      Script.Runs ((c.plan data).run dir) before (.ok action) ∧
      Script.Runs (finish dir (.ok action)) rest (.ok bytes) := by
  obtain ⟨bytes,_,out,cmd,sent,rfl⟩ := routed_zero which run
  rcases supplied cmd with ⟨_,bad,_⟩ | ⟨data,input,ops,stdin,rfl,db⟩
  · contradiction
  · obtain ⟨valid,dir,o,l,s,a,b,closed,action,opened,lock,sync,rfl,read,done⟩ := repository_success db
    exact ⟨valid,data,input,dir,o,l,s,a,b,closed,action,bytes,out,stdin,opened,lock,sync,
      by simp [List.append_assoc],sent,read,done⟩

theorem rejected {c : Command} {args path t}
    (which : route args = some (path,c.words)) (run : Script.Runs (choose args) t 3) :
    NoInstall t ∧ ∃ data input dir opening before closed out,
      c.Input data input ∧ Probe.ReadOnly before ∧
      Script.Runs ((c.plan data).run dir) before (.error "conflict") ∧
      t = input ++ opening ++ before ++ [(⟨.close,dir,[]⟩,closed),
        (⟨.write,2,line (utf8 "conflict")⟩,out)] := by
  obtain ⟨_,out,cmd,safe,rfl⟩ := routed_three which run
  refine ⟨no_install_append safe (by simp [NoInstall]),?_⟩
  rcases supplied cmd with ⟨_,bad,_⟩ | ⟨data,input,ops,stdin,rfl,db⟩
  · exact False.elim ((by decide : "conflict" ≠ "input error") (Except.error.inj bad))
  · obtain ⟨_,dir,before,ro,read,opening,closed,rfl⟩ := repository_conflict db
    exact ⟨data,input,dir,opening,before,closed,out,stdin,ro,read,by simp [List.append_assoc]⟩

end Command
end Tig

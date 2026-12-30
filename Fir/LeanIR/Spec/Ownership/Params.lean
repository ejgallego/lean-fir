import Fir.LeanIR.Spec.Ownership.Soundness

/-! Relate the two-array parameter loop of the machine to list induction.
This also recovers the ABI of every stored closure field from ObjectWF. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {ps : List Param} {vs : List (Value a)}
  {v : Value a} {t u : ImpureType}

def HasType (v : Value a) (t : ImpureType) : Prop := checkedValue v t = .ok v

private theorem stream {s : Subarray (Value a)} (e : s.toList = v :: vs) :
    ∃ rest, Std.Stream.next? s = some (v, rest) ∧ rest.toList = vs := by
  have pos : 0 < s.size := by rw [← Subarray.length_toList,e]; simp
  have lt : s.start < s.stop := by change 0 < s.stop - s.start at pos; omega
  have eq : s[0] = v := by rw [Subarray.getElem_eq_getElem_toList]; simp [e]
  simp only [Std.Stream.next?,lt,↓reduceDIte]
  refine ⟨s.drop 1,?_,?_⟩
  · simp [Subarray.getElem_eq_getElem_array] at eq
    simp [eq,Subarray.drop,Nat.min_eq_left lt]; rfl
  · simp [Subarray.toList_drop,e]

private def loop (p : Param) (state : Env a × Subarray (Value a)) :
    Exec (ForInStep (Env a × Subarray (Value a))) := do
  match Std.Stream.next? state.2 with
  | none => return .done state
  | some (v, rest) =>
    let t ← need (ImpureType.ofExpr? p.type)
    return .yield ((p.fvarId, ← checkedValue v t) :: state.1, rest)

private def bindList (env : Env a) : List Param → List (Value a) → Exec (Env a)
  | [], _ => .ok env
  | _, [] => .error .invalid
  | p :: ps, v :: vs => do
    let t ← need (ImpureType.ofExpr? p.type)
    bindList ((p.fvarId, ← checkedValue v t) :: env) ps vs

private theorem loop_eq (env : Env a) (s : Subarray (Value a)) (len : ps.length = vs.length)
    (e : s.toList = vs) :
    (do let r ← forIn ps (env,s) loop; pure r.1 : Exec _) = bindList env ps vs := by
  induction ps generalizing env s vs with
  | nil => rfl
  | cons p ps ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨rest,next,eq⟩ := stream e
      simp only [List.forIn_cons,loop,next,bindList]
      cases ty : need (ImpureType.ofExpr? p.type) with
      | error => rfl
      | ok t =>
        simp only [Bind.bind, Except.bind]
        cases ck : checkedValue v t with
        | error => rfl
        | ok w => exact ih _ rest (Nat.succ.inj len) eq

private theorem bind_eq (env : Env a) {ps : Array Param} {vs : Array (Value a)}
    (len : ps.size = vs.size) : bindParams env ps vs = bindList env ps.toList vs.toList := by
  have h := loop_eq env (ps := ps.toList) (vs := vs.toList) vs[*...*]
    (by simpa using len) Array.toList_mkSlice_rii
  rw [Array.forIn_toList] at h
  unfold bindParams
  rw [show ensure .fir (ps.size == vs.size) = .ok () by simp [len,ensure]]
  exact h

/-- A successful binding has one value for each parameter, of its declared type. -/
theorem bindParams_typed {env out : Env a} {ps : Array Param} {vs : Array (Value a)}
    (ok : bindParams env ps vs = .ok out) :
    ps.size = vs.size ∧ ∀ q ∈ ps.toList.zip vs.toList,
      ∃ t w, ImpureType.ofExpr? q.1.type = some t ∧ checkedValue q.2 t = .ok w := by
  by_cases size : ps.size = vs.size
  · refine ⟨size, ?_⟩
    rw [bind_eq _ size] at ok
    clear size
    generalize ps.toList = xs at *
    generalize vs.toList = ys at *
    induction xs generalizing env ys with
    | nil => intro q mem; simp at mem
    | cons p ps ih =>
      cases ys with
      | nil => intro q mem; simp at mem
      | cons v vs =>
        simp only [bindList, Bind.bind, Except.bind] at ok
        cases ty : ImpureType.ofExpr? p.type with
        | none => simp [ty, need] at ok
        | some t =>
          simp only [ty, need] at ok
          cases ck : checkedValue v t with
          | error => simp [ck] at ok
          | ok w =>
            simp only [ck] at ok
            intro q mem
            rcases List.mem_cons.mp mem with rfl | mem
            · exact ⟨t, w, ty, ck⟩
            · exact ih vs ok q mem
  · simp [bindParams,ensure,size,Bind.bind,Except.bind] at ok

inductive Inputs : List Param → List (Value a) → Prop where
  | nil : Inputs [] []
  | cons {p : Param} {v t ps vs : _} : ImpureType.ofExpr? p.type = some t →
      HasType v t → Inputs ps vs → Inputs (p :: ps) (v :: vs)


/-- The first value that does not bind must be an object word of the wrong
representation. At an erased or void parameter that is a heap reference, whose
share would be lost. A binding failure for any other reason is not a witness. -/
inductive Mismatch : List Param → List (Value a) → Prop where
  | here {p : Param} {v t ps vs : _} : ImpureType.ofExpr? p.type = some t →
      (t = .object ∨ t = .tagged ∨ t = .erased ∨ t = .void) → HasType v .tobject →
      checkedValue v t = .error .invalid → Mismatch (p :: ps) (v :: vs)
  | there {p : Param} {v w t ps vs : _} : ImpureType.ofExpr? p.type = some t →
      checkedValue v t = .ok w → Mismatch ps vs → Mismatch (p :: ps) (v :: vs)

theorem Mismatch.bindAt {ps : Array Param} {vs : Array (Value a)}
    (bad : Mismatch ps.toList vs.toList) (env : Env a) :
    bindParams env ps vs = .error .invalid := by
  by_cases size : ps.size = vs.size
  · rw [bind_eq _ size]
    clear size
    generalize ps.toList = xs at *
    generalize vs.toList = ys at *
    induction bad generalizing env with
    | here ty _ _ fail => simp [bindList,ty,need,fail,Bind.bind,Except.bind]
    | there ty val _ ih =>
      simp [bindList,ty,need,val,Bind.bind,Except.bind,ih]
  · simp [bindParams,ensure,size,Bind.bind,Except.bind]

def pairs (ps : List Param) (vs : List (Value a)) : Env a :=
  (ps.zip vs).map fun (p,v) => (p.fvarId,v)

theorem Inputs.length (ok : Inputs ps vs) : ps.length = vs.length := by
  induction ok <;> simp_all

theorem Inputs.bindAt (scope : Env a) {ps : Array Param} {vs : Array (Value a)} (ok : Inputs ps.toList vs.toList) :
    bindParams scope ps vs = .ok ((pairs ps.toList vs.toList).reverse ++ scope) := by
  rw [bind_eq _ (by simpa using ok.length)]
  suffices ∀ env, bindList env ps.toList vs.toList =
      .ok ((pairs ps.toList vs.toList).reverse ++ env) by exact this scope
  generalize ps.toList = ps' at *
  generalize vs.toList = vs' at *
  induction ok with
  | nil => intro; rfl
  | cons ty val _ ih =>
    intro env
    unfold HasType at val
    simp [bindList,ty,need,val,Bind.bind,Except.bind,ih,pairs]

theorem Inputs.bind {ps : Array Param} {vs : Array (Value a)} (ok : Inputs ps.toList vs.toList) :
    bindParams [] ps vs = .ok (pairs ps.toList vs.toList).reverse := by
  simpa using ok.bindAt []

/-- The value that a parameter receives. An erased parameter replaces an
immediate argument by `.erased`; every other parameter keeps its argument. -/
def Canon (v w : Value a) : Prop := w = v ∨ (w = .erased ∧ v.loc? = none)

theorem Canon.loc {v w : Value a} (c : Canon v w) : w.loc? = v.loc? := by
  rcases c with rfl | ⟨rfl,none⟩
  · rfl
  · rw [none]; rfl

theorem checked_canon {v w : Value a} {t : ImpureType} (h : checkedValue v t = .ok w) :
    HasType w t ∧ Canon v w := by
  unfold checkedValue at h
  split at h
  next er =>
    obtain ⟨_,test,h⟩ := bind_ok h
    cases h
    have ok := ensure_ok test
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
    refine ⟨?_,.inr ⟨rfl,ok.1⟩⟩
    unfold HasType checkedValue
    simp [er,ensure,Value.loc?,Value.matchesType]
    rfl
  next ne =>
    obtain ⟨_,test,h'⟩ := bind_ok h
    cases h'
    refine ⟨?_,.inl rfl⟩
    unfold HasType checkedValue
    rw [ite_eq_right ne]
    exact h

/-- A parameter that is neither erased nor void receives its argument. -/
theorem checked_same {v w : Value a} {t : ImpureType}
    (kept : (t == .erased || t == .void) = false)
    (h : checkedValue v t = .ok w) : w = v := by
  unfold checkedValue at h
  rw [ite_eq_right (by simp [kept])] at h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h; rfl

inductive Canons : List (Value a) → List (Value a) → Prop where
  | nil : Canons [] []
  | cons {v w vs ws} : Canon v w → Canons vs ws → Canons (v :: vs) (w :: ws)

/-- A successful binding passes canonical values of the declared types and
starts the callee in their environment. They hold the same references as
the actual arguments. -/
theorem bindParams_bound {env out : Env a} {ps : Array Param} {vs : Array (Value a)}
    (ok : bindParams env ps vs = .ok out) :
    ∃ ws, Inputs ps.toList ws ∧ Canons vs.toList ws ∧
      out = (pairs ps.toList ws).reverse ++ env := by
  by_cases size : ps.size = vs.size
  · rw [bind_eq _ size] at ok
    have len : ps.toList.length = vs.toList.length := by simpa using size
    clear size
    generalize ps.toList = xs at *
    generalize vs.toList = ys at *
    induction xs generalizing env ys with
    | nil =>
      cases ys with
      | nil => cases ok; exact ⟨[],.nil,.nil,rfl⟩
      | cons => simp at len
    | cons p ps ih =>
      cases ys with
      | nil => simp at len
      | cons v vs =>
        simp only [bindList, Bind.bind, Except.bind] at ok
        cases ty : ImpureType.ofExpr? p.type with
        | none => simp [ty, need] at ok
        | some t =>
          simp only [ty, need] at ok
          cases ck : checkedValue v t with
          | error => simp [ck] at ok
          | ok w =>
            simp only [ck] at ok
            obtain ⟨ws,ins,can,eq⟩ := ih vs ok (by simpa using len)
            obtain ⟨val,c⟩ := checked_canon ck
            exact ⟨w :: ws,.cons ty val ins,.cons c can,by simp [eq,pairs]⟩
  · simp [bindParams,ensure,size,Bind.bind,Except.bind] at ok

/-- The values `vs` bind to the parameters, which receive `ws`. As `Inputs`,
where a parameter receives its argument itself. -/
inductive Binds : List Param → List (Value a) → List (Value a) → Prop where
  | nil : Binds [] [] []
  | cons {p : Param} {v w t ps vs ws : _} : ImpureType.ofExpr? p.type = some t →
      checkedValue v t = .ok w → Binds ps vs ws → Binds (p :: ps) (v :: vs) (w :: ws)

theorem Binds.length {ws : List (Value a)} (ok : Binds ps vs ws) : ps.length = vs.length := by
  induction ok <;> simp_all

theorem Binds.bindAt (scope : Env a) {ps : Array Param} {vs : Array (Value a)}
    {ws : List (Value a)} (ok : Binds ps.toList vs.toList ws) :
    bindParams scope ps vs = .ok ((pairs ps.toList ws).reverse ++ scope) := by
  rw [bind_eq _ (by simpa using ok.length)]
  suffices ∀ env, bindList env ps.toList vs.toList =
      .ok ((pairs ps.toList ws).reverse ++ env) by exact this scope
  generalize ps.toList = ps' at *
  generalize vs.toList = vs' at *
  induction ok with
  | nil => intro; rfl
  | cons ty val _ ih =>
    intro env
    simp [bindList,ty,need,val,Bind.bind,Except.bind,ih,pairs]

/-- The received values have the declared types, and hold the references of
the arguments. -/
theorem Binds.canonical {ws : List (Value a)} (ok : Binds ps vs ws) : Inputs ps ws ∧ Canons vs ws := by
  induction ok with
  | nil => exact ⟨.nil,.nil⟩
  | cons ty val _ ih =>
    obtain ⟨good,same⟩ := checked_canon val
    exact ⟨.cons ty good ih.1,.cons same ih.2⟩

/-- Without erased parameters a binding passes the arguments themselves. -/
theorem bindParams_inputs {env out : Env a} {ps : Array Param} {vs : Array (Value a)}
    (kept : ∀ p ∈ ps.toList, ∀ t, ImpureType.ofExpr? p.type = some t →
      (t == .erased || t == .void) = false)
    (ok : bindParams env ps vs = .ok out) : Inputs ps.toList vs.toList := by
  by_cases size : ps.size = vs.size
  · rw [bind_eq _ size] at ok
    have len : ps.toList.length = vs.toList.length := by simpa using size
    clear size
    generalize ps.toList = xs at *
    generalize vs.toList = ys at *
    induction xs generalizing env ys with
    | nil =>
      cases ys with
      | nil => exact .nil
      | cons => simp at len
    | cons p ps ih =>
      cases ys with
      | nil => simp at len
      | cons v vs =>
        simp only [bindList, Bind.bind, Except.bind] at ok
        cases ty : ImpureType.ofExpr? p.type with
        | none => simp [ty, need] at ok
        | some t =>
          simp only [ty, need] at ok
          cases ck : checkedValue v t with
          | error => simp [ck] at ok
          | ok w =>
            simp only [ck] at ok
            have same := checked_same (kept p (by simp) t ty) ck
            subst same
            exact .cons ty ck (ih (fun q mem => kept q (by simp [mem])) vs ok (by simpa using len))
  · simp [bindParams,ensure,size,Bind.bind,Except.bind] at ok

scoped instance : LawfulBEq FVarId where
  rfl := by intro x; cases x with | mk n => exact (show (n == n) = true by simp)
  eq_of_beq := by
    rintro ⟨n⟩ ⟨j⟩ eq
    change (n == j) = true at eq; simp [beq_iff_eq.mp eq]

private theorem lookup_pair {x : FVarId} {env : Env a}
    (unique : (env.map Prod.fst).Nodup) (mem : (x,v) ∈ env) : env.lookup x = some v := by
  induction env with
  | nil => contradiction
  | cons b env ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with eq | mem
    · subst b; simp [List.lookup]
    · have ne : x ≠ b.1 := by
        intro e; exact unique.1 (List.mem_map.mpr ⟨_,mem,e⟩)
      simp only [List.lookup,beq_eq_false_iff_ne.mpr ne,ih unique.2 mem]

private theorem Inputs.keys (ok : Inputs ps vs) :
    (pairs ps vs).map Prod.fst = ps.map (·.fvarId) := by
  induction ok <;> simp_all [pairs,Function.comp_def]

private theorem Inputs.map (ok : Inputs ps vs) (env : Env a)
    (look : ∀ x v, (x,v) ∈ pairs ps vs → env.lookup x = some v) :
    (ps.mapM fun p => need (env.lookup p.fvarId)) = .ok vs := by
  induction ok with
  | nil => rfl
  | @cons p v t ps vs _ _ _ ih =>
    have eq : pairs (p :: ps) (v :: vs) = (p.fvarId,v) :: pairs ps vs := rfl
    rw [eq] at look
    rw [List.mapM_cons,look _ _ List.mem_cons_self,ih (fun x w mem => look x w (List.mem_cons_of_mem _ mem))]
    rfl

theorem Inputs.dispatch {ps : Array Param} {vs : Array (Value a)}
    (ok : Inputs ps.toList vs.toList) (unique : (ps.toList.map (·.fvarId)).Nodup) :
    (ps.mapM fun p => need ((pairs ps.toList vs.toList).reverse.lookup p.fvarId)) = .ok vs := by
  have look (x v) (mem : (x,v) ∈ pairs ps.toList vs.toList) :
      (pairs ps.toList vs.toList).reverse.lookup x = some v :=
    lookup_pair (by simpa [ok.keys] using
      (List.reverse_perm (l := ps.toList.map (·.fvarId))).nodup_iff.mpr unique)
      (List.mem_reverse.mpr mem)
  rw [Array.mapM_eq_mapM_toList,ok.map _ look]
  change Except.ok vs.toList.toArray = _
  rw [Array.toArray_toList]

theorem HasType.matches (ok : HasType v t) : v.matchesType t := by
  unfold HasType checkedValue at ok
  split at ok
  next cond =>
    obtain ⟨_,_,eq⟩ := bind_ok ok
    cases eq
    cases t <;> first | rfl | contradiction
  next =>
    obtain ⟨_,test,_⟩ := bind_ok ok
    exact ensure_ok test

theorem HasType.widen (ok : HasType v t) (fits : u = t ∨ u = .tobject ∧ t.isObjectField) :
    HasType v u := by
  rcases fits with rfl | ⟨rfl,ref⟩
  · exact ok
  have h := ok.matches
  cases t <;> cases v with
  | object o => cases o <;> first | rfl | contradiction
  | scalar | erased => first | rfl | contradiction

theorem HasType.noLoc (ok : HasType v t) (small : Check.mayHeap t = false) :
    v.loc? = none := by
  have h := ok.matches
  cases v with
  | object o => cases o <;> cases t <;> first | rfl | contradiction
  | _ => rfl

/-- The type of an object word whose representation is known. -/
def narrowType (t : ImpureType) (ref : Bool) : ImpureType :=
  if Check.mayHeap t then (if ref then .object else .tagged) else t

/-- A value with a constructor tag has the type of its representation. An
erased value has no tag. -/
theorem HasType.narrow {h : Heap a} {n : Nat} {ref : Bool} (ok : HasType v t)
    (tag : discriminator h v = .ok n) (rep : v.loc?.isSome = ref) :
    HasType v (narrowType t ref) := by
  unfold narrowType
  split
  next =>
    subst rep
    have typed := ok.matches
    cases v with
    | erased => contradiction
    | scalar => cases t <;> contradiction
    | object o => cases o <;> rfl
  next => exact ok

private theorem bindList_fields {env out : Env a}
    (ok : bindList env ps vs = .ok out) (len : ps.length = vs.length)
    (abi : ∀ p ∈ ps, (ImpureType.ofExpr? p.type).any (·.isObjectField)) :
    ∀ x ∈ vs, x.matchesType .tobject := by
  induction ps generalizing env vs with
  | nil => cases vs <;> simp_all
  | cons p ps ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      rw [bindList] at ok
      obtain ⟨t,ty,rest⟩ := bind_ok ok
      obtain ⟨w,ck,rest⟩ := bind_ok rest
      have ref := abi p List.mem_cons_self
      rw [need_ok ty] at ref
      change t.isObjectField at ref
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · unfold checkedValue at ck
        split at ck
        · obtain ⟨_,test,_⟩ := bind_ok ck
          exact (Bool.and_eq_true_iff.mp (ensure_ok test)).2
        · obtain ⟨_,test,_⟩ := bind_ok ck
          have h := ensure_ok test
          cases t <;> cases x with
          | object o => cases o <;> rfl
          | scalar | erased => first | rfl | contradiction
      · exact ih rest (Nat.succ.inj len) (fun p h => abi p (List.mem_cons_of_mem _ h)) x mem

/-- A successful boxed prefix binding certifies the original captured
values, before an erased parameter can replace one in the environment. -/
theorem boxed_prefix_fields {d : Decl} {n : Nat} {fixed : Array (Value a)} {env : Env a}
    (abi : boxedABI d = true)
    (run : bindParams [] (d.params.extract 0 n) fixed = .ok env) :
    (d.params.extract 0 n).size = fixed.size ∧
      ∀ x ∈ fixed, x.matchesType .tobject = true := by
  have len : (d.params.extract 0 n).size = fixed.size := by
    unfold bindParams at run
    obtain ⟨_,test,_⟩ := bind_ok run
    exact beq_iff_eq.mp (ensure_ok test)
  rw [bind_eq _ len] at run
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp abi).1).2
  refine ⟨len, ?_⟩
  intro x mem
  apply bindList_fields run (by simpa using len) _ x (by simpa using mem)
  intro p mem
  refine (Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp all p ?_)).2
  simp at mem
  simpa using List.mem_of_mem_take mem

theorem referenceFields {rt : Runtime a} {r : Roots} {slots : OpenSlots} (ok : Ownership m rt r slots) :
    ReferenceFields rt.heap := by
  intro i c cell live
  have wf := (ok.coherent i c cell live).1
  cases obj : c.object <;> rw [obj] at wf <;> simp only [ObjectWF] at wf <;>
    simp only [HeapObject.fields]
  case ctor => simpa using wf.2.2.2.2
  case array => simpa using wf
  case closure f n fixed =>
    obtain ⟨d,_,abi,_,_,_,env,run⟩ := wf
    simpa using (boxed_prefix_fields abi run).2
  all_goals simp
end Fir.LeanIR.Spec.RC

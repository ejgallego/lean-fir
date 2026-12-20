import Fir.LeanIR.Interpreter

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private def foldBind (init : Env) (ps : List (LCNF.Param .impure))
    (vs : List Value) : Env :=
  (ps.zip vs).foldl (fun env pair => bind env pair.fst.fvarId pair.snd) init

private theorem lookup_foldBind_of_not_mem
    (init : Env) (ps : List (LCNF.Param .impure)) (vs : List Value)
    (f : FVarId) (hnot : f ∉ ps.map (·.fvarId)) :
    lookup (foldBind init ps vs) f = lookup init f := by
  induction ps generalizing init vs with
  | nil =>
      simp [foldBind]
  | cons p ps ih =>
      cases vs with
      | nil =>
          simp [foldBind]
      | cons v vs =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          have hstep : foldBind init (p :: ps) (v :: vs) =
              foldBind (bind init p.fvarId v) ps vs := rfl
          rw [hstep, ih (bind init p.fvarId v) vs hnot.2]
          have hne : p.fvarId.name ≠ f.name :=
            fun eq => hnot.1 (congrArg FVarId.mk eq.symm)
          simp [Fir.LeanIR.Impure.bind, lookup, hne]

private theorem lookup_foldBind_getElem
    (init : Env) (ps : List (LCNF.Param .impure)) (vs : List Value)
    (hlen : ps.length = vs.length)
    (hnodup : (ps.map (·.fvarId)).Nodup)
    (i : Nat) (hi : i < ps.length) :
    lookup (foldBind init ps vs) ps[i].fvarId = some (vs[i]'(hlen ▸ hi)) := by
  induction ps generalizing init vs i with
  | nil =>
      cases hi
  | cons p ps ih =>
      cases vs with
      | nil =>
          simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.map_cons, List.nodup_cons] at hnodup
          have hstep : foldBind init (p :: ps) (v :: vs) =
              foldBind (bind init p.fvarId v) ps vs := rfl
          rw [hstep]
          cases i with
          | zero =>
              simp only [List.getElem_cons_zero]
              rw [lookup_foldBind_of_not_mem (bind init p.fvarId v) ps vs
                p.fvarId hnodup.1]
              exact lookup_bind_self init p.fvarId v
          | succ j =>
              exact ih (bind init p.fvarId v) vs hlen hnodup.2 j
                (Nat.lt_of_succ_lt_succ hi)

/-- Successful parameter binding fixes the argument array's length to the
declaration's parameter arity. -/
theorem bindParams_size_eq
    {params : Array (LCNF.Param .impure)} {args : Array Value} {env : Env}
    (hbind : bindParams params args = .ok env) :
    args.size = params.size := by
  unfold bindParams at hbind
  split at hbind
  · rename_i h
    exact (beq_iff_eq.mp h).symm
  · cases hbind

/-- Names determine free variables. A single proof of parameter-name
uniqueness therefore suffices to read the environment by position. -/
theorem distinct_parameter_ids {params : Array (LCNF.Param .impure)}
    (names : (params.toList.map (·.fvarId.name)).Nodup) :
    (params.map (·.fvarId)).toList.Nodup := by
  rw [Array.toList_map, List.Nodup, List.pairwise_map]
  rw [List.Nodup, List.pairwise_map] at names
  exact names.imp fun h eq => h (congrArg FVarId.name eq)

/-- Arity is the only condition on the source parameter binding step. -/
theorem bindParams_iff_size {params : Array (LCNF.Param .impure)} {args : Array Value} :
    (∃ env, bindParams params args = .ok env) ↔ args.size = params.size := by
  exact ⟨fun ⟨_, bound⟩ => bindParams_size_eq bound, fun size => by simp [bindParams, size]⟩

/-- Exact positional argument readback for `bindParams` when the parameter
binders have distinct `FVarId`s. -/
theorem lookup_bindParams_getElem
    {params : Array (LCNF.Param .impure)} {args : Array Value} {env : Env}
    (hnodup : (params.map (·.fvarId)).toList.Nodup)
    (hbind : bindParams params args = .ok env)
    (i : Nat) (hi : i < params.size) :
    lookup env params[i].fvarId =
      some (args[i]'((bindParams_size_eq hbind).symm ▸ hi)) := by
  have hsize : params.size = args.size := (bindParams_size_eq hbind).symm
  have henv : env = foldBind [] params.toList args.toList := by
    unfold bindParams at hbind
    have hbeq : (params.size == args.size) = true := beq_iff_eq.mpr hsize
    rw [ite_eq_left hbeq] at hbind
    exact (Except.ok.inj hbind).symm
  have hlen : params.toList.length = args.toList.length := by
    simp only [Array.length_toList]
    exact hsize
  have hnodup' : (params.toList.map (·.fvarId)).Nodup := by
    rw [← Array.toList_map]
    exact hnodup
  have hres := lookup_foldBind_getElem [] params.toList args.toList hlen hnodup'
    i (by simp only [Array.length_toList]; exact hi)
  exact (congrArg (fun e => lookup e params[i].fvarId) henv).trans hres

/-- Under distinct parameter `FVarId`s, `bindParams` is injective on argument
arrays (in fact determined up to lookup-equivalence of the resulting
environment). -/
theorem bindParams_args_injective
    {params : Array (LCNF.Param .impure)} {args₁ args₂ : Array Value}
    {env : Env}
    (hnodup : (params.map (·.fvarId)).toList.Nodup)
    (hbind₁ : bindParams params args₁ = .ok env)
    (hbind₂ : bindParams params args₂ = .ok env) :
    args₁ = args₂ := by
  have hs₁ : args₁.size = params.size := bindParams_size_eq hbind₁
  have hs₂ : args₂.size = params.size := bindParams_size_eq hbind₂
  apply Array.ext (hs₁.trans hs₂.symm)
  intro i h₁ _
  have hp : i < params.size := hs₁ ▸ h₁
  have hl₁ := lookup_bindParams_getElem hnodup hbind₁ i hp
  have hl₂ := lookup_bindParams_getElem hnodup hbind₂ i hp
  exact Option.some.inj (hl₁.symm.trans hl₂)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Adding one binding extends the domain by its name. -/
theorem lookup_bind_iff (env : Env) (id : FVarId) (v : Value) (x : FVarId) :
    (∃ w, lookup (bind env id v) x = some w) ↔ id.name = x.name ∨ ∃ w, lookup env x = some w := by
  by_cases same : id.name = x.name <;> simp [Fir.LeanIR.Impure.bind, lookup, same]

private theorem lookup_fold_iff (row : List (LCNF.Param .impure × Value)) (env : Env) (x : FVarId) :
    (∃ w, lookup (row.foldl (fun acc p => bind acc p.1.fvarId p.2) env) x = some w) ↔
      (∃ p ∈ row.map Prod.fst, p.fvarId.name = x.name) ∨ ∃ w, lookup env x = some w := by
  induction row generalizing env with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, lookup_bind_iff, List.map_cons]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    rw [or_assoc, or_left_comm]

/-- Binding the whole row gives exactly the domain of its parameter
names. Duplicate parameters can change a value but not this domain. -/
theorem lookup_bindParams_iff
    {params : Array (LCNF.Param .impure)} {actuals : Array Value}
    {env : Env} {x : FVarId} (bound : bindParams params actuals = .ok env) :
    (∃ v, lookup env x = some v) ↔ ∃ p ∈ params.toList, p.fvarId.name = x.name := by
  have size := (NamedEntry.bindParams_size_eq bound).symm
  simp [bindParams, size] at bound
  subst env
  rw [lookup_fold_iff, List.map_fst_zip (by simp [size])]
  simp [lookup]

/-- A successful binding of distinct parameters fixes both the name and the
value at the same index. This applies to any argument row, including a
capture prefix followed by the arguments supplied at a call. -/
theorem lookup_bindParams_value_iff
    {params : Array (LCNF.Param .impure)} {args : Array Value} {env : Env}
    {id : FVarId} {value : Value}
    (distinct : (params.map (·.fvarId)).toList.Nodup)
    (bound : bindParams params args = .ok env) :
    lookup env id = some value ↔
      ∃ (i : Nat) (p : LCNF.Param .impure),
        params[i]? = some p ∧ p.fvarId = id ∧ args[i]? = some value := by
  constructor
  · intro hit
    obtain ⟨p, mem, same⟩ := (lookup_bindParams_iff bound).mp ⟨value, hit⟩
    have eq : p.fvarId = id := congrArg FVarId.mk same
    subst id
    obtain ⟨i, hp⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at hp
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hp
    rw [NamedEntry.lookup_bindParams_getElem distinct bound i hi] at hit
    have hj : i < args.size := by rwa [NamedEntry.bindParams_size_eq bound]
    exact ⟨i, _, Array.getElem?_eq_getElem hi, rfl, (Array.getElem?_eq_getElem hj).trans hit⟩
  · rintro ⟨i, p, hp, rfl, ha⟩
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hp
    obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp ha
    exact NamedEntry.lookup_bindParams_getElem distinct bound i hi

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

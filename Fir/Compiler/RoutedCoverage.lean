module

public import Fir.Compiler.GeneralCoverage
public import Fir.Wasm.Emit.CachedExport
public import Std.Data.HashSet.Lemmas
public import Std.Data.HashMap.Lemmas
import Fir.LeanIR.CoreBodies
import all Fir.Wasm.Validate
import all Fir.Wasm.Lower
import all Fir.Wasm.Emit.CachedExport

/-!
# Export-routing lowering and symbolic validation coverage (`Fir.Compiler.RoutedCoverage`)

This module advances Stage 2 of `Covers` in `Fir.Compiler.Contract` by proving
that `Fir.Wasm.Emit.CachedExport.route`:

1. **Preserves symbolic module validation unconditionally** (`validateModule_of_route`):
   for *any* validated symbolic Wasm module `m` (`Fir.Wasm.validateModule m = .ok ()`)
   and *any* requested export list `entries : Array Name`, if
   `CachedExport.route m entries = .ok routed`, then
   `Fir.Wasm.validateModule routed = .ok ()`.
2. **Succeeds on every lowered, tail-call-eliminated module**
   (`route_ok_of_lowerWithTailCalls`): every cached initializer in a lowered
   `WasmSupported`, `NamesUnique` program has a singleton result and a
   matching `.cacheSet` runtime operation emitted into `runtimeOperations`, so
   `CachedExport.route lowered entries` always succeeds unconditionally
   (`CachedExport.freshEvaluator` avoids all name collisions).
3. **Closes the `Fir/` half of `Covers`** (`routed_ok_of_accepted`,
   `routed_entry_export_ready_of_accepted`): unconditionally from
   `Accepted m entry` and `SupportedEntries m.program entries`, we obtain
   `raw`, `lowered`, and `routed` with `validateModule = .ok ()` at every
   stage, and every `e ∈ entries` appears in `routed.exports` and resolves to a
   defined function in `routed.functions` with its original lowered signature.
-/

@[expose] public section

namespace Fir.Compiler.RoutedCoverage

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.Coverage
  Fir.Compiler.GeneralCoverage Fir.Wasm Fir.Wasm.Emit.CachedExport

/-! ## Section 1: Mirror definitions (`rfl`-equal to private internals) and structural helpers -/

local instance : LawfulBEq FVarId :=
  Fir.LeanIR.CoreBodies.fvarId_lawfulBEq

private def freshEvaluatorSpec (module : Fir.Wasm.Module) (name : Name) : Name :=
  let stem := evaluateName name
  let used := module.functions.map (·.name) ++ module.imports.filterMap (·.declaration?)
  if !used.contains stem then stem
  else
    let next := used.foldl (init := 0) fun n candidate =>
      match candidate with
      | .num parent i => if parent == stem then max n (i + 1) else n
      | _ => n
    .num stem next

private def evalSuffixStep (stem : Name) (n : Nat) (candidate : Name) : Nat :=
  match candidate with
  | .num parent i => if parent == stem then max n (i + 1) else n
  | _ => n

private theorem evalSuffix_bound (used : Array Name) (stem : Name) (i : Nat)
    (hMem : Name.num stem i ∈ used) :
    i + 1 ≤ used.foldl (init := 0) (evalSuffixStep stem) := by
  have hList : Name.num stem i ∈ used.toList := Array.mem_toList_iff.mpr hMem
  obtain ⟨l, r, hEq⟩ := List.mem_iff_append.mp hList
  rw [← Array.foldl_toList, hEq, List.foldl_append, List.foldl_cons]
  have hHit : i + 1 ≤ evalSuffixStep stem (l.foldl (evalSuffixStep stem) 0) (.num stem i) := by
    simpa [evalSuffixStep] using Nat.le_max_right (l.foldl (evalSuffixStep stem) 0) (i + 1)
  have hMono : ∀ (xs : List Name) (start : Nat),
      start ≤ xs.foldl (evalSuffixStep stem) start := by
    intro xs
    induction xs with
    | nil => intro start; exact Nat.le_refl _
    | cons c cs ih =>
        intro start
        simp only [List.foldl_cons]
        exact Nat.le_trans (by
          cases c with
          | anonymous => exact Nat.le_refl _
          | str _ _ => exact Nat.le_refl _
          | num p j =>
              cases h : p == stem <;> simp [evalSuffixStep, h] <;> omega) (ih _)
  exact Nat.le_trans hHit (hMono r _)

private theorem freshEvaluatorSpec_not_used (module : Fir.Wasm.Module) (name : Name) :
    freshEvaluatorSpec module name ∉
      (module.functions.map (·.name) ++ module.imports.filterMap (·.declaration?)) := by
  let stem := evaluateName name
  let used := module.functions.map (·.name) ++ module.imports.filterMap (·.declaration?)
  change (if !used.contains stem then stem
    else .num stem (used.foldl (init := 0) (evalSuffixStep stem))) ∉ used
  cases hC : used.contains stem with
  | false =>
      simp only [Bool.not_false, ↓reduceIte]
      intro hMem
      have hT := Array.contains_eq_true_of_mem hMem
      rw [hC] at hT; cases hT
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      intro hMem
      exact Nat.not_succ_le_self _ (evalSuffix_bound used stem _ hMem)

private def singletonResultSpec (results : Array AbiKind) : Option AbiKind :=
  match results.toList with
  | [kind] => some kind
  | _ => none

private def routeOneSpec (module : Fir.Wasm.Module) (name : Name) :
    Except String Fir.Wasm.Module := do
  let some slot := module.initializers.findIdx? (· == name) | return module
  let some index := module.functions.findIdx? (·.name == name) | return module
  let function := module.functions[index]!
  let some kind := singletonResultSpec function.results
    | throw s!"cached constant {name} does not have one result"
  unless module.runtimeOperations.contains (.cacheSet name kind) do
    throw s!"cached constant {name} has no cache operation"
  if let _ :: .ifElse [] (.call (.declaration target) :: _) :: _ := function.body then
    if function.body == loadBody name slot kind target then return module
  let evaluator := freshEvaluatorSpec module name
  let load := { function with locals := #[], body := loadBody name slot kind evaluator }
  return { module with
    functions := (module.functions.set! index load).push
      { function with name := evaluator } }

private def routeSpec (module : Fir.Wasm.Module) (exports : Array Name) :
    Except String Fir.Wasm.Module :=
  exports.foldlM routeOneSpec module

private theorem route_eq_spec (module : Fir.Wasm.Module) (exports : Array Name) :
    Fir.Wasm.Emit.CachedExport.route module exports = routeSpec module exports := rfl

private theorem routeOneSpec_cases
    {m out : Fir.Wasm.Module} {name : Name}
    (hStep : routeOneSpec m name = .ok out) :
    out = m ∨
      ∃ (slot index : Nat) (hSlot : slot < m.initializers.size) (hIdx : index < m.functions.size)
        (kind : AbiKind),
        m.initializers[slot]'hSlot = name ∧
        (m.functions[index]'hIdx).name = name ∧
        (m.functions[index]'hIdx).results = #[kind] ∧
        RuntimeOp.cacheSet name kind ∈ m.runtimeOperations ∧
        let fn := m.functions[index]'hIdx
        let evaluator := freshEvaluatorSpec m name
        let load : Fir.Wasm.Function :=
          { fn with locals := #[], body := loadBody name slot kind evaluator }
        let eval : Fir.Wasm.Function := { fn with name := evaluator }
        out = { m with functions := (m.functions.setIfInBounds index load).push eval } := by
  unfold routeOneSpec at hStep
  cases hS : m.initializers.findIdx? (· == name) with
  | none =>
      simp only [hS, pure, Except.pure, Except.ok.injEq] at hStep
      exact Or.inl hStep.symm
  | some slot =>
      simp only [hS] at hStep
      cases hF : m.functions.findIdx? (·.name == name) with
      | none =>
          simp only [hF, pure, Except.pure, Except.ok.injEq] at hStep
          exact Or.inl hStep.symm
      | some index =>
          obtain ⟨hSlot, hSName, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hS
          obtain ⟨hIdx, hFName, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hF
          have hBang : m.functions[index]! = m.functions[index]'hIdx := by
            have h1 := Array.getElem?_eq_some_getElem! m.functions index hIdx
            have h2 := Array.getElem?_eq_some_getElem m.functions index hIdx
            exact Option.some.inj (h1.symm.trans h2)
          simp only [hF, hBang] at hStep
          cases hRes : singletonResultSpec (m.functions[index]'hIdx).results with
          | none =>
              simp [hRes, throw, throwThe, MonadExceptOf.throw] at hStep
          | some kind =>
              have hResEq : (m.functions[index]'hIdx).results = #[kind] := by
                unfold singletonResultSpec at hRes
                cases hL : (m.functions[index]'hIdx).results with
                | mk xs =>
                    cases xs with
                    | nil => simp [hL] at hRes
                    | cons a as =>
                        cases as with
                        | nil =>
                            simp only [hL, Option.some.injEq] at hRes
                            subst hRes; rfl
                        | cons _ _ => simp [hL] at hRes
              simp only [hRes] at hStep
              cases hOp : m.runtimeOperations.contains (.cacheSet name kind) with
              | false =>
                  have hNot : RuntimeOp.cacheSet name kind ∉ m.runtimeOperations := fun hm => by
                    have hT := Array.contains_eq_true_of_mem hm
                    rw [hOp] at hT; cases hT
                  simp [hNot, Bind.bind, Except.bind, throw, throwThe,
                    MonadExceptOf.throw] at hStep
              | true =>
                  have hOpMem : RuntimeOp.cacheSet name kind ∈ m.runtimeOperations :=
                    Array.mem_of_contains_eq_true hOp
                  simp only [hOp, ↓reduceIte, pure, Except.pure] at hStep
                  split at hStep
                  · split at hStep
                    · cases hStep; exact Or.inl rfl
                    · cases hStep
                      exact Or.inr ⟨slot, index, hSlot, hIdx, kind,
                        beq_iff_eq.mp hSName, beq_iff_eq.mp hFName, hResEq, hOpMem, rfl⟩
                  · cases hStep
                    exact Or.inr ⟨slot, index, hSlot, hIdx, kind,
                      beq_iff_eq.mp hSName, beq_iff_eq.mp hFName, hResEq, hOpMem, rfl⟩

/-! ### Mirrors of `Validate.lean` internals (`firstDuplicateIndexed?`, `validateModuleShape`) -/

private def dupStep' [BEq α] [Hashable α]
    (state : Std.HashSet α × Std.HashSet α) (value : α) :
    Std.HashSet α × Std.HashSet α :=
  if state.1.contains value then
    (state.1, state.2.insert value)
  else
    (state.1.insert value, state.2)

private theorem dupStep'_true [BEq α] [Hashable α]
    (s d : Std.HashSet α) (x : α) (h : s.contains x = true) :
    dupStep' (s, d) x = (s, d.insert x) := by
  unfold dupStep'; simp [h]

private theorem dupStep'_false [BEq α] [Hashable α]
    (s d : Std.HashSet α) (x : α) (h : s.contains x = false) :
    dupStep' (s, d) x = (s.insert x, d) := by
  unfold dupStep'; rw [ite_eq_right_iff]; intro ht; rw [h] at ht; cases ht

private def firstDup' [BEq α] [Hashable α] (values : Array α) : Option α := Id.run do
  let mut seen := Std.HashSet.emptyWithCapacity values.size
  let mut duplicates := Std.HashSet.emptyWithCapacity values.size
  for value in values do
    if seen.contains value then duplicates := duplicates.insert value
    else seen := seen.insert value
  for value in values do
    if duplicates.contains value then return some value
  return none

private def hashSetOfArray' [BEq α] [Hashable α] (values : Array α) : Std.HashSet α :=
  values.foldl
    (init := Std.HashSet.emptyWithCapacity values.size) fun seen value =>
      seen.insert value

private theorem hashSetOfArray'_contains_iff [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (xs : Array α) (x : α) :
    (hashSetOfArray' xs).contains x = true ↔ x ∈ xs := by
  have go : ∀ (ys : List α) (s : Std.HashSet α),
      (ys.foldl (fun acc v => acc.insert v) s).contains x = true ↔
        s.contains x = true ∨ x ∈ ys := by
    intro ys
    induction ys with
    | nil => intro s; simp
    | cons y ys ih =>
        intro s
        simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true,
          beq_iff_eq, List.mem_cons]
        exact ⟨fun h => by rcases h with (rfl | h) | h; exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h),
               fun h => by rcases h with h | rfl | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr h⟩
  unfold hashSetOfArray'
  rw [← Array.foldl_toList, go]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, false_or,
    Array.mem_toList_iff]

private theorem firstDup'_scan [BEq α] [Hashable α] (values : Array α) :
    firstDup' values =
      let init :=
        (Std.HashSet.emptyWithCapacity values.size, Std.HashSet.emptyWithCapacity values.size)
      let dups := (values.foldl dupStep' init).2
      values.find? dups.contains := by
  have hBody (v : α) (s : Std.HashSet α × Std.HashSet α) :
      (if v ∈ s.1 then pure (ForInStep.yield (s.1, s.2.insert v))
        else pure (ForInStep.yield (s.1.insert v, s.2)) : Id _) =
        pure (ForInStep.yield (dupStep' s v)) := by
    by_cases h : v ∈ s.1 <;> simp [h, dupStep']
  have hScan : ∀ (xs : List α) (dups : Std.HashSet α),
      (forIn xs (none, ()) (fun value _ =>
        if value ∈ dups then pure (.done (some (some value), ()))
        else pure (.yield (none, ())) : α → _ → Id _)).run.fst =
        (xs.find? dups.contains).map some := by
    intro xs dups
    induction xs with
    | nil => rfl
    | cons v vs ih =>
        by_cases has : v ∈ dups <;> simp [List.forIn_cons, has, ih]
  simp [firstDup', hBody]
  rw [← Array.forIn_toList, hScan, Array.find?_toList]
  generalize Array.find? _ values = found
  cases found <;> rfl

private theorem firstDup'_none_iff_nodup [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (values : Array α) :
    firstDup' values = none ↔ values.toList.Nodup := by
  have hPres : ∀ (xs : List α) (s d : Std.HashSet α) (q : α),
      d.contains q = true → (xs.foldl dupStep' (s, d)).2.contains q = true := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h; exact h
    | cons x xs ih =>
        intro s d q hq
        rw [List.foldl_cons]
        cases hc : s.contains x with
        | true =>
            rw [dupStep'_true s d x hc]
            exact ih s (d.insert x) q (by simp [Std.HashSet.contains_insert, hq])
        | false =>
            rw [dupStep'_false s d x hc]
            exact ih (s.insert x) d q hq
  have hSeenMem : ∀ (xs : List α) (s d : Std.HashSet α) (q : α),
      q ∈ xs → s.contains q = true → (xs.foldl dupStep' (s, d)).2.contains q = true := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h; cases h
    | cons x xs ih =>
        intro s d q hq hs
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [dupStep'_true s d q hs]
          exact hPres xs s (d.insert q) q (by simp [Std.HashSet.contains_insert])
        · cases hc : s.contains x with
          | true =>
              rw [dupStep'_true s d x hc]
              exact ih s (d.insert x) q hq hs
          | false =>
              rw [dupStep'_false s d x hc]
              exact ih (s.insert x) d q hq (by simp [Std.HashSet.contains_insert, hs])
  have hNotNodup : ∀ (xs : List α) (s d : Std.HashSet α),
      ¬ xs.Nodup → ∃ q ∈ xs, (xs.foldl dupStep' (s, d)).2.contains q = true := by
    intro xs
    induction xs with
    | nil => intro _ _ h; exact False.elim (h List.nodup_nil)
    | cons x xs ih =>
        intro s d hN
        cases hx : s.contains x with
        | true => exact ⟨x, List.mem_cons_self, hSeenMem (x :: xs) s d x List.mem_cons_self hx⟩
        | false =>
          by_cases hxs : xs.Nodup
          · have hMem : x ∈ xs := Classical.byContradiction fun hNot =>
              hN (List.nodup_cons.mpr ⟨hNot, hxs⟩)
            refine ⟨x, List.mem_cons_of_mem _ hMem, ?_⟩
            rw [List.foldl_cons, dupStep'_false s d x hx]
            exact hSeenMem xs (s.insert x) d x hMem (by simp [Std.HashSet.contains_insert])
          · obtain ⟨q, hq, hD⟩ := ih (dupStep' (s, d) x).1 (dupStep' (s, d) x).2 hxs
            exact ⟨q, List.mem_cons_of_mem _ hq, by simpa [List.foldl_cons] using hD⟩
  have hAbsent : ∀ (xs : List α) (s d : Std.HashSet α),
      xs.Nodup → (∀ v ∈ xs, s.contains v = false) → (∀ v, d.contains v = false) →
      ∀ q, (xs.foldl dupStep' (s, d)).2.contains q = false := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hd q; exact hd q
    | cons x xs ih =>
        intro s d hN hs hd q
        obtain ⟨hxNot, hxsN⟩ := List.nodup_cons.mp hN
        have hxF := hs x List.mem_cons_self
        simp only [List.foldl_cons, dupStep', hxF, Bool.false_eq_true, ↓reduceIte]
        apply ih _ _ hxsN _ hd q
        intro v hv
        have hNe : x ≠ v := fun h => hxNot (h ▸ hv)
        simp [Std.HashSet.contains_insert, hNe, hs v (List.mem_cons_of_mem _ hv)]
  rw [firstDup'_scan]
  dsimp only
  rw [← Array.foldl_toList, Array.find?_eq_none]
  constructor
  · intro hNone
    exact Classical.byContradiction fun hNot => by
      obtain ⟨q, hq, hD⟩ := hNotNodup values.toList _ _ hNot
      have hF := hNone q (Array.mem_toList_iff.mp hq)
      rw [hD] at hF; exact hF rfl
  · intro hNodup q _
    have hF := hAbsent values.toList
      (Std.HashSet.emptyWithCapacity values.size)
      (Std.HashSet.emptyWithCapacity values.size) hNodup
      (fun v _ => Std.HashSet.contains_emptyWithCapacity)
      (fun v => Std.HashSet.contains_emptyWithCapacity) q
    rw [hF]
    decide

private def validateModuleInitAndGlobals (index : CheckIndex) (module : Fir.Wasm.Module) :
    Except SymbolicError Unit := do
  if (firstDup' module.initializers).isSome then
    throw (.invalidInitializer module.initializers[0]!)
  for initializer in module.initializers do
    let some signature := index.callSignature? (.declaration initializer) |
      throw (.invalidInitializer initializer)
    unless signature.params.isEmpty && signature.results.size == 1 do
      throw (.invalidInitializer initializer)
  for (global, index) in module.globals.toList.zipIdx do
    unless global.kind.valueType == global.init.valueType do
      throw (.invalidGlobalInitializer index)

private def validateModulePostExports (index : CheckIndex) (module : Fir.Wasm.Module) :
    Except SymbolicError Unit := do
  if let some memory := module.memory then
    unless memory.pagesMin.toNat ≤ 65536 do
      throw .invalidMemoryLimits
    if let some pagesMax := memory.pagesMax then
      unless memory.pagesMin.toNat ≤ pagesMax.toNat &&
          pagesMax.toNat ≤ 65536 do
        throw .invalidMemoryLimits
    if let some exportName := memory.exportName then
      if module.exports.any (·.toString == exportName) then
        throw (.duplicateExport (Name.mkSimple exportName))
  else if !module.dataSegments.isEmpty then
    throw (.dataSegmentWithoutMemory 0)
  if let some memory := module.memory then
    let initialBytes := memory.pagesMin.toNat * 65536
    for (segment, index) in module.dataSegments.toList.zipIdx do
      unless segment.offset.toNat + segment.bytes.size ≤ initialBytes do
        throw (.dataSegmentOutOfBounds index)
  validateModuleInitAndGlobals index module

private theorem forIn_array_except_mono {α ε : Type} (xs : Array α)
    {f g : α → PUnit → Except ε (ForInStep PUnit)}
    (hStep : ∀ x u s, f x u = .ok s → g x u = .ok s)
    {v : PUnit} (h : forIn xs PUnit.unit f = .ok v) :
    forIn xs PUnit.unit g = .ok v := by
  have go : ∀ (ys : List α) (u v : PUnit),
      forIn ys u f = .ok v → forIn ys u g = .ok v := by
    intro ys
    induction ys with
    | nil => intro u v hY; exact hY
    | cons y ys ih =>
        intro u v hY
        simp only [List.forIn_cons, Bind.bind, Except.bind] at hY ⊢
        cases hf : f y u with
        | error _ => simp [hf] at hY
        | ok step =>
            rw [hStep y u step hf]
            simp only [hf] at hY
            cases step with
            | done _ => exact hY
            | yield u' => exact ih u' v hY
  rw [← Array.forIn_toList] at h ⊢
  exact go xs.toList PUnit.unit v h

private theorem validateModuleInitAndGlobals_mono
    {idx1 idx2 : CheckIndex} {m1 m2 : Fir.Wasm.Module}
    (hInit : m1.initializers = m2.initializers)
    (hGlob : m1.globals = m2.globals)
    (hCall : ∀ n s, idx1.callSignature? (.declaration n) = some s →
      idx2.callSignature? (.declaration n) = some s)
    (hOk : validateModuleInitAndGlobals idx1 m1 = .ok ()) :
    validateModuleInitAndGlobals idx2 m2 = .ok () := by
  unfold validateModuleInitAndGlobals at hOk ⊢
  rw [hInit, hGlob] at hOk
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hOk ⊢
  by_cases hDup : (firstDup' m2.initializers).isSome = true
  · simp [hDup] at hOk
  · simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
    split at hOk
    · cases hOk
    · rename_i _ v hL
      have hLoop2 := forIn_array_except_mono m2.initializers (g := fun initializer _ =>
          match idx2.callSignature? (.declaration initializer) with
          | some signature =>
              if (signature.params.isEmpty && signature.results.size == 1) = true then
                Except.ok (ForInStep.yield PUnit.unit)
              else Except.error (SymbolicError.invalidInitializer initializer)
          | _ => Except.error (SymbolicError.invalidInitializer initializer)) (fun x _ s hS => by
        cases hC : idx1.callSignature? (.declaration x) with
        | none => simp [hC] at hS
        | some sig =>
            rw [hCall x sig hC]
            simpa [hC] using hS) hL
      rw [hLoop2]
      exact hOk

private theorem validateModulePostExports_mono
    {idx1 idx2 : CheckIndex} {m1 m2 : Fir.Wasm.Module}
    (hMem : m1.memory = m2.memory)
    (hExp : m1.exports = m2.exports)
    (hData : m1.dataSegments = m2.dataSegments)
    (hInit : m1.initializers = m2.initializers)
    (hGlob : m1.globals = m2.globals)
    (hCall : ∀ n s, idx1.callSignature? (.declaration n) = some s →
      idx2.callSignature? (.declaration n) = some s)
    (hOk : validateModulePostExports idx1 m1 = .ok ()) :
    validateModulePostExports idx2 m2 = .ok () := by
  have hTail : validateModuleInitAndGlobals idx1 m2 = .ok () →
      validateModuleInitAndGlobals idx2 m2 = .ok () :=
    validateModuleInitAndGlobals_mono rfl rfl hCall
  have hInitEq : validateModuleInitAndGlobals idx1 m1 = validateModuleInitAndGlobals idx1 m2 := by
    unfold validateModuleInitAndGlobals; rw [hInit, hGlob]
  unfold validateModulePostExports at hOk ⊢
  rw [hInitEq, hMem, hExp, hData] at hOk
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hOk ⊢
  cases hM : m2.memory with
  | none =>
      simp only [hM] at hOk ⊢
      by_cases hDE : (!m2.dataSegments.isEmpty) = true
      · simp [hDE] at hOk
      · simp only [hDE, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        exact hTail hOk
  | some memory =>
      simp only [hM] at hOk ⊢
      by_cases hMin : memory.pagesMin.toNat ≤ 65536
      · simp only [hMin, ↓reduceIte] at hOk ⊢
        cases hMaxOpt : memory.pagesMax with
        | none =>
            simp only [hMaxOpt] at hOk ⊢
            cases hExpOpt : memory.exportName with
            | none =>
                simp only [hExpOpt] at hOk ⊢
                split at hOk
                · cases hOk
                · exact hTail hOk
            | some exportName =>
                simp only [hExpOpt] at hOk ⊢
                by_cases hAny : (m2.exports.any (·.toString == exportName)) = true
                · simp [hAny] at hOk
                · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                  split at hOk
                  · cases hOk
                  · exact hTail hOk
        | some pagesMax =>
            simp only [hMaxOpt] at hOk ⊢
            by_cases hMax : (decide (memory.pagesMin.toNat ≤ pagesMax.toNat) &&
                decide (pagesMax.toNat ≤ 65536)) = true
            · simp only [hMax, ↓reduceIte] at hOk ⊢
              cases hExpOpt : memory.exportName with
              | none =>
                  simp only [hExpOpt] at hOk ⊢
                  split at hOk
                  · cases hOk
                  · exact hTail hOk
              | some exportName =>
                  simp only [hExpOpt] at hOk ⊢
                  by_cases hAny : (m2.exports.any (·.toString == exportName)) = true
                  · simp [hAny] at hOk
                  · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                    split at hOk
                    · cases hOk
                    · exact hTail hOk
            · simp [hMax] at hOk
      · simp only [hMin, ↓reduceIte] at hOk
        cases hOk

private def validateModuleShapeSpec (index : CheckIndex) (module : Fir.Wasm.Module) :
    Except SymbolicError Unit := do
  let functionNames := module.functions.map (·.name)
  if let some name := firstDup' functionNames then
    throw (.duplicateFunction name)
  if let some name := firstDup' module.closureDispatch then
    throw (.duplicateClosureTarget name)
  if let some descriptor := firstDup' module.closureDescriptors then
    throw (.duplicateClosureDescriptor descriptor)
  let closureTargets := hashSetOfArray' module.closureDispatch
  let closureDescriptors := hashSetOfArray' module.closureDescriptors
  for operation in module.runtimeOperations do
    if let some name := operation.closureTarget? then
      unless closureTargets.contains name do
        throw (.missingClosureTarget name)
    if let some descriptor := operation.closureDescriptor? then
      unless closureDescriptors.contains descriptor do
        throw (.missingClosureDescriptor descriptor)
  let expectedOperations := collectRuntimeOps module.functions
  unless runtimeOperationsValid module index.callSignature? module.runtimeOperations expectedOperations do
    throw .runtimeOperationOrder
  validateOperations module.runtimeOperations.toList 0
  let expectedImports := module.runtimeOperations.mapIdx runtimeImport
  validateImportPrefix expectedImports.toList module.imports.toList 0
  if (firstDup' (module.imports.map (·.key))).isSome then
    throw .duplicateImportKey
  let importNames := module.imports.map fun import_ =>
    (import_.moduleName, import_.itemName)
  if let some (moduleName, itemName) := firstDup' importNames then
    throw (.duplicateImportName moduleName itemName)
  let externalNames := module.imports.filterMap (·.declaration?)
  if let some name := firstDup' (externalNames ++ functionNames) then
    throw (.duplicateDeclaration name)
  if let some name := firstDup' module.exports then
    throw (.duplicateExport name)
  let functionNameSet := hashSetOfArray' functionNames
  for name in module.exports do
    unless functionNameSet.contains name do
      throw (.unknownExport name)
  validateModulePostExports index module

private theorem validateModuleShape_eq_spec (m : Fir.Wasm.Module) :
    validateModuleShape m = validateModuleShapeSpec m.checkIndex m := rfl

private theorem array_forM_ok_of_all {α ε : Type} (xs : Array α) {f : α → Except ε Unit}
    (hAll : ∀ x ∈ xs, f x = .ok ()) : xs.forM f = .ok () := by
  have go : ∀ (ys : List α), (∀ x ∈ ys, f x = .ok ()) → ys.forM f = .ok () := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih =>
        intro h
        change f y >>= (fun _ => ys.forM f) = .ok ()
        rw [h y List.mem_cons_self]
        exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  rw [← Array.toArray_toList (xs := xs)]
  simp only [Array.forM_eq_forM, List.forM_toArray]
  exact go xs.toList fun x hx => hAll x (Array.mem_toList_iff.mp hx)

private theorem validateModule_ok_of_parts {m : Fir.Wasm.Module}
    (hShape : validateModuleShape m = .ok ())
    (hLazy : m.lazyCacheInitializersValid = true)
    (hFns : ∀ f ∈ m.functions, validateFunction m f = .ok ()) :
    validateModule m = .ok () := by
  have hUnfold : validateModule m = (do
      validateModuleShape m
      (unless m.lazyCacheInitializersValid do
        throw (.invalidInitializer m.initializers[0]!))
      m.functions.forM (validateFunction m)) := rfl
  rw [hUnfold, hShape]
  simp only [hLazy, ↓reduceIte, Bind.bind, Except.bind]
  exact array_forM_ok_of_all m.functions hFns

private theorem validateModuleShape_of_validateModule {m : Fir.Wasm.Module}
    (hValid : validateModule m = .ok ()) :
    validateModuleShape m = .ok () := by
  have hUnfold : validateModule m = (do
      validateModuleShape m
      (unless m.lazyCacheInitializersValid do
        throw (.invalidInitializer m.initializers[0]!))
      m.functions.forM (validateFunction m)) := rfl
  rw [hUnfold] at hValid
  simp only [Bind.bind, Except.bind] at hValid
  cases hS : validateModuleShape m with
  | error _ => simp [hS] at hValid
  | ok u => cases u; rfl

/-! ## Section 2: General `validateModule` Preservation Across `CachedExport.route` -/

/-! ### 2A. Runtime-operation set characterization -/

mutual

private def HasOpInInstr (op : RuntimeOp) : Instruction → Prop
  | .call (.runtime op') => op' = op
  | .block _ body | .loop _ body => HasOpInInstrs op body
  | .ifElse t e => HasOpInInstrs op t ∨ HasOpInInstrs op e
  | _ => False
termination_by instr => sizeOf instr
decreasing_by all_goals simp_wf; omega

private def HasOpInInstrs (op : RuntimeOp) : List Instruction → Prop
  | [] => False
  | i :: rest => HasOpInInstr op i ∨ HasOpInInstrs op rest
termination_by instrs => sizeOf instrs
decreasing_by all_goals simp_wf; omega

end

private theorem hasOpInInstrs_iff_mem {op : RuntimeOp} {instrs : List Instruction} :
    HasOpInInstrs op instrs ↔ ∃ i ∈ instrs, HasOpInInstr op i := by
  induction instrs with
  | nil => simp [HasOpInInstrs]
  | cons i rest ih =>
      simp only [HasOpInInstrs, ih]
      constructor
      · rintro (h | ⟨j, hj, ho⟩)
        · exact ⟨i, List.mem_cons_self, h⟩
        · exact ⟨j, List.mem_cons_of_mem _ hj, ho⟩
      · rintro ⟨j, hj, ho⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl ho
        · exact Or.inr ⟨j, hj, ho⟩

private theorem hasOpInInstrs_append {op : RuntimeOp} {xs ys : List Instruction} :
    HasOpInInstrs op (xs ++ ys) ↔ HasOpInInstrs op xs ∨ HasOpInInstrs op ys := by
  simp only [hasOpInInstrs_iff_mem]
  constructor
  · rintro ⟨i, hi, hOp⟩
    rcases List.mem_append.mp hi with h | h
    · exact Or.inl ⟨i, h, hOp⟩
    · exact Or.inr ⟨i, h, hOp⟩
  · rintro (⟨i, hi, hOp⟩ | ⟨i, hi, hOp⟩)
    · exact ⟨i, List.mem_append_left _ hi, hOp⟩
    · exact ⟨i, List.mem_append_right _ hi, hOp⟩

private theorem collectRuntimeOps_instr_spec
    (instr : Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    (hInv : ∀ x, st.2.contains x = true ↔ x ∈ st.1) :
    let res := collectRuntimeOpsFrom.collectInstruction st instr
    (∀ x, res.2.contains x = true ↔ x ∈ res.1) ∧
    (∀ x, x ∈ res.1 ↔ x ∈ st.1 ∨ HasOpInInstr x instr) := by
  have goList : ∀ (instrs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ x, st.2.contains x = true ↔ x ∈ st.1) →
      (∀ i ∈ instrs, ∀ s, (∀ x, s.2.contains x = true ↔ x ∈ s.1) →
        let r := collectRuntimeOpsFrom.collectInstruction s i
        (∀ x, r.2.contains x = true ↔ x ∈ r.1) ∧
        (∀ x, x ∈ r.1 ↔ x ∈ s.1 ∨ HasOpInInstr x i)) →
      let res := instrs.foldl collectRuntimeOpsFrom.collectInstruction st
      (∀ x, res.2.contains x = true ↔ x ∈ res.1) ∧
      (∀ x, x ∈ res.1 ↔ x ∈ st.1 ∨ HasOpInInstrs x instrs) := by
    intro instrs
    induction instrs with
    | nil =>
        intro st hI _
        exact ⟨hI, fun x => by simp [HasOpInInstrs]⟩
    | cons hd tl ih =>
        intro st hI hStep
        simp only [List.foldl_cons]
        have ⟨hI1, hM1⟩ := hStep hd List.mem_cons_self st hI
        have ⟨hI2, hM2⟩ := ih _ hI1 fun i hi => hStep i (List.mem_cons_of_mem _ hi)
        refine ⟨hI2, fun x => ?_⟩
        rw [hM2, hM1]
        simp only [HasOpInInstrs]
        exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
               fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
  cases instr
  case call target =>
      cases target with
      | declaration _ =>
          simp only [collectRuntimeOpsFrom.collectInstruction, HasOpInInstr]
          exact ⟨hInv, fun _ => by simp⟩
      | runtime op =>
          simp only [collectRuntimeOpsFrom.collectInstruction, HasOpInInstr]
          by_cases hC : st.2.contains op = true
          · simp only [hC, ↓reduceIte]
            have hIn : op ∈ st.1 := (hInv op).mp hC
            exact ⟨hInv, fun x => ⟨fun h => Or.inl h, fun h => by
              rcases h with h | rfl
              · exact h
              · exact hIn⟩⟩
          · simp only [hC, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun x => ?_, fun x => ?_⟩
            · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
                Array.mem_push, hInv]
              exact ⟨fun h => by rcases h with rfl | h; exact Or.inr rfl; exact Or.inl h,
                     fun h => by rcases h with h | rfl; exact Or.inr h; exact Or.inl rfl⟩
            · simp only [Array.mem_push]
              exact ⟨fun h => by rcases h with h | rfl; exact Or.inl h; exact Or.inr rfl,
                     fun h => by rcases h with h | rfl; exact Or.inl h; exact Or.inr rfl⟩
  case block label body =>
      simp only [collectRuntimeOpsFrom.collectInstruction]
      have ⟨hI, hM⟩ := goList body st hInv fun i hi s hs =>
        collectRuntimeOps_instr_spec i s hs
      exact ⟨hI, fun x => by simpa [HasOpInInstr] using hM x⟩
  case loop label body =>
      simp only [collectRuntimeOpsFrom.collectInstruction]
      have ⟨hI, hM⟩ := goList body st hInv fun i hi s hs =>
        collectRuntimeOps_instr_spec i s hs
      exact ⟨hI, fun x => by simpa [HasOpInInstr] using hM x⟩
  case ifElse t e =>
      simp only [collectRuntimeOpsFrom.collectInstruction]
      have ⟨hI1, hM1⟩ := goList t st hInv fun i hi s hs =>
        collectRuntimeOps_instr_spec i s hs
      have ⟨hI2, hM2⟩ := goList e _ hI1 fun i hi s hs =>
        collectRuntimeOps_instr_spec i s hs
      refine ⟨hI2, fun x => ?_⟩
      rw [hM2, hM1]
      simp only [HasOpInInstr]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
             fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
  all_goals
      simp only [collectRuntimeOpsFrom.collectInstruction, HasOpInInstr]
      exact ⟨hInv, fun _ => by simp⟩
termination_by sizeOf instr
decreasing_by
  all_goals simp_wf
  all_goals (have := List.sizeOf_lt_of_mem ‹_›; omega)

private theorem collectRuntimeOps_mem_iff (fns : Array Fir.Wasm.Function) (op : RuntimeOp) :
    op ∈ collectRuntimeOps fns ↔ ∃ fn ∈ fns, HasOpInInstrs op fn.body := by
  have goBody : ∀ (instrs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ x, st.2.contains x = true ↔ x ∈ st.1) →
      let res := instrs.foldl collectRuntimeOpsFrom.collectInstruction st
      (∀ x, res.2.contains x = true ↔ x ∈ res.1) ∧
      (∀ x, x ∈ res.1 ↔ x ∈ st.1 ∨ HasOpInInstrs x instrs) := by
    intro instrs
    induction instrs with
    | nil =>
        intro st hI
        exact ⟨hI, fun x => by simp [HasOpInInstrs]⟩
    | cons hd tl ih =>
        intro st hI
        simp only [List.foldl_cons]
        have ⟨hI1, hM1⟩ := collectRuntimeOps_instr_spec hd st hI
        have ⟨hI2, hM2⟩ := ih _ hI1
        refine ⟨hI2, fun x => ?_⟩
        rw [hM2, hM1]
        simp only [HasOpInInstrs]
        exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
               fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
  have goFns : ∀ (fs : List Fir.Wasm.Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ x, st.2.contains x = true ↔ x ∈ st.1) →
      let res := fs.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) st
      (∀ x, res.2.contains x = true ↔ x ∈ res.1) ∧
      (∀ x, x ∈ res.1 ↔ x ∈ st.1 ∨ ∃ fn ∈ fs, HasOpInInstrs x fn.body) := by
    intro fs
    induction fs with
    | nil =>
        intro st hI
        exact ⟨hI, fun x => by simp⟩
    | cons fn rest ih =>
        intro st hI
        simp only [List.foldl_cons]
        have ⟨hI1, hM1⟩ := goBody fn.body st hI
        have ⟨hI2, hM2⟩ := ih _ hI1
        refine ⟨hI2, fun x => ?_⟩
        rw [hM2, hM1]
        constructor
        · rintro ((h | h) | ⟨g, hg, ho⟩)
          · exact Or.inl h
          · exact Or.inr ⟨fn, List.mem_cons_self, h⟩
          · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, ho⟩
        · rintro (h | ⟨g, hg, ho⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp hg with rfl | hg
            · exact Or.inl (Or.inr ho)
            · exact Or.inr ⟨g, hg, ho⟩
  unfold collectRuntimeOps collectRuntimeOpsFrom
  rw [← Array.foldl_toList]
  have hInit : ∀ x,
      ((#[ ] : Array RuntimeOp).foldl
        (init := Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + fns.size))
        fun seen op => seen.insert op).contains x = true ↔ x ∈ (#[] : Array RuntimeOp) := by
    intro x; simp
  have ⟨_, hM⟩ := goFns fns.toList
    (#[] , (#[] : Array RuntimeOp).foldl
      (init := Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + fns.size))
      fun seen op => seen.insert op) hInit
  simpa [Array.mem_toList_iff] using hM op

private theorem hasOpInInstrs_loadBody (name : Name) (slot : Nat) (kind : AbiKind)
    (evaluator : Name) (op : RuntimeOp) :
    HasOpInInstrs op (loadBody name slot kind evaluator) ↔ op = .cacheSet name kind := by
  simp only [loadBody, HasOpInInstrs, HasOpInInstr, false_or, or_false]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-! ### 2B. `callSignature?`, `checkIndex`, `cacheGlobalKinds`, and `globalKinds` under routing -/

private def insertDeclCall' (calls : Std.HashMap Name Signature) (name : Name)
    (sig : Signature) : Std.HashMap Name Signature :=
  if calls.contains name then calls else calls.insert name sig

private theorem foldl_insertDeclCall_eq_of_map_eq
    {fs1 fs2 : List Fir.Wasm.Function} {init : Std.HashMap Name Signature}
    (hMap : fs1.map (fun f => (f.name, f.signature)) = fs2.map (fun f => (f.name, f.signature))) :
    fs1.foldl (fun calls f => insertDeclCall' calls f.name f.signature) init =
    fs2.foldl (fun calls f => insertDeclCall' calls f.name f.signature) init := by
  induction fs1 generalizing fs2 init with
  | nil =>
      cases fs2 with
      | nil => rfl
      | cons _ _ => simp at hMap
  | cons a as ih =>
      cases fs2 with
      | nil => simp at hMap
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hMap
          obtain ⟨⟨hName, hSig⟩, hTail⟩ := hMap
          simp only [List.foldl_cons, hName, hSig]
          exact ih hTail

private theorem foldl_insertDeclCall_imports_contains
    (imps : List Fir.Wasm.Import) (init : Std.HashMap Name Signature) (q : Name) :
    (imps.foldl (fun calls imp =>
      match imp.declaration? with
      | some name => insertDeclCall' calls name imp.signature
      | none => calls) init).contains q = true ↔
      init.contains q = true ∨ q ∈ imps.filterMap (·.declaration?) := by
  induction imps generalizing init with
  | nil => simp
  | cons imp rest ih =>
      simp only [List.foldl_cons, List.filterMap_cons]
      cases hD : imp.declaration? with
      | none => simpa [hD] using ih init
      | some name =>
          simp only [List.mem_cons, ih]
          unfold insertDeclCall'
          by_cases hC : init.contains name = true
          · simp only [hC, ↓reduceIte]
            constructor
            · intro h; rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
            · intro h
              rcases h with h | rfl | h
              · exact Or.inl h
              · exact Or.inl hC
              · exact Or.inr h
          · simp only [hC, Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert,
              Bool.or_eq_true, beq_iff_eq]
            exact ⟨fun h => by rcases h with (rfl | h) | h; exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h),
                   fun h => by rcases h with h | rfl | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr h⟩

private theorem foldl_insertDeclCall_fns_contains
    (fns : List Fir.Wasm.Function) (init : Std.HashMap Name Signature) (q : Name) :
    (fns.foldl (fun calls fn => insertDeclCall' calls fn.name fn.signature) init).contains q = true ↔
      init.contains q = true ∨ q ∈ fns.map (·.name) := by
  induction fns generalizing init with
  | nil => simp
  | cons fn rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih]
      unfold insertDeclCall'
      by_cases hC : init.contains fn.name = true
      · simp only [hC, ↓reduceIte]
        constructor
        · intro h; rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
        · intro h
          rcases h with h | rfl | h
          · exact Or.inl h
          · exact Or.inl hC
          · exact Or.inr h
      · simp only [hC, Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert,
          Bool.or_eq_true, beq_iff_eq]
        exact ⟨fun h => by rcases h with (rfl | h) | h; exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h),
               fun h => by rcases h with h | rfl | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr h⟩

private theorem hashMap_contains_eq_isSome_get? [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (m : Std.HashMap α β) (k : α) :
    m.contains k = (m.get? k).isSome := by
  cases hc : m.contains k with
  | false =>
      have hNot : k ∉ m := fun h => by
        rw [Std.HashMap.mem_iff_contains.mp h] at hc; cases hc
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_eq_none hNot]
      rfl
  | true =>
      have hMem : k ∈ m := Std.HashMap.mem_iff_contains.mpr hc
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_eq_some_getElem hMem]
      rfl

private theorem foldl_insertDeclCall_emptyCap_ext
    (imps : List Fir.Wasm.Import) (fns : List Fir.Wasm.Function) (cap1 cap2 : Nat) (q : Name) :
    (fns.foldl (fun calls fn => insertDeclCall' calls fn.name fn.signature)
      (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some name => insertDeclCall' calls name imp.signature
        | none => calls) (Std.HashMap.emptyWithCapacity cap1))).get? q =
    (fns.foldl (fun calls fn => insertDeclCall' calls fn.name fn.signature)
      (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some name => insertDeclCall' calls name imp.signature
        | none => calls) (Std.HashMap.emptyWithCapacity cap2))).get? q := by
  have hExt : ∀ (m1 m2 : Std.HashMap Name Signature),
      (∀ k, m1.get? k = m2.get? k) →
      ∀ k, (fns.foldl (fun calls fn => insertDeclCall' calls fn.name fn.signature) m1).get? k =
           (fns.foldl (fun calls fn => insertDeclCall' calls fn.name fn.signature) m2).get? k := by
    induction fns with
    | nil => intro m1 m2 h k; exact h k
    | cons fn rest ih =>
        intro m1 m2 h k
        simp only [List.foldl_cons]
        apply ih
        intro x
        have hC : m1.contains fn.name = m2.contains fn.name := by
          rw [hashMap_contains_eq_isSome_get?, hashMap_contains_eq_isSome_get?, h]
        unfold insertDeclCall'
        rw [hC]
        split
        · exact h x
        · by_cases hx : fn.name = x
          · subst hx; simp
          · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?,
              Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert,
              ite_eq_right_iff.mpr (fun ht => False.elim (hx (beq_iff_eq.mp ht))),
              ite_eq_right_iff.mpr (fun ht => False.elim (hx (beq_iff_eq.mp ht))),
              ← Std.HashMap.get?_eq_getElem?, ← Std.HashMap.get?_eq_getElem?, h x]
  have hImp : ∀ (m1 m2 : Std.HashMap Name Signature),
      (∀ k, m1.get? k = m2.get? k) →
      ∀ k, (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some name => insertDeclCall' calls name imp.signature
        | none => calls) m1).get? k =
      (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some name => insertDeclCall' calls name imp.signature
        | none => calls) m2).get? k := by
    induction imps with
    | nil => intro m1 m2 h k; exact h k
    | cons imp rest ih =>
        intro m1 m2 h k
        simp only [List.foldl_cons]
        cases hD : imp.declaration? with
        | none => exact ih m1 m2 h k
        | some name =>
            apply ih
            intro x
            dsimp only
            have hC : m1.contains name = m2.contains name := by
              rw [hashMap_contains_eq_isSome_get?, hashMap_contains_eq_isSome_get?, h]
            unfold insertDeclCall'
            rw [hC]
            split
            · exact h x
            · by_cases hx : name = x
              · subst hx; simp
              · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?,
                  Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert,
                  ite_eq_right_iff.mpr (fun ht => False.elim (hx (beq_iff_eq.mp ht))),
                  ite_eq_right_iff.mpr (fun ht => False.elim (hx (beq_iff_eq.mp ht))),
                  ← Std.HashMap.get?_eq_getElem?, ← Std.HashMap.get?_eq_getElem?, h x]
  exact hExt _ _ (hImp _ _ (fun k => by simp)) q

private theorem array_find?_setIfInBounds_push_of_same_name
    {fns : Array Fir.Wasm.Function} {index : Nat} (hIdx : index < fns.size)
    {load eval : Fir.Wasm.Function}
    (hLoadName : load.name = (fns[index]'hIdx).name)
    (hLoadSig : load.signature = (fns[index]'hIdx).signature)
    {query : Name} (hNe : query ≠ eval.name) :
    (((fns.setIfInBounds index load).push eval).find? (·.name == query)).map Function.signature =
      (fns.find? (·.name == query)).map Function.signature := by
  have hListEq : ((fns.setIfInBounds index load).push eval).toList =
      (fns.toList.set index load) ++ [eval] := by
    simp [Array.toList_push, Array.toList_setIfInBounds]
  rw [← Array.find?_toList, ← Array.find?_toList, hListEq, List.find?_append]
  have hSetEq : ∀ (xs : List Fir.Wasm.Function) (i : Nat) (hi : i < xs.length),
      load.name = xs[i].name → load.signature = xs[i].signature →
      ((xs.set i load).find? (·.name == query)).map Function.signature =
        (xs.find? (·.name == query)).map Function.signature := by
    intro xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
        intro i hi hN hS
        cases i with
        | zero =>
            simp only [List.set_cons_zero, List.find?_cons]
            simp only [List.getElem_cons_zero] at hN hS
            rw [hN]
            cases x.name == query <;> simp [hS]
        | succ i =>
            simp only [List.set_cons_succ, List.find?_cons]
            cases x.name == query with
            | true => rfl
            | false =>
                exact ih i (by simpa using hi)
                  (by simpa using hN) (by simpa using hS)
  have hPrefix := hSetEq fns.toList index (by simpa using hIdx)
    (by simpa using hLoadName) (by simpa using hLoadSig)
  cases hFind : (fns.toList.set index load).find? (·.name == query) with
  | some f =>
      rw [hFind] at hPrefix
      simpa [hFind] using hPrefix
  | none =>
      have hEvalF : (eval.name == query) = false :=
        beq_false_of_ne (Ne.symm hNe)
      have hFindEval : [eval].find? (·.name == query) = none := by
        dsimp only [List.find?]
        rw [hEvalF]
      rw [hFindEval, Option.or_none]
      rw [hFind] at hPrefix
      exact hPrefix

private theorem cacheGlobalKinds_getElem?_of_valid
    {m : Fir.Wasm.Module}
    (hValid : validateModule m = .ok ())
    {slot : Nat} (hSlot : slot < m.initializers.size)
    {kind : AbiKind}
    (hSig : (m.callSignature? (.declaration (m.initializers[slot]'hSlot))).bind (·.results[0]?) =
      some kind) :
    m.cacheGlobalKinds[2 * slot]? = some .uint32 ∧
    m.cacheGlobalKinds[2 * slot + 1]? = some kind := by
  have step : ∀ (names : List Name) (acc : Array AbiKind),
      (∀ n ∈ names, ∃ k, (m.callSignature? (.declaration n)).bind (·.results[0]?) = some k) →
      ∀ (j : Nat) (hj : j < names.length) (k : AbiKind),
        (m.callSignature? (.declaration names[j])).bind (·.results[0]?) = some k →
        let res := names.foldl (fun kinds name =>
          match m.callSignature? (.declaration name) with
          | some signature =>
              match signature.results[0]? with
              | some result => (kinds.push .uint32).push result
              | none => kinds
          | none => kinds) acc
        res[acc.size + 2 * j]? = some .uint32 ∧
        res[acc.size + 2 * j + 1]? = some k := by
    intro names
    induction names with
    | nil => intro _ _ j hj; simp at hj
    | cons hd tl ih =>
        intro acc hAll j hj k hk
        simp only [List.foldl_cons]
        obtain ⟨kHd, hKHd⟩ := hAll hd List.mem_cons_self
        have hStepAcc :
            (match m.callSignature? (.declaration hd) with
             | some signature =>
                 match signature.results[0]? with
                 | some result => (acc.push .uint32).push result
                 | none => acc
             | none => acc) = (acc.push .uint32).push kHd := by
          cases hCS : m.callSignature? (.declaration hd) with
          | none => simp [hCS] at hKHd
          | some sig =>
              simp only [hCS, Option.bind_some] at hKHd ⊢
              rw [hKHd]
        rw [hStepAcc]
        have hRestPres : ∀ (xs : List Name) (a : Array AbiKind) (idx : Nat),
            idx < a.size →
            (xs.foldl (fun kinds name =>
              match m.callSignature? (.declaration name) with
              | some signature =>
                  match signature.results[0]? with
                  | some result => (kinds.push .uint32).push result
                  | none => kinds
              | none => kinds) a)[idx]? = a[idx]? := by
          intro xs
          induction xs with
          | nil => intro _ _ _; rfl
          | cons y ys ihy =>
              intro a idx hlt
              simp only [List.foldl_cons]
              cases hCS : m.callSignature? (.declaration y) with
              | none => dsimp only; exact ihy a idx hlt
              | some sig =>
                  dsimp only
                  cases hR0 : sig.results[0]? with
                  | none => dsimp only; exact ihy a idx hlt
                  | some r0 =>
                      dsimp only
                      have hlt1 : idx < (a.push .uint32).size := by
                        simp only [Array.size_push]; omega
                      have hlt2 : idx < ((a.push .uint32).push r0).size := by
                        simp only [Array.size_push]; omega
                      rw [ihy _ idx hlt2]
                      simp only [Array.getElem?_push_lt hlt1, Array.getElem_push_lt hlt,
                        Array.getElem?_eq_getElem hlt]
        cases j with
        | zero =>
            simp only [List.getElem_cons_zero] at hk
            have hkEq : kHd = k := Option.some.inj (hKHd.symm.trans hk)
            subst hkEq
            simp only [Nat.mul_zero, Nat.add_zero]
            have h1 := hRestPres tl ((acc.push .uint32).push kHd) acc.size (by simp; omega)
            have h2 := hRestPres tl ((acc.push .uint32).push kHd) (acc.size + 1) (by simp)
            rw [h1, h2]
            constructor
            · have ha : acc.size < (acc.push .uint32).size := by simp
              rw [Array.getElem?_push_lt ha, Array.getElem_push_eq]
            · have hEqSz : acc.size + 1 = (acc.push .uint32).size := by simp
              rw [hEqSz, Array.getElem?_push_size]
        | succ j =>
            have ⟨h1, h2⟩ := ih ((acc.push .uint32).push kHd)
              (fun n hn => hAll n (List.mem_cons_of_mem _ hn))
              j (by simpa using hj) k (by simpa using hk)
            simp only [Array.size_push] at h1 h2
            have hE1 : acc.size + 2 * (j + 1) = acc.size + 1 + 1 + 2 * j := by omega
            rw [hE1]
            exact ⟨h1, h2⟩
  have ⟨h1, h2⟩ := step m.initializers.toList #[]
    (fun n hn => initializerResultKind_of_validateModule hValid hn)
    slot (by simpa using hSlot) kind (by simpa using hSig)
  have hF : m.cacheGlobalKinds = m.initializers.toList.foldl (fun kinds name =>
      match m.callSignature? (.declaration name) with
      | some signature =>
          match signature.results[0]? with
          | some result => (kinds.push .uint32).push result
          | none => kinds
      | none => kinds) #[] := by
    unfold Module.cacheGlobalKinds
    rw [← Array.foldl_toList]
    rfl
  rw [hF]
  have h1' : (m.initializers.toList.foldl (fun kinds name =>
      match m.callSignature? (.declaration name) with
      | some signature =>
          match signature.results[0]? with
          | some result => (kinds.push .uint32).push result
          | none => kinds
      | none => kinds) #[])[2 * slot]? = some .uint32 := by simpa using h1
  have h2' : (m.initializers.toList.foldl (fun kinds name =>
      match m.callSignature? (.declaration name) with
      | some signature =>
          match signature.results[0]? with
          | some result => (kinds.push .uint32).push result
          | none => kinds
      | none => kinds) #[])[2 * slot + 1]? = some kind := by simpa using h2
  exact ⟨h1', h2'⟩

private theorem runtimeImport_present_of_validateImportPrefix
    {expected actual : List Fir.Wasm.Import} {idx : Nat}
    (hPref : validateImportPrefix expected actual idx = .ok ())
    {imp : Fir.Wasm.Import} (hMem : imp ∈ expected) :
    ∃ a ∈ actual, (a.key == imp.key) = true := by
  induction expected generalizing actual idx with
  | nil => cases hMem
  | cons e es ih =>
      cases actual with
      | nil =>
          simp only [validateImportPrefix, throw, throwThe, MonadExceptOf.throw] at hPref
          cases hPref
      | cons a as =>
          unfold validateImportPrefix at hPref
          simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hPref
          by_cases hOk : (a == e) = true
          · simp only [hOk, ↓reduceIte] at hPref
            rcases List.mem_cons.mp hMem with rfl | hMem
            · cases a; cases imp
              change Fir.Wasm.instBEqImport.beq _ _ = true at hOk
              unfold Fir.Wasm.instBEqImport.beq at hOk
              simp only [Bool.and_eq_true] at hOk
              exact ⟨_, List.mem_cons_self, hOk.1⟩
            · obtain ⟨b, hb, hk⟩ := ih hPref hMem
              exact ⟨b, List.mem_cons_of_mem _ hb, hk⟩
          · simp only [hOk] at hPref
            cases hPref

private theorem abiKind_beq_eq {a b : AbiKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | (
    change Fir.Wasm.instBEqAbiKind.beq _ _ = true at h;
    unfold Fir.Wasm.instBEqAbiKind.beq at h; cases h)

private theorem importKey_beq_runtime_cacheSet {k : ImportKey} {name : Name} {kind : AbiKind}
    (h : (k == .runtime (.cacheSet name kind)) = true) :
    k = .runtime (.cacheSet name kind) := by
  cases k with
  | external _ =>
      change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
      unfold Fir.Wasm.instBEqImportKey.beq at h
      cases h
  | runtime op =>
      change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
      unfold Fir.Wasm.instBEqImportKey.beq at h
      cases op with
      | cacheSet n k' =>
          change Fir.Wasm.instBEqRuntimeOp.beq _ _ = true at h
          unfold Fir.Wasm.instBEqRuntimeOp.beq at h
          change (n == name && k' == kind) = true at h
          simp only [Bool.and_eq_true] at h
          rw [beq_iff_eq.mp h.1, abiKind_beq_eq h.2]
      | _ =>
          change Fir.Wasm.instBEqRuntimeOp.beq _ _ = true at h
          unfold Fir.Wasm.instBEqRuntimeOp.beq at h
          cases h

/-! ### 2C. Instruction-checker monotonicity under extended call index & function renaming -/

private theorem popKinds_ok_rename {n1 n2 : Name} {stack expected rem : OperandStack}
    (h : popKinds n1 stack expected = .ok rem) :
    popKinds n2 stack expected = .ok rem := by
  unfold popKinds at h ⊢
  by_cases hLen : stack.length < expected.length
  · simp only [hLen, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h
    cases h
  · simp only [hLen, ↓reduceIte] at h ⊢
    by_cases hMatch : stackMatches (stack.drop (stack.length - expected.length)) expected = true
    · simpa [hMatch, pure, Except.pure] using h
    · simp only [hMatch, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw] at h
      cases h

private theorem mergeFallthrough_ok_rename {n1 n2 : Name} {l r out : Option OperandStack}
    (h : mergeFallthrough n1 l r = .ok out) :
    mergeFallthrough n2 l r = .ok out := by
  unfold mergeFallthrough at h ⊢
  cases l with
  | none => cases r <;> exact h
  | some ls =>
      cases r with
      | none => exact h
      | some rs =>
          by_cases hEq : stackEquivalent ls rs = true
          · simpa [hEq, pure, Except.pure] using h
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
              MonadExceptOf.throw] at h
            cases h

private theorem option_mapM_ok_mono {α β ε : Type}
    {f g : α → Except ε β} {o : Option α} {res : Option β}
    (hMono : ∀ a b, f a = .ok b → g a = .ok b)
    (hOk : o.mapM f = .ok res) :
    o.mapM g = .ok res := by
  cases o with
  | none => exact hOk
  | some a =>
      simp only [Option.mapM, Functor.map, Except.map] at hOk ⊢
      cases hfa : f a with
      | error e => simp [hfa] at hOk
      | ok b =>
          rw [hMono a b hfa]
          simpa [hfa] using hOk

private def checkUnarySpec (context : CheckContext)
    (stack? : Option OperandStack) (input : ValueType) (result : AbiKind) :
    Except SymbolicError Flow := do
  let expected := match input with
    | .i32 => AbiKind.uint32 | .i64 => .uint64 | .f32 => .float32 | .f64 => .float
  let stack? ← stack?.mapM fun stack => do
    if stack.isEmpty then throw (.stackUnderflow context.function.name [expected])
    let remaining := stack.take (stack.length - 1)
    let some operand := stack.getLast? |
      throw (.stackUnderflow context.function.name [expected])
    unless operand.valueType == input do
      throw (.stackMismatch context.function.name [expected] [operand])
    return remaining ++ [result]
  return { fallthrough := stack? }

private theorem checkUnaryPhysical_ok_irrel
    {c1 c2 : CheckContext} {stack? : Option OperandStack}
    {input : ValueType} {result : AbiKind} {flow : Flow}
    (h : checkUnarySpec c1 stack? input result = .ok flow) :
    checkUnarySpec c2 stack? input result = .ok flow := by
  unfold checkUnarySpec at h ⊢
  cases stack? with
  | none => exact h
  | some s =>
      simp only [Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at h ⊢
      by_cases hE : s.isEmpty = true
      · simp [hE] at h
      · simp only [hE, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hL : s.getLast? with
        | none => simp [hL] at h
        | some op =>
            simp only [hL] at h ⊢
            by_cases hT : (op.valueType == input) = true
            · simpa [hT] using h
            · simp [hT] at h

private def checkBinarySpec (context : CheckContext)
    (stack? : Option OperandStack) (input : ValueType) (result : AbiKind) :
    Except SymbolicError Flow := do
  let expected := match input with
    | .i32 => AbiKind.uint32 | .i64 => .uint64 | .f32 => .float32 | .f64 => .float
  let stack? ← stack?.mapM fun stack => do
    if stack.length < 2 then
      throw (.stackUnderflow context.function.name [expected, expected])
    let remaining := stack.take (stack.length - 2)
    let operands := stack.drop (stack.length - 2)
    unless operands.all (·.valueType == input) do
      throw (.stackMismatch context.function.name [expected, expected] operands)
    return remaining ++ [result]
  return { fallthrough := stack? }

private theorem checkBinaryPhysical_ok_irrel
    {c1 c2 : CheckContext} {stack? : Option OperandStack}
    {input : ValueType} {result : AbiKind} {flow : Flow}
    (h : checkBinarySpec c1 stack? input result = .ok flow) :
    checkBinarySpec c2 stack? input result = .ok flow := by
  unfold checkBinarySpec at h ⊢
  cases stack? with
  | none => exact h
  | some s =>
      simp only [Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at h ⊢
      by_cases hL : s.length < 2
      · simp [hL] at h
      · simp only [hL, ↓reduceIte] at h ⊢
        by_cases hA : (s.drop (s.length - 2)).all (·.valueType == input) = true
        · simpa [hA] using h
        · simp [hA] at h

private def checkLoadSpec (context : CheckContext)
    (stack? : Option OperandStack) (result : AbiKind) :
    Except SymbolicError Flow := do
  unless context.module.memory.isSome do
    throw (.memoryInstructionWithoutMemory context.function.name)
  let stack? ← stack?.mapM fun stack => do
    if stack.isEmpty then throw (.stackUnderflow context.function.name [.uint32])
    let remaining := stack.take (stack.length - 1)
    let some address := stack.getLast? |
      throw (.stackUnderflow context.function.name [.uint32])
    unless address.valueType == .i32 do
      throw (.stackMismatch context.function.name [.uint32] [address])
    return remaining ++ [result]
  return { fallthrough := stack? }

private theorem checkLoadPhysical_ok_irrel
    {c1 c2 : CheckContext} {stack? : Option OperandStack}
    {result : AbiKind} {flow : Flow}
    (hMem : c1.module.memory.isSome = c2.module.memory.isSome)
    (h : checkLoadSpec c1 stack? result = .ok flow) :
    checkLoadSpec c2 stack? result = .ok flow := by
  unfold checkLoadSpec at h ⊢
  rw [← hMem]
  by_cases hM : c1.module.memory.isSome = true
  · simp only [hM, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
    cases stack? with
    | none => exact h
    | some s =>
        simp only [Option.mapM, Functor.map, Except.map,
          throw, throwThe, MonadExceptOf.throw] at h ⊢
        by_cases hE : s.isEmpty = true
        · simp [hE] at h
        · simp only [hE, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hL : s.getLast? with
          | none => simp [hL] at h
          | some addr =>
              simp only [hL] at h ⊢
              by_cases hT : (addr.valueType == .i32) = true
              · simpa [hT] using h
              · simp [hT] at h
  · simp only [hM, Bind.bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    cases h

private def checkStoreSpec (context : CheckContext)
    (stack? : Option OperandStack) (value : AbiKind) :
    Except SymbolicError Flow := do
  unless context.module.memory.isSome do
    throw (.memoryInstructionWithoutMemory context.function.name)
  let stack? ← stack?.mapM fun stack =>
    popKinds context.function.name stack [.uint32, value]
  return { fallthrough := stack? }

private theorem checkStorePhysical_ok_irrel
    {c1 c2 : CheckContext} {stack? : Option OperandStack}
    {value : AbiKind} {flow : Flow}
    (hMem : c1.module.memory.isSome = c2.module.memory.isSome)
    (h : checkStoreSpec c1 stack? value = .ok flow) :
    checkStoreSpec c2 stack? value = .ok flow := by
  unfold checkStoreSpec at h ⊢
  rw [← hMem]
  by_cases hM : c1.module.memory.isSome = true
  · simp only [hM, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
    cases hMap : stack?.mapM (fun stack => popKinds c1.function.name stack [.uint32, value]) with
    | error _ => simp [hMap] at h
    | ok res =>
        rw [option_mapM_ok_mono (fun _ _ hp => popKinds_ok_rename hp) hMap]
        simpa [hMap] using h
  · simp only [hM, Bind.bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    cases h

private structure ContextExtends (c1 c2 : CheckContext) : Prop where
  localsEq : ∀ x, c1.localKind? x = c2.localKind? x
  labelsEq : c1.labels = c2.labels
  resultsEq : c1.function.results = c2.function.results
  memoryEq : c1.module.memory.isSome = c2.module.memory.isSome
  globalsEq : c1.globalKinds = c2.globalKinds
  callsMono : ∀ t s, c1.callSignature? t = some s → c2.callSignature? t = some s

set_option maxHeartbeats 2000000 in
mutual

private theorem checkInstruction_mono
    {c1 c2 : CheckContext} (hExt : ContextExtends c1 c2)
    {stack? : Option OperandStack} {instr : Instruction} {flow : Flow}
    (hOk : checkInstruction c1 stack? instr = .ok flow) :
    checkInstruction c2 stack? instr = .ok flow := by
  match instr with
  | .i32Const kind _ =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      by_cases hT : (kind.valueType == .i32) = true <;> simp [hT] at hOk ⊢
      exact hOk
  | .i64Const kind _ =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      by_cases hT : (kind.valueType == .i64) = true <;> simp [hT] at hOk ⊢
      exact hOk
  | .f32Const _ => exact hOk
  | .f64Const _ => exact hOk
  | .localGet fvarId =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      rw [← hExt.localsEq fvarId]
      cases hK : c1.localKind? fvarId with
      | none => simp [hK, throw, throwThe, MonadExceptOf.throw] at hOk
      | some _ => simpa [hK] using hOk
  | .localGetObject fvarId =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      rw [← hExt.localsEq fvarId]
      cases hK : c1.localKind? fvarId with
      | none => simp [hK, throw, throwThe, MonadExceptOf.throw] at hOk
      | some k =>
          simp only [hK, Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (k == .tobject) = true <;> simp [hT] at hOk ⊢
          exact hOk
  | .localSet fvarId =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      rw [← hExt.localsEq fvarId]
      cases hK : c1.localKind? fvarId with
      | none => simp [hK, throw, throwThe, MonadExceptOf.throw] at hOk
      | some k =>
          simp only [hK, Bind.bind, Except.bind, pure, Except.pure] at hOk ⊢
          cases hM : stack?.mapM (fun s => popKinds c1.function.name s [k]) with
          | error _ => simp [hM] at hOk
          | ok res =>
              rw [option_mapM_ok_mono (fun _ _ hp => popKinds_ok_rename hp) hM]
              simpa [hM] using hOk
  | .globalGet idx kind =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      rw [← hExt.globalsEq]
      cases hG : c1.globalKinds[idx]? with
      | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at hOk
      | some exp =>
          simp only [hG, Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (kind == exp) = true <;> simp [hT] at hOk ⊢
          exact hOk
  | .globalSet idx kind =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      rw [← hExt.globalsEq]
      cases hG : c1.globalKinds[idx]? with
      | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at hOk
      | some exp =>
          simp only [hG, Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (kind == exp) = true
          · simp only [hT, ↓reduceIte] at hOk ⊢
            cases hM : stack?.mapM (fun s => popKinds c1.function.name s [kind]) with
            | error _ => simp [hM] at hOk
            | ok res =>
                rw [option_mapM_ok_mono (fun _ _ hp => popKinds_ok_rename hp) hM]
                simpa [hM] using hOk
          · simp [hT] at hOk
  | .call target =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      cases hS : c1.callSignature? target with
      | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at hOk
      | some sig =>
          rw [hExt.callsMono target sig hS]
          simp only [hS] at hOk ⊢
          cases stack? with
          | none => exact hOk
          | some s =>
              simp only [Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind,
                pure, Except.pure] at hOk ⊢
              cases hp : popKinds c1.function.name s sig.params.toList with
              | error _ => simp [hp] at hOk
              | ok rem =>
                  rw [popKinds_ok_rename hp]
                  simpa [hp] using hOk
  | .i32Eq =>
      cases stack? with
      | none => exact hOk
      | some s =>
          rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
          simp only [Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind,
            pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hL : s.length < 2
          · simp [hL] at hOk
          · simp only [hL, ↓reduceIte] at hOk ⊢
            cases h0 : (s.drop (s.length - 2))[0]? with
            | none => simp [h0] at hOk
            | some l =>
                simp only [h0] at hOk ⊢
                cases h1 : (s.drop (s.length - 2))[1]? with
                | none => simp [h1] at hOk
                | some r =>
                    simp only [h1] at hOk ⊢
                    by_cases hT : (l.valueType == .i32 && r.valueType == .i32 &&
                        l.refines r && r.refines l) = true
                    · simpa [hT] using hOk
                    · simp [hT] at hOk
  | .memorySize =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      rw [← hExt.memoryEq]
      by_cases hM : c1.module.memory.isSome = true <;> simp [hM] at hOk ⊢
      exact hOk
  | .memoryGrow =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      rw [← hExt.memoryEq]
      by_cases hM : c1.module.memory.isSome = true
      · simp only [hM, ↓reduceIte] at hOk ⊢
        cases stack? with
        | none => exact hOk
        | some s =>
            simp only [Option.mapM, Functor.map, Except.map] at hOk ⊢
            cases hp : popKinds c1.function.name s [AbiKind.uint32] with
            | error _ => simp [hp] at hOk
            | ok rem =>
                rw [popKinds_ok_rename hp]
                simpa [hp] using hOk
      · simp [hM] at hOk
  | .i32ReinterpretF32 result =>
      cases stack? with
      | none =>
          rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
          simp only [Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (result.valueType == .i32) = true <;> simp [hT] at hOk ⊢
          exact hOk
      | some s =>
          rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
          simp only [Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind,
            pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (result.valueType == .i32) = true
          · simp only [hT, ↓reduceIte] at hOk ⊢
            by_cases hE : s.isEmpty = true
            · simp [hE] at hOk
            · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
              cases hL : s.getLast? with
              | none => simp [hL] at hOk
              | some op =>
                  simp only [hL] at hOk ⊢
                  by_cases hO : (op.valueType == .f32) = true <;> simp [hO] at hOk ⊢
                  exact hOk
          · simp [hT] at hOk
  | .i64ReinterpretF64 result =>
      cases stack? with
      | none =>
          rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
          simp only [Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (result.valueType == .i64) = true <;> simp [hT] at hOk ⊢
          exact hOk
      | some s =>
          rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
          simp only [Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind,
            pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (result.valueType == .i64) = true
          · simp only [hT, ↓reduceIte] at hOk ⊢
            by_cases hE : s.isEmpty = true
            · simp [hE] at hOk
            · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
              cases hL : s.getLast? with
              | none => simp [hL] at hOk
              | some op =>
                  simp only [hL] at hOk ⊢
                  by_cases hO : (op.valueType == .f64) = true <;> simp [hO] at hOk ⊢
                  exact hOk
          · simp [hT] at hOk
  | .f32ReinterpretI32 result =>
      cases stack? with
      | none =>
          rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
          simp only [Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (result.valueType == .f32) = true <;> simp [hT] at hOk ⊢
          exact hOk
      | some s =>
          rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
          simp only [Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind,
            pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (result.valueType == .f32) = true
          · simp only [hT, ↓reduceIte] at hOk ⊢
            by_cases hE : s.isEmpty = true
            · simp [hE] at hOk
            · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
              cases hL : s.getLast? with
              | none => simp [hL] at hOk
              | some op =>
                  simp only [hL] at hOk ⊢
                  by_cases hO : (op.valueType == .i32) = true <;> simp [hO] at hOk ⊢
                  exact hOk
          · simp [hT] at hOk
  | .f64ReinterpretI64 result =>
      cases stack? with
      | none =>
          rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
          simp only [Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (result.valueType == .f64) = true <;> simp [hT] at hOk ⊢
          exact hOk
      | some s =>
          rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
          simp only [Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind,
            pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          by_cases hT : (result.valueType == .f64) = true
          · simp only [hT, ↓reduceIte] at hOk ⊢
            by_cases hE : s.isEmpty = true
            · simp [hE] at hOk
            · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
              cases hL : s.getLast? with
              | none => simp [hL] at hOk
              | some op =>
                  simp only [hL] at hOk ⊢
                  by_cases hO : (op.valueType == .i64) = true <;> simp [hO] at hOk ⊢
                  exact hOk
          · simp [hT] at hOk
  | .block label body =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      have hExt' : ContextExtends
          { c1 with labels := { fvarId := label, stack? } :: c1.labels }
          { c2 with labels := { fvarId := label, stack? } :: c2.labels } :=
        ⟨hExt.localsEq, by simp [hExt.labelsEq], hExt.resultsEq,
          hExt.memoryEq, hExt.globalsEq, hExt.callsMono⟩
      cases hB : checkInstructions
          { c1 with labels := { fvarId := label, stack? } :: c1.labels } stack? body with
      | error _ => simp [hB] at hOk
      | ok bFlow =>
          rw [checkInstructions_mono hExt' hB]
          simp only [hB] at hOk ⊢
          cases stack? with
          | none =>
              cases hBF : bFlow.fallthrough with
              | none => simp only [hBF] at hOk ⊢; exact hOk
              | some _ => simp only [hBF] at hOk; cases hOk
          | some exp =>
              cases hBF : bFlow.fallthrough with
              | none => simp only [hBF] at hOk ⊢; exact hOk
              | some act =>
                  simp only [hBF] at hOk ⊢
                  by_cases hEq : stackEquivalent act exp = true <;> simp [hEq] at hOk ⊢
                  exact hOk
  | .loop label body =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      have hExt' : ContextExtends
          { c1 with labels := { fvarId := label, stack? } :: c1.labels }
          { c2 with labels := { fvarId := label, stack? } :: c2.labels } :=
        ⟨hExt.localsEq, by simp [hExt.labelsEq], hExt.resultsEq,
          hExt.memoryEq, hExt.globalsEq, hExt.callsMono⟩
      cases hB : checkInstructions
          { c1 with labels := { fvarId := label, stack? } :: c1.labels } stack? body with
      | error _ => simp [hB] at hOk
      | ok bFlow =>
          rw [checkInstructions_mono hExt' hB]
          simp only [hB] at hOk ⊢
          cases stack? with
          | none =>
              cases hBF : bFlow.fallthrough with
              | none => simp only [hBF] at hOk ⊢; exact hOk
              | some _ => simp only [hBF] at hOk; cases hOk
          | some exp =>
              cases hBF : bFlow.fallthrough with
              | none => simp only [hBF] at hOk ⊢; exact hOk
              | some act =>
                  simp only [hBF] at hOk ⊢
                  by_cases hEq : stackEquivalent act exp = true <;> simp [hEq] at hOk ⊢
                  exact hOk
  | .ifElse thenBody elseBody =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      cases hIn : stack?.mapM (fun s => popKinds c1.function.name s [.uint32]) with
      | error _ => simp [hIn] at hOk
      | ok brIn =>
          rw [option_mapM_ok_mono (fun _ _ hp => popKinds_ok_rename hp) hIn]
          simp only [hIn] at hOk ⊢
          cases hT : checkInstructions c1 brIn thenBody with
          | error _ => simp [hT] at hOk
          | ok tFlow =>
              rw [checkInstructions_mono hExt hT]
              simp only [hT] at hOk ⊢
              cases hE : checkInstructions c1 brIn elseBody with
              | error _ => simp [hE] at hOk
              | ok eFlow =>
                  rw [checkInstructions_mono hExt hE]
                  simp only [hE] at hOk ⊢
                  cases hM : mergeFallthrough c1.function.name tFlow.fallthrough eFlow.fallthrough with
                  | error _ => simp [hM] at hOk
                  | ok mFall =>
                      rw [mergeFallthrough_ok_rename hM]
                      simp only [hM] at hOk ⊢
                      cases brIn with
                      | none =>
                          cases mFall with
                          | none => exact hOk
                          | some _ => cases hOk
                      | some exp =>
                          cases mFall with
                          | none => exact hOk
                          | some act =>
                              by_cases hEq : stackEquivalent act exp = true <;> simp [hEq] at hOk ⊢
                              exact hOk
  | .br label =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [CheckContext.findLabel?, hExt.labelsEq,
        Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      cases hL : c2.labels.find? (·.fvarId.name == label.name) with
      | none => simp [hL] at hOk
      | some tgt =>
          simp only [hL] at hOk ⊢
          cases stack? with
          | none => exact hOk
          | some act =>
              cases hTS : tgt.stack? with
              | none => simp only [hTS] at hOk; cases hOk
              | some exp =>
                  simp only [hTS] at hOk ⊢
                  by_cases hEq : stackEquivalent act exp = true <;> simp [hEq] at hOk ⊢
                  exact hOk
  | .ret =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [hExt.resultsEq, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      cases stack? with
      | none => exact hOk
      | some act =>
          by_cases hEq : stackMatches act c2.function.results.toList = true <;> simp [hEq] at hOk ⊢
          exact hOk
  | .unreachable => exact hOk
  | .i32Store8 v _ | .i32Store16 v _ | .i32Store v _ =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      by_cases hT : (v.valueType == .i32) = true
      · simp only [hT, ↓reduceIte] at hOk ⊢
        exact checkStorePhysical_ok_irrel hExt.memoryEq hOk
      · simp [hT] at hOk
  | .i64Store8 v _ | .i64Store16 v _ | .i64Store32 v _ | .i64Store v _ =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      by_cases hT : (v.valueType == .i64) = true
      · simp only [hT, ↓reduceIte] at hOk ⊢
        exact checkStorePhysical_ok_irrel hExt.memoryEq hOk
      · simp [hT] at hOk
  | .f32Store _ | .f64Store _ =>
      exact checkStorePhysical_ok_irrel hExt.memoryEq hOk
  | .i32Load r _ | .i32Load8S r _ | .i32Load8U r _ | .i32Load16S r _ | .i32Load16U r _ =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      by_cases hT : (r.valueType == .i32) = true
      · simp only [hT, ↓reduceIte] at hOk ⊢
        exact checkLoadPhysical_ok_irrel hExt.memoryEq hOk
      · simp [hT] at hOk
  | .i64Load r _ | .i64Load8S r _ | .i64Load8U r _ | .i64Load16S r _ | .i64Load16U r _
  | .i64Load32S r _ | .i64Load32U r _ =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      by_cases hT : (r.valueType == .i64) = true
      · simp only [hT, ↓reduceIte] at hOk ⊢
        exact checkLoadPhysical_ok_irrel hExt.memoryEq hOk
      · simp [hT] at hOk
  | .f32Load _ | .f64Load _ =>
      exact checkLoadPhysical_ok_irrel hExt.memoryEq hOk
  | .i32WrapI64 r | .i32Extend8S r | .i32Extend16S r
  | .i32TruncF32S r | .i32TruncF32U r | .i32TruncSatF32S r | .i32TruncSatF32U r
  | .i32TruncF64S r | .i32TruncF64U r | .i32TruncSatF64S r | .i32TruncSatF64U r =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      by_cases hT : (r.valueType == .i32) = true
      · simp only [hT, ↓reduceIte] at hOk ⊢
        exact checkUnaryPhysical_ok_irrel hOk
      · simp [hT] at hOk
  | .i64ExtendI32S r | .i64ExtendI32U r | .i64Extend8S r | .i64Extend16S r | .i64Extend32S r
  | .i64TruncF32S r | .i64TruncF32U r | .i64TruncSatF32S r | .i64TruncSatF32U r
  | .i64TruncF64S r | .i64TruncF64U r | .i64TruncSatF64S r | .i64TruncSatF64U r =>
      rw [checkInstruction_unfold] at hOk; rw [checkInstruction_unfold]; dsimp only at hOk ⊢
      simp only [Bind.bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      by_cases hT : (r.valueType == .i64) = true
      · simp only [hT, ↓reduceIte] at hOk ⊢
        exact checkUnaryPhysical_ok_irrel hOk
      · simp [hT] at hOk
  | .i32Eqz | .i32Clz | .i32Ctz | .i32Popcnt
  | .i64Eqz | .i64Clz | .i64Ctz | .i64Popcnt
  | .f32Abs | .f32Neg | .f32Ceil | .f32Floor | .f32Trunc | .f32Nearest | .f32Sqrt
  | .f64Abs | .f64Neg | .f64Ceil | .f64Floor | .f64Trunc | .f64Nearest | .f64Sqrt
  | .f32ConvertI32S | .f32ConvertI32U | .f32ConvertI64S | .f32ConvertI64U
  | .f64ConvertI32S | .f64ConvertI32U | .f64ConvertI64S | .f64ConvertI64U
  | .f32DemoteF64 | .f64PromoteF32 =>
      exact checkUnaryPhysical_ok_irrel hOk
  | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32GtU | .i32LeS | .i32LeU | .i32GeS | .i32GeU
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU
  | .i32And | .i32Or | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU | .i32Rotl | .i32Rotr
  | .i64Eq | .i64Ne | .i64LtS | .i64LtU | .i64GtS | .i64GtU | .i64LeS | .i64LeU | .i64GeS | .i64GeU
  | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU | .i64RemS | .i64RemU
  | .i64And | .i64Or | .i64Xor | .i64Shl | .i64ShrS | .i64ShrU | .i64Rotl | .i64Rotr
  | .f32Eq | .f32Ne | .f32Lt | .f32Gt | .f32Le | .f32Ge
  | .f32Add | .f32Sub | .f32Mul | .f32Div | .f32Min | .f32Max | .f32Copysign
  | .f64Eq | .f64Ne | .f64Lt | .f64Gt | .f64Le | .f64Ge
  | .f64Add | .f64Sub | .f64Mul | .f64Div | .f64Min | .f64Max | .f64Copysign =>
      exact checkBinaryPhysical_ok_irrel hOk
termination_by sizeOf instr
decreasing_by all_goals simp_wf; omega

private theorem checkInstructions_mono
    {c1 c2 : CheckContext} (hExt : ContextExtends c1 c2)
    {stack? : Option OperandStack} {instrs : List Instruction} {flow : Flow}
    (hOk : checkInstructions c1 stack? instrs = .ok flow) :
    checkInstructions c2 stack? instrs = .ok flow := by
  match instrs with
  | [] => exact hOk
  | i :: rest =>
      simp only [checkInstructions_cons, Bind.bind, Except.bind, pure, Except.pure] at hOk ⊢
      cases h1 : checkInstruction c1 stack? i with
      | error _ => simp [h1] at hOk
      | ok f1 =>
          rw [checkInstruction_mono hExt h1]
          simp only [h1] at hOk ⊢
          cases h2 : checkInstructions c1 f1.fallthrough rest with
          | error _ => simp [h2] at hOk
          | ok f2 =>
              rw [checkInstructions_mono hExt h2]
              simpa [h2] using hOk
termination_by sizeOf instrs
decreasing_by all_goals simp_wf; omega

end

private theorem validateFunction_of_contextExtends
    {m1 m2 : Fir.Wasm.Module} {f1 f2 : Fir.Wasm.Function}
    (hValid : validateFunction m1 f1 = .ok ())
    (hParams : f1.params = f2.params)
    (hResults : f1.results = f2.results)
    (hLocals : f1.locals = f2.locals)
    (hBody : f1.body = f2.body)
    (hMem : m1.memory.isSome = m2.memory.isSome)
    (hGlobals : m1.checkIndex.globalKinds = m2.checkIndex.globalKinds)
    (hCalls : ∀ t s, m1.checkIndex.callSignature? t = some s →
      m2.checkIndex.callSignature? t = some s) :
    validateFunction m2 f2 = .ok () := by
  have hUnfold : ∀ (m : Fir.Wasm.Module) (f : Fir.Wasm.Function),
      validateFunction m f = (do
        let locals := f.params ++ f.locals
        let fvarIds := locals.map (·.fst)
        if let some duplicate := firstDup' fvarIds then
          throw (.duplicateLocal f.name duplicate)
        let labels := collectLabels f.body
        if let some duplicate := firstDup' labels.toArray then
          throw (.duplicateLabel f.name duplicate)
        let context := validationContext m.checkIndex m f
        let flow ← checkInstructions context (some []) f.body
        if let some label := flow.branches.head? then
          throw (.escapingBranch f.name label)
        if let some actual := flow.fallthrough then
          let expected := f.results.toList
          unless stackMatches actual expected do
            throw (.stackMismatch f.name expected actual)) := fun _ _ => rfl
  rw [hUnfold] at hValid
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hValid
  cases hDupLoc : firstDup' ((f1.params ++ f1.locals).map (·.fst)) with
  | some _ => simp only [hDupLoc] at hValid; cases hValid
  | none =>
      simp only [hDupLoc] at hValid
      cases hDupLab : firstDup' (collectLabels f1.body).toArray with
      | some _ => simp only [hDupLab] at hValid; cases hValid
      | none =>
          simp only [hDupLab] at hValid
          cases hChk : checkInstructions (validationContext m1.checkIndex m1 f1) (some []) f1.body with
          | error _ => simp only [hChk] at hValid; cases hValid
          | ok flow =>
              simp only [hChk] at hValid
              cases hBr : flow.branches.head? with
              | some _ => simp only [hBr] at hValid; cases hValid
              | none =>
                  simp only [hBr] at hValid
                  have hLocNodup : ((f2.params ++ f2.locals).map (·.fst)).toList.Nodup := by
                    rw [← hParams, ← hLocals]
                    exact (firstDup'_none_iff_nodup _).mp hDupLoc
                  have hLabNodup : (collectLabels f2.body).Nodup := by
                    rw [← hBody]
                    exact (firstDup'_none_iff_nodup _).mp hDupLab
                  have hExt : ContextExtends
                      (validationContext m1.checkIndex m1 f1)
                      (validationContext m2.checkIndex m2 f2) := by
                    refine ⟨?_, rfl, hResults, hMem, hGlobals, hCalls⟩
                    intro x
                    simp only [validationContext, CheckContext.localKind?, hParams, hLocals]
                  have hChk2 : checkInstructions (validationContext m2.checkIndex m2 f2)
                      (some []) f2.body = .ok flow := by
                    rw [← hBody]
                    exact checkInstructions_mono hExt hChk
                  apply validateFunction_ok_of_nodup m2 f2 hLocNodup hLabNodup flow hChk2 hBr
                  intro actual hFall
                  rw [hFall] at hValid
                  rw [← hResults]
                  by_cases hM : stackMatches actual f1.results.toList = true
                  · exact hM
                  · simp [hM] at hValid

/-! ### 2D. Single-step and full `validateModule_of_route` -/

private theorem validateFunction_loadBody_ok
    {out : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {name evaluator : Name}
    {slot : Nat} {kind : AbiKind}
    (hParams : fn.params = #[])
    (hResults : fn.results = #[kind])
    (hFlag : out.checkIndex.globalKinds[2 * slot]? = some .uint32)
    (hVal : out.checkIndex.globalKinds[2 * slot + 1]? = some kind)
    (hEvalCall : out.checkIndex.callSignature? (.declaration evaluator) =
      some { params := #[], results := #[kind] })
    (hCacheCall : out.checkIndex.callSignature? (.runtime (.cacheSet name kind)) =
      some { params := #[kind], results := #[kind] }) :
    validateFunction out
      { fn with locals := #[], body := loadBody name slot kind evaluator } = .ok () := by
  let load : Fir.Wasm.Function :=
    { fn with locals := #[], body := loadBody name slot kind evaluator }
  have hLocNodup : ((load.params ++ load.locals).map (·.fst)).toList.Nodup := by
    simp [load, hParams]
  have hLabNodup : (collectLabels load.body).Nodup := by
    simp [load, loadBody, collectLabels_eq_flatMap, collectLabelsInstruction]
  have hRefl : kind.leanCompatible kind = true := by cases kind <;> rfl
  have hU32Refl : AbiKind.uint32.leanCompatible .uint32 = true := rfl
  have hI32Eq : (ValueType.i32 == ValueType.i32) = true := rfl
  have hChk : checkInstructions (validationContext out.checkIndex out load)
      (some []) load.body = .ok { fallthrough := none, branches := [] } := by
    simp [load, loadBody, checkInstructions_cons, checkInstructions_nil,
      checkInstruction_unfold, CheckContext.globalKinds, CheckContext.callSignature?,
      validationContext, hFlag, hVal, hEvalCall, hCacheCall,
      popKinds, stackMatches, stackEquivalent, mergeFallthrough, hResults,
      AbiKind.valueType, hRefl, hU32Refl, hI32Eq,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Functor.map, Except.map]
  exact validateFunction_ok_of_nodup out load hLocNodup hLabNodup
    { fallthrough := none, branches := [] } hChk rfl (fun _ h => by cases h)

private theorem runtimeOperationsValid_of_routeOneSpec
    {m out : Fir.Wasm.Module} {name evaluator : Name} {slot index : Nat} {kind : AbiKind}
    (hIdx : index < m.functions.size)
    (hOutFns : out.functions =
      (m.functions.setIfInBounds index
        { m.functions[index] with locals := #[], body := loadBody name slot kind evaluator }).push
        { m.functions[index] with name := evaluator })
    (hOutOps : out.runtimeOperations = m.runtimeOperations)
    (hOutInits : out.initializers = m.initializers)
    (hOpMem : RuntimeOp.cacheSet name kind ∈ m.runtimeOperations)
    (hCovM : runtimeOperationsValid m m.checkIndex.callSignature?
      m.runtimeOperations (collectRuntimeOps m.functions) = true)
    (hIdxCallMono : ∀ t s,
      m.checkIndex.callSignature? t = some s →
      out.checkIndex.callSignature? t = some s) :
    runtimeOperationsValid out out.checkIndex.callSignature?
      out.runtimeOperations (collectRuntimeOps out.functions) = true := by
  let fn := m.functions[index]'hIdx
  let load : Fir.Wasm.Function :=
    { fn with locals := #[], body := loadBody name slot kind evaluator }
  let eval : Fir.Wasm.Function := { fn with name := evaluator }
  rw [runtimeOperationsValid_iff] at hCovM ⊢
  rw [hOutOps]
  constructor
  · intro op hop
    rw [hOutFns, collectRuntimeOps_mem_iff] at hop
    obtain ⟨g, hg, hBodyOp⟩ := hop
    rcases Array.mem_push.mp hg with hSet | rfl
    · rcases Array.mem_or_eq_of_mem_setIfInBounds hSet with hOld | rfl
      · exact hCovM.1 op ((collectRuntimeOps_mem_iff m.functions op).mpr
          ⟨g, hOld, hBodyOp⟩)
      · have hEq : op = .cacheSet name kind :=
          (hasOpInInstrs_loadBody name slot kind evaluator op).mp hBodyOp
        subst hEq; exact hOpMem
    · exact hCovM.1 op ((collectRuntimeOps_mem_iff m.functions op).mpr
        ⟨fn, Array.getElem_mem hIdx, hBodyOp⟩)
  · intro op hop
    rcases hCovM.2 op hop with hOld | hDeclCache
    · left
      rw [collectRuntimeOps_mem_iff] at hOld
      rw [hOutFns, collectRuntimeOps_mem_iff]
      obtain ⟨g, hg, hBodyOp⟩ := hOld
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hg
      by_cases hji : j = index
      · subst hji
        exact ⟨eval, Array.mem_push_self, hBodyOp⟩
      · refine ⟨m.functions[j], ?_, hBodyOp⟩
        apply Array.mem_push_of_mem
        apply Array.mem_iff_getElem.mpr
        refine ⟨j, by simpa using hj, ?_⟩
        simp [Array.setIfInBounds, hIdx, Array.getElem_set, Ne.symm hji]
    · right
      cases op with
      | cacheSet n k =>
          simp only [isDeclaredInitializerCacheSet, Bool.and_eq_true, hOutInits] at hDeclCache ⊢
          refine ⟨hDeclCache.1, ?_⟩
          cases hSig : m.checkIndex.callSignature? (.declaration n) with
          | none => simp [hSig] at hDeclCache
          | some sig =>
              rw [hSig] at hDeclCache
              rw [hIdxCallMono (.declaration n) sig hSig]
              exact hDeclCache.2
      | _ => simp [isDeclaredInitializerCacheSet] at hDeclCache

private theorem validateModule_of_routeOneSpec
    {m out : Fir.Wasm.Module} {name : Name}
    (hValid : validateModule m = .ok ())
    (hStep : routeOneSpec m name = .ok out) :
    validateModule out = .ok () := by
  rcases routeOneSpec_cases hStep with rfl |
    ⟨slot, index, hSlot, hIdx, kind, hInitAt, hFnName, hFnRes, hOpMem, hOutEq⟩
  · exact hValid
  · subst hOutEq
    let fn := m.functions[index]'hIdx
    let evaluator := freshEvaluatorSpec m name
    let load : Fir.Wasm.Function :=
      { fn with locals := #[], body := loadBody name slot kind evaluator }
    let eval : Fir.Wasm.Function := { fn with name := evaluator }
    let fns' := (m.functions.setIfInBounds index load).push eval
    let out : Fir.Wasm.Module := { m with functions := fns' }
    have hShapeM : validateModuleShapeSpec m.checkIndex m = .ok () := by
      rw [← validateModuleShape_eq_spec]
      exact validateModuleShape_of_validateModule hValid
    have hLazyM : m.lazyCacheInitializersValid = true :=
      lazyCacheInitializersValid_of_validateModule hValid
    -- Extract facts from validateModuleShapeSpec m.checkIndex m = .ok ()
    unfold validateModuleShapeSpec at hShapeM
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hShapeM
    -- 1. functionNames Nodup
    cases hDupFn : firstDup' (m.functions.map (·.name)) with
    | some _ => simp [hDupFn] at hShapeM
    | none =>
      simp only [hDupFn] at hShapeM
      have hFnNamesNodup : (m.functions.map (·.name)).toList.Nodup :=
        (firstDup'_none_iff_nodup _).mp hDupFn
      -- 2. closureDispatch Nodup
      cases hDupCD : firstDup' m.closureDispatch with
      | some _ => simp [hDupCD] at hShapeM
      | none =>
        simp only [hDupCD] at hShapeM
        -- 3. closureDescriptors Nodup
        cases hDupCDesc : firstDup' m.closureDescriptors with
        | some _ => simp [hDupCDesc] at hShapeM
        | none =>
          simp only [hDupCDesc] at hShapeM
          -- 4. closure target/descriptor loop
          split at hShapeM
          · cases hShapeM
          · rename_i hClosureLoop
            -- 5. runtimeOperationsValid
            by_cases hCovM : runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) = true
            · simp only [hCovM, ↓reduceIte] at hShapeM
              -- 6. validateOperations
              split at hShapeM
              · cases hShapeM
              · rename_i hValOps
                -- 7. validateImportPrefix
                split at hShapeM
                · cases hShapeM
                · rename_i hValPref
                  -- 8. duplicateImportKey
                  by_cases hDupIK : (firstDup' (m.imports.map (·.key))).isSome = true
                  · simp [hDupIK] at hShapeM
                  · simp only [hDupIK, Bool.false_eq_true, ↓reduceIte] at hShapeM
                    -- 9. duplicateImportName
                    cases hDupIN : firstDup' (m.imports.map fun i => (i.moduleName, i.itemName)) with
                    | some _ => simp [hDupIN] at hShapeM
                    | none =>
                      simp only [hDupIN] at hShapeM
                      -- 10-12. duplicateDeclaration, duplicateExport, exports in functionNames, post-exports
                      have ⟨hDupDecl, hDeclNodup, hDupExp, hExpLoop, hPostExports⟩ :
                          firstDup' (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) = none ∧
                          (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)).toList.Nodup ∧
                          firstDup' m.exports = none ∧
                          (forIn m.exports () fun name _ =>
                            if (hashSetOfArray' (m.functions.map (fun (f : Fir.Wasm.Function) => f.name))).contains name = true then
                              Except.ok (ForInStep.yield ())
                            else Except.error (SymbolicError.unknownExport name)) = Except.ok () ∧
                          validateModulePostExports m.checkIndex m = Except.ok () := by
                        cases hDupDecl : firstDup' (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) with
                        | some _ => simp [hDupDecl] at hShapeM
                        | none =>
                          simp only [hDupDecl] at hShapeM
                          have hDeclNodup :
                              (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)).toList.Nodup :=
                            (firstDup'_none_iff_nodup _).mp hDupDecl
                          cases hDupExp : firstDup' m.exports with
                          | some _ => simp [hDupExp] at hShapeM
                          | none =>
                            simp only [hDupExp] at hShapeM
                            split at hShapeM
                            · cases hShapeM
                            · rename_i _ _ hLoop
                              exact ⟨rfl, hDeclNodup, rfl, hLoop, hShapeM⟩
                      -- Freshness of evaluator
                      have hFresh := freshEvaluatorSpec_not_used m name
                      have hFreshFn : evaluator ∉ m.functions.map (·.name) := fun h =>
                        hFresh (Array.mem_append_left _ h)
                      have hFreshExt : evaluator ∉ m.imports.filterMap (·.declaration?) := fun h =>
                        hFresh (Array.mem_append_right _ h)
                      -- Name map equation for fns'
                      have hSetNames : (m.functions.setIfInBounds index load).map (·.name) =
                          m.functions.map (·.name) := by
                        apply Array.ext
                        · simp
                        · intro j hj1 hj2
                          simp only [Array.getElem_map, Array.setIfInBounds, hIdx, ↓reduceDIte,
                            Array.getElem_set]
                          split
                          · rename_i hEq; subst hEq; rfl
                          · rfl
                      have hNames' : out.functions.map (·.name) =
                          (m.functions.map (·.name)).push evaluator := by
                        simp only [out, fns', Array.map_push, hSetNames]
                        rfl
                      have hFnNamesNodup' : (out.functions.map (·.name)).toList.Nodup := by
                        rw [hNames', Array.toList_push, List.nodup_append]
                        refine ⟨hFnNamesNodup, List.pairwise_singleton _ _, ?_⟩
                        intro a ha b hb hEq
                        simp only [List.mem_singleton] at hb
                        subst hb; subst hEq
                        exact hFreshFn (Array.mem_toList_iff.mp ha)
                      have hDupFn' : firstDup' (out.functions.map (·.name)) = none :=
                        (firstDup'_none_iff_nodup _).mpr hFnNamesNodup'
                      have hDeclNodup' :
                          (out.imports.filterMap (·.declaration?) ++
                            out.functions.map (·.name)).toList.Nodup := by
                        have hEq : out.imports.filterMap (·.declaration?) ++ out.functions.map (·.name) =
                            (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)).push evaluator := by
                          simp only [out, hNames', Array.append_push]
                        rw [hEq, Array.toList_push, List.nodup_append]
                        refine ⟨hDeclNodup, List.pairwise_singleton _ _, ?_⟩
                        intro a ha b hb hEq'
                        simp only [List.mem_singleton] at hb
                        subst hb; subst hEq'
                        have haArr : evaluator ∈ m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name) :=
                          Array.mem_toList_iff.mp ha
                        rcases Array.mem_append.mp haArr with h | h
                        · exact hFreshExt h
                        · exact hFreshFn h
                      have hDupDecl' :
                          firstDup' (out.imports.filterMap (·.declaration?) ++
                            out.functions.map (·.name)) = none :=
                        (firstDup'_none_iff_nodup _).mpr hDeclNodup'
                      -- callSignature? & checkIndex facts
                      have hSetSigMap :
                          (m.functions.setIfInBounds index load).toList.map
                            (fun f => (f.name, f.signature)) =
                          m.functions.toList.map (fun f => (f.name, f.signature)) := by
                        apply List.ext_getElem
                        · simp
                        · intro j hj1 hj2
                          simp only [List.getElem_map, Array.getElem_toList,
                            Array.setIfInBounds, hIdx, ↓reduceDIte, Array.getElem_set]
                          split
                          · rename_i hEq; subst hEq; rfl
                          · rfl
                      have hRuntimeCallsEq : out.checkIndex.runtimeCalls = m.checkIndex.runtimeCalls := rfl
                      have hDeclMapM : m.checkIndex.declarationCalls =
                          m.functions.toList.foldl
                            (fun calls f => insertDeclCall' calls f.name f.signature)
                            (m.imports.toList.foldl (fun calls imp =>
                              match imp.declaration? with
                              | some n => insertDeclCall' calls n imp.signature
                              | none => calls)
                              (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size))) := by
                        unfold Module.checkIndex
                        dsimp only
                        rw [← Array.foldl_toList, ← Array.foldl_toList]; rfl
                      have hDeclMapOut : out.checkIndex.declarationCalls =
                          out.functions.toList.foldl
                            (fun calls f => insertDeclCall' calls f.name f.signature)
                            (out.imports.toList.foldl (fun calls imp =>
                              match imp.declaration? with
                              | some n => insertDeclCall' calls n imp.signature
                              | none => calls)
                              (Std.HashMap.emptyWithCapacity (out.imports.size + out.functions.size))) := by
                        unfold Module.checkIndex
                        dsimp only
                        rw [← Array.foldl_toList, ← Array.foldl_toList]; rfl
                      have hDeclCallsBase : ∀ q,
                          out.checkIndex.callSignature? (.declaration q) =
                          if q = evaluator then some fn.signature
                          else m.checkIndex.callSignature? (.declaration q) := by
                        intro q
                        simp only [CheckIndex.callSignature?, hDeclMapOut, hDeclMapM]
                        have hList' : out.functions.toList =
                            (m.functions.setIfInBounds index load).toList ++ [eval] := by
                          simp [out, fns', Array.toList_push]
                        rw [hList', List.foldl_append, List.foldl_cons, List.foldl_nil]
                        rw [foldl_insertDeclCall_eq_of_map_eq hSetSigMap]
                        let base := m.functions.toList.foldl
                          (fun calls f => insertDeclCall' calls f.name f.signature)
                          (m.imports.toList.foldl (fun calls imp =>
                            match imp.declaration? with
                            | some n => insertDeclCall' calls n imp.signature
                            | none => calls)
                            (Std.HashMap.emptyWithCapacity (out.imports.size + out.functions.size)))
                        change (insertDeclCall' base evaluator fn.signature).get? q = _
                        have hNotInBase : base.contains evaluator = false := by
                          cases hC : base.contains evaluator with
                          | false => rfl
                          | true =>
                              exfalso
                              have h1 := (foldl_insertDeclCall_fns_contains _ _ evaluator).mp hC
                              rcases h1 with hImp | hFn
                              · have h2 := (foldl_insertDeclCall_imports_contains _ _ evaluator).mp hImp
                                rcases h2 with hEmp | hExt
                                · simp at hEmp
                                · exact hFreshExt (Array.mem_toList_iff.mp (by simpa [Array.toList_filterMap] using hExt))
                              · exact hFreshFn (Array.mem_toList_iff.mp (by simpa [Array.toList_map] using hFn))
                        unfold insertDeclCall'
                        rw [hNotInBase]
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        by_cases hq : q = evaluator
                        · subst hq; simp
                        · simp only [hq, ↓reduceIte, Std.HashMap.get?_insert,
                            beq_false_of_ne (Ne.symm hq)]
                          exact foldl_insertDeclCall_emptyCap_ext
                            m.imports.toList m.functions.toList
                            (out.imports.size + out.functions.size)
                            (m.imports.size + m.functions.size) q
                      have hIdxCallMono : ∀ t s,
                          m.checkIndex.callSignature? t = some s →
                          out.checkIndex.callSignature? t = some s := by
                        intro t s hts
                        cases t with
                        | runtime op =>
                            simpa [CheckIndex.callSignature?, hRuntimeCallsEq] using hts
                        | declaration q =>
                            rw [hDeclCallsBase q]
                            by_cases hE : q = evaluator
                            · subst hE
                              exfalso
                              have hC : m.checkIndex.declarationCalls.contains evaluator = true := by
                                rw [hashMap_contains_eq_isSome_get?]
                                change (m.checkIndex.callSignature? (.declaration evaluator)).isSome = true
                                rw [hts]; rfl
                              rw [hDeclMapM] at hC
                              have h1 := (foldl_insertDeclCall_fns_contains m.functions.toList _ evaluator).mp hC
                              rcases h1 with hImp | hFn
                              · have h2 := (foldl_insertDeclCall_imports_contains m.imports.toList _ evaluator).mp hImp
                                rcases h2 with hEmp | hExt
                                · simp at hEmp
                                · exact hFreshExt (Array.mem_toList_iff.mp (by simpa [Array.toList_filterMap] using hExt))
                              · exact hFreshFn (Array.mem_toList_iff.mp (by simpa [Array.toList_map] using hFn))
                            · simp only [hE, ↓reduceIte]
                              exact hts
                      have hEvalCallSig :
                          out.checkIndex.callSignature? (.declaration evaluator) = some fn.signature := by
                        rw [hDeclCallsBase evaluator]; simp
                      -- Runtime operations validity
                      have hCov' : runtimeOperationsValid out out.checkIndex.callSignature?
                          out.runtimeOperations (collectRuntimeOps out.functions) = true :=
                        runtimeOperationsValid_of_routeOneSpec hIdx rfl rfl rfl hOpMem hCovM hIdxCallMono
                      -- Public callSignature? agrees on every non-evaluator declaration
                      have hPubCallSig : ∀ d, d ≠ evaluator →
                          out.callSignature? (.declaration d) = m.callSignature? (.declaration d) := by
                        intro d hd
                        unfold Module.callSignature?
                        change (match m.imports.find? (·.declaration? == some d) with
                          | some imp => some imp.signature
                          | none => (fns'.find? (fun (f : Fir.Wasm.Function) => f.name == d)).map Function.signature) =
                          (match m.imports.find? (·.declaration? == some d) with
                          | some imp => some imp.signature
                          | none => (m.functions.find? (fun (f : Fir.Wasm.Function) => f.name == d)).map Function.signature)
                        cases m.imports.find? (·.declaration? == some d) with
                        | some _ => rfl
                        | none =>
                            exact array_find?_setIfInBounds_push_of_same_name (load := load) (eval := eval) hIdx rfl rfl hd
                      have hInitNotEval : ∀ d ∈ m.initializers, d ≠ evaluator := by
                        intro d hd hEq
                        subst hEq
                        simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at hLazyM
                        have hD := (Array.all_eq_true'.mp hLazyM.2) evaluator hd
                        unfold Module.callSignature? at hD
                        cases hI : m.imports.find? (·.declaration? == some evaluator) with
                        | some imp =>
                            have hP := (Array.find?_eq_some_iff_getElem.mp hI).1
                            exact hFreshExt (Array.mem_filterMap.mpr
                              ⟨imp, Array.mem_of_find?_eq_some hI, beq_iff_eq.mp hP⟩)
                        | none =>
                            cases hF : m.functions.find? (·.name == evaluator) with
                            | some g =>
                                have hP := (Array.find?_eq_some_iff_getElem.mp hF).1
                                exact hFreshFn (Array.mem_map.mpr
                                  ⟨g, Array.mem_of_find?_eq_some hF, beq_iff_eq.mp hP⟩)
                            | none => simp [hI, hF] at hD
                      have hCacheGlobalsEq : out.cacheGlobalKinds = m.cacheGlobalKinds := by
                        unfold Module.cacheGlobalKinds
                        rw [← Array.foldl_toList, ← Array.foldl_toList]
                        have go : ∀ (ns : List Name) (acc : Array AbiKind),
                            (∀ n ∈ ns, n ≠ evaluator) →
                            ns.foldl (fun kinds n =>
                              match out.callSignature? (.declaration n) with
                              | some sig => match sig.results[0]? with
                                | some r => (kinds.push .uint32).push r
                                | none => kinds
                              | none => kinds) acc =
                            ns.foldl (fun kinds n =>
                              match m.callSignature? (.declaration n) with
                              | some sig => match sig.results[0]? with
                                | some r => (kinds.push .uint32).push r
                                | none => kinds
                              | none => kinds) acc := by
                          intro ns
                          induction ns with
                          | nil => intro _ _; rfl
                          | cons n ns ih =>
                              intro acc hNe
                              simp only [List.foldl_cons,
                                hPubCallSig n (hNe n List.mem_cons_self)]
                              exact ih _ fun x hx => hNe x (List.mem_cons_of_mem _ hx)
                        exact go m.initializers.toList #[] fun n hn =>
                          hInitNotEval n (Array.mem_toList_iff.mp hn)
                      have hGlobalsEq : out.globalKinds = m.globalKinds := by
                        simp only [Module.globalKinds, hCacheGlobalsEq, out]
                      -- 1. Reconstruct validateModuleShape out = .ok ()
                      have hShapeOut : validateModuleShape out = .ok () := by
                        rw [validateModuleShape_eq_spec]
                        unfold validateModuleShapeSpec
                        simp only [Bind.bind, Except.bind, pure, Except.pure,
                          throw, throwThe, MonadExceptOf.throw]
                        have hExpLoop' : (forIn out.exports () fun n _ =>
                            if (hashSetOfArray' (out.functions.map (fun (f : Fir.Wasm.Function) => f.name))).contains n = true then
                              Except.ok (ForInStep.yield ())
                            else Except.error (SymbolicError.unknownExport n)) = Except.ok () := by
                          have go : ∀ (xs : List Name),
                              (forIn xs () fun n _ =>
                                if (hashSetOfArray' (m.functions.map (fun (f : Fir.Wasm.Function) => f.name))).contains n = true then
                                  Except.ok (ForInStep.yield ())
                                else Except.error (SymbolicError.unknownExport n)) = Except.ok () →
                              (forIn xs () fun n _ =>
                                if (hashSetOfArray' (out.functions.map (fun (f : Fir.Wasm.Function) => f.name))).contains n = true then
                                  Except.ok (ForInStep.yield ())
                                else Except.error (SymbolicError.unknownExport n)) = Except.ok () := by
                            intro xs
                            induction xs with
                            | nil => intro _; rfl
                            | cons n ns ih =>
                                intro hX
                                simp only [List.forIn_cons, Bind.bind, Except.bind] at hX ⊢
                                by_cases hC : (hashSetOfArray' (m.functions.map (·.name))).contains n = true
                                · have hMemOld : n ∈ m.functions.map (·.name) :=
                                    (hashSetOfArray'_contains_iff _ _).mp hC
                                  have hMemNew : n ∈ out.functions.map (·.name) := by
                                    rw [hNames']; exact Array.mem_push_of_mem _ hMemOld
                                  have hC' : (hashSetOfArray' (out.functions.map (·.name))).contains n = true :=
                                    (hashSetOfArray'_contains_iff _ _).mpr hMemNew
                                  simp only [hC, ↓reduceIte] at hX
                                  simp only [hC', ↓reduceIte]
                                  exact ih hX
                                · simp [hC] at hX
                          change (forIn m.exports () _) = Except.ok ()
                          rw [← Array.forIn_toList] at hExpLoop ⊢
                          exact go m.exports.toList hExpLoop
                        have hPostExports' : validateModulePostExports out.checkIndex out = .ok () :=
                          validateModulePostExports_mono rfl rfl rfl rfl rfl
                            (fun n s h => hIdxCallMono (.declaration n) s h) hPostExports
                        have hDupCD' : firstDup' out.closureDispatch = none := hDupCD
                        have hDupCDesc' : firstDup' out.closureDescriptors = none := hDupCDesc
                        have hValOps' : validateOperations out.runtimeOperations.toList 0 = Except.ok () := hValOps
                        have hValPref' : validateImportPrefix (out.runtimeOperations.mapIdx runtimeImport).toList
                            out.imports.toList 0 = Except.ok () := hValPref
                        have hDupIK' : (firstDup' (out.imports.map (·.key))).isSome = false :=
                          Bool.eq_false_iff.mpr hDupIK
                        have hDupIN' : firstDup' (out.imports.map fun i => (i.moduleName, i.itemName)) = none := hDupIN
                        have hDupExp' : firstDup' out.exports = none := hDupExp
                        simp only [hDupFn', hDupCD', hDupCDesc', hCov', ↓reduceIte,
                          hValOps', hValPref', hDupIK', Bool.false_eq_true, hDupIN', hDupDecl',
                          hDupExp', hExpLoop', hPostExports']
                        dsimp only [out]
                        rw [hClosureLoop]
                      -- 2. Reconstruct out.lazyCacheInitializersValid = true
                      have hLazyOut : out.lazyCacheInitializersValid = true := by
                        simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true,
                          Array.all_eq_true'] at hLazyM ⊢
                        refine ⟨hLazyM.1, fun init hInit => ?_⟩
                        rw [hPubCallSig init (hInitNotEval init hInit)]
                        exact hLazyM.2 init hInit
                      -- 3. Reconstruct validateFunction out f = .ok () for all f ∈ out.functions
                      have hFnsOut : ∀ f ∈ out.functions, validateFunction out f = .ok () := by
                        intro f hf
                        rcases Array.mem_push.mp hf with hSet | rfl
                        · rcases Array.mem_or_eq_of_mem_setIfInBounds hSet with hOld | rfl
                          · -- Case A: unchanged function
                            have hValOld := validateFunction_ok_of_validateModule m f hValid
                              (Array.mem_toList_iff.mpr hOld)
                            exact validateFunction_of_contextExtends hValOld rfl rfl rfl rfl
                              rfl hGlobalsEq.symm hIdxCallMono
                          · -- Case C: loadBody function
                            have hFnMem : fn ∈ m.functions := Array.getElem_mem hIdx
                            have hNoExt : m.imports.find? (·.declaration? == some name) = none := by
                              cases hI : m.imports.find? (·.declaration? == some name) with
                              | none => rfl
                              | some imp =>
                                  exfalso
                                  have hP := (Array.find?_eq_some_iff_getElem.mp hI).1
                                  have hInExt : name ∈ (m.imports.filterMap (·.declaration?)).toList := by
                                    apply Array.mem_toList_iff.mpr
                                    exact Array.mem_filterMap.mpr
                                      ⟨imp, Array.mem_of_find?_eq_some hI, beq_iff_eq.mp hP⟩
                                  have hInFn : name ∈ (m.functions.map (·.name)).toList := by
                                    apply Array.mem_toList_iff.mpr
                                    exact Array.mem_map.mpr ⟨fn, hFnMem, hFnName⟩
                                  have hDisj := (List.nodup_append.mp (by
                                    rw [← Array.toList_append]; exact hDeclNodup)).2.2
                                  exact hDisj name hInExt name hInFn rfl
                            have hFnFind : m.functions.find? (·.name == name) = some fn := by
                              apply Array.find?_eq_some_iff_getElem.mpr
                              refine ⟨by simp [fn, hFnName], index, hIdx, rfl, ?_⟩
                              intro j hj
                              simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
                              intro hJ
                              have hEqN : m.functions[j].name = fn.name :=
                                hJ.trans hFnName.symm
                              have hIdxEq := List.nodup_iff_eq_of_getElem_eq.mp hFnNamesNodup
                                (i := j) (j := index) (by simpa using Nat.lt_trans hj hIdx)
                                (by simpa using hIdx) (by simpa using hEqN)
                              omega
                            have hPubFn : m.callSignature? (.declaration name) = some fn.signature := by
                              unfold Module.callSignature?
                              simp [hNoExt, hFnFind]
                            have hFnParams : fn.params = #[] := by
                              simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true,
                                Array.all_eq_true'] at hLazyM
                              have hInitValid := hLazyM.2 name
                                (hInitAt ▸ Array.getElem_mem hSlot)
                              rw [hPubFn] at hInitValid
                              simp only [Bool.and_eq_true, Function.signature] at hInitValid
                              have hMapEmpty := Array.isEmpty_iff.mp hInitValid.1
                              have hSz : fn.params.size = 0 := by
                                have h1 : (fn.params.map (·.snd)).size = fn.params.size := by simp
                                rw [← h1, hMapEmpty]; rfl
                              exact Array.isEmpty_iff.mp (Array.isEmpty_iff_size_eq_zero.mpr hSz)
                            have hFnRes' : fn.results = #[kind] := hFnRes
                            have hSlotSig :
                                (m.callSignature? (.declaration (m.initializers[slot]'hSlot))).bind
                                  (·.results[0]?) = some kind := by
                              rw [hInitAt, hPubFn]
                              simp [Function.signature, hFnRes']
                            have ⟨hGFlag, hGVal⟩ := cacheGlobalKinds_getElem?_of_valid hValid hSlot hSlotSig
                            have hFlagOut : out.checkIndex.globalKinds[2 * slot]? = some .uint32 := by
                              change out.globalKinds[2 * slot]? = some .uint32
                              rw [hGlobalsEq, Module.globalKinds, Array.getElem?_append]
                              have hLt : 2 * slot < m.cacheGlobalKinds.size := by
                                cases hE : m.cacheGlobalKinds[2 * slot]? with
                                | none => rw [hE] at hGFlag; cases hGFlag
                                | some _ => exact (Array.getElem?_eq_some_iff.mp hE).1
                              simp only [hLt, ↓reduceIte]; exact hGFlag
                            have hValOut : out.checkIndex.globalKinds[2 * slot + 1]? = some kind := by
                              change out.globalKinds[2 * slot + 1]? = some kind
                              rw [hGlobalsEq, Module.globalKinds, Array.getElem?_append]
                              have hLt : 2 * slot + 1 < m.cacheGlobalKinds.size := by
                                cases hE : m.cacheGlobalKinds[2 * slot + 1]? with
                                | none => rw [hE] at hGVal; cases hGVal
                                | some _ => exact (Array.getElem?_eq_some_iff.mp hE).1
                              simp only [hLt, ↓reduceIte]; exact hGVal
                            have hEvalSig' : out.checkIndex.callSignature? (.declaration evaluator) =
                                some { params := #[], results := #[kind] } := by
                              rw [hEvalCallSig]; simp [Function.signature, hFnParams, hFnRes']
                            have hCacheSig' :
                                out.checkIndex.callSignature? (.runtime (.cacheSet name kind)) =
                                  some { params := #[kind], results := #[kind] } := by
                              obtain ⟨oi, hoi, hOpAt⟩ := Array.mem_iff_getElem.mp hOpMem
                              have hExpMem : runtimeImport oi (.cacheSet name kind) ∈
                                  (m.runtimeOperations.mapIdx runtimeImport).toList := by
                                apply Array.mem_toList_iff.mpr
                                apply Array.mem_iff_getElem.mpr
                                exact ⟨oi, by simpa using hoi, by simp [hOpAt]⟩
                              obtain ⟨imp, hImpMem, hImpKeyBeq⟩ :=
                                runtimeImport_present_of_validateImportPrefix hValPref hExpMem
                              have hImpOp : imp.operation? = some (.cacheSet name kind) := by
                                unfold Import.operation?
                                rw [importKey_beq_runtime_cacheSet hImpKeyBeq]
                              have hInSet : out.checkIndex.runtimeCalls.contains (.cacheSet name kind) = true := by
                                rw [hRuntimeCallsEq]
                                unfold Module.checkIndex
                                rw [← Array.foldl_toList]
                                exact foldRuntimeIndex m.imports.toList _ (.cacheSet name kind)
                                  (Or.inr ⟨imp, hImpMem, hImpOp⟩)
                              simp only [CheckIndex.callSignature?, hInSet, ↓reduceIte]
                              rfl
                            exact validateFunction_loadBody_ok hFnParams hFnRes
                              hFlagOut hValOut hEvalSig' hCacheSig'
                        · -- Case B: moved evaluator function
                          have hValOld := validateFunction_ok_of_validateModule m fn hValid
                            (Array.mem_toList_iff.mpr (Array.getElem_mem hIdx))
                          exact validateFunction_of_contextExtends hValOld rfl rfl rfl rfl
                            rfl hGlobalsEq.symm hIdxCallMono
                      exact validateModule_ok_of_parts hShapeOut hLazyOut hFnsOut
            · simp [hCovM] at hShapeM

/-- **General validation preservation for `CachedExport.route`:**
routing any export list on any symbolically valid Wasm module produces a
symbolically valid Wasm module. -/
theorem validateModule_of_route
    {m routed : Fir.Wasm.Module} {entries : Array Name}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hRoute : Fir.Wasm.Emit.CachedExport.route m entries = .ok routed) :
    Fir.Wasm.validateModule routed = .ok () := by
  rw [route_eq_spec] at hRoute
  unfold routeSpec at hRoute
  rw [← Array.foldlM_toList] at hRoute
  have go : ∀ (ns : List Name) (cur out : Fir.Wasm.Module),
      validateModule cur = .ok () →
      ns.foldlM routeOneSpec cur = .ok out →
      validateModule out = .ok () := by
    intro ns
    induction ns with
    | nil =>
        intro cur out hV hR
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hR
        exact hR ▸ hV
    | cons n rest ih =>
        intro cur out hV hR
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hR
        cases hStep : routeOneSpec cur n with
        | error _ => simp [hStep] at hR
        | ok mid =>
            simp only [hStep] at hR
            exact ih mid out (validateModule_of_routeOneSpec hV hStep) hR
  exact go entries.toList m routed hValid hRoute

/-- `CachedExport.route` preserves imports, exports, initializers,
runtime operations, and every original function's name, parameters, and results
at its original index (never shrinking the function table). -/
theorem route_preserves_metadata
    {m routed : Fir.Wasm.Module} {entries : Array Name}
    (hRoute : Fir.Wasm.Emit.CachedExport.route m entries = .ok routed) :
    routed.imports = m.imports ∧
    routed.exports = m.exports ∧
    routed.initializers = m.initializers ∧
    routed.runtimeOperations = m.runtimeOperations ∧
    m.functions.size ≤ routed.functions.size ∧
    ∀ (i : Nat) (hi : i < m.functions.size),
      ∃ (hi' : i < routed.functions.size),
        (routed.functions[i]'hi').name = (m.functions[i]'hi).name ∧
        (routed.functions[i]'hi').params = (m.functions[i]'hi).params ∧
        (routed.functions[i]'hi').results = (m.functions[i]'hi).results := by
  rw [route_eq_spec] at hRoute
  unfold routeSpec at hRoute
  rw [← Array.foldlM_toList] at hRoute
  have stepMeta : ∀ (cur next : Fir.Wasm.Module) (n : Name),
      routeOneSpec cur n = .ok next →
      next.imports = cur.imports ∧
      next.exports = cur.exports ∧
      next.initializers = cur.initializers ∧
      next.runtimeOperations = cur.runtimeOperations ∧
      cur.functions.size ≤ next.functions.size ∧
      ∀ (i : Nat) (hi : i < cur.functions.size),
        ∃ (hi' : i < next.functions.size),
          (next.functions[i]'hi').name = (cur.functions[i]'hi).name ∧
          (next.functions[i]'hi').params = (cur.functions[i]'hi).params ∧
          (next.functions[i]'hi').results = (cur.functions[i]'hi).results := by
    intro cur next n hS
    rcases routeOneSpec_cases hS with rfl |
      ⟨slot, index, _, hIdx, kind, _, _, _, _, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun i hi => ⟨hi, rfl, rfl, rfl⟩⟩
    · refine ⟨rfl, rfl, rfl, rfl, by simp, fun i hi => ?_⟩
      refine ⟨by simp; omega, ?_, ?_, ?_⟩ <;>
        (simp only [Array.getElem_push, Array.size_setIfInBounds, hi, ↓reduceDIte,
          Array.getElem_setIfInBounds];
         split
         · rename_i hE; subst hE; rfl
         · rfl)
  have go : ∀ (ns : List Name) (cur out : Fir.Wasm.Module),
      ns.foldlM routeOneSpec cur = .ok out →
      out.imports = cur.imports ∧
      out.exports = cur.exports ∧
      out.initializers = cur.initializers ∧
      out.runtimeOperations = cur.runtimeOperations ∧
      cur.functions.size ≤ out.functions.size ∧
      ∀ (i : Nat) (hi : i < cur.functions.size),
        ∃ (hi' : i < out.functions.size),
          (out.functions[i]'hi').name = (cur.functions[i]'hi).name ∧
          (out.functions[i]'hi').params = (cur.functions[i]'hi).params ∧
          (out.functions[i]'hi').results = (cur.functions[i]'hi).results := by
    intro ns
    induction ns with
    | nil =>
        intro cur out hR
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hR
        subst hR
        exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun i hi => ⟨hi, rfl, rfl, rfl⟩⟩
    | cons n rest ih =>
        intro cur out hR
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hR
        cases hS : routeOneSpec cur n with
        | error _ => simp [hS] at hR
        | ok mid =>
            simp only [hS] at hR
            have ⟨hi1, he1, hin1, ho1, hsz1, hf1⟩ := stepMeta cur mid n hS
            have ⟨hi2, he2, hin2, ho2, hsz2, hf2⟩ := ih mid out hR
            refine ⟨hi2.trans hi1, he2.trans he1, hin2.trans hin1, ho2.trans ho1,
              Nat.le_trans hsz1 hsz2, fun i hi => ?_⟩
            obtain ⟨hiM, hn1, hp1, hr1⟩ := hf1 i hi
            obtain ⟨hiO, hn2, hp2, hr2⟩ := hf2 i hiM
            exact ⟨hiO, hn2.trans hn1, hp2.trans hp1, hr2.trans hr1⟩
  exact go entries.toList m routed hRoute

/-! ## Section 3: Every Lowered Initializer Has Its `.cacheSet` Operation -/

/-- Every initializer that is a defined function in `m` has a singleton result
and a matching `.cacheSet` runtime operation registered in `m.runtimeOperations`. -/
def AllInitializersHaveCacheGuard (m : Fir.Wasm.Module) : Prop :=
  ∀ name ∈ m.initializers,
    ∀ fn ∈ m.functions, fn.name = name →
      ∃ kind, fn.results = #[kind] ∧
        RuntimeOp.cacheSet name kind ∈ m.runtimeOperations

private theorem initializer_in_used_of_valid
    {m : Fir.Wasm.Module} (hValid : validateModule m = .ok ())
    {name : Name} (hInit : name ∈ m.initializers) :
    name ∈ m.functions.map (·.name) ++ m.imports.filterMap (·.declaration?) := by
  have hLazy := lazyCacheInitializersValid_of_validateModule hValid
  simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true, Array.all_eq_true'] at hLazy
  have hD := hLazy.2 name hInit
  unfold Module.callSignature? at hD
  cases hI : m.imports.find? (·.declaration? == some name) with
  | some imp =>
      have hP := (Array.find?_eq_some_iff_getElem.mp hI).1
      exact Array.mem_append_right _ (Array.mem_filterMap.mpr
        ⟨imp, Array.mem_of_find?_eq_some hI, beq_iff_eq.mp hP⟩)
  | none =>
      cases hF : m.functions.find? (·.name == name) with
      | some g =>
          have hP := (Array.find?_eq_some_iff_getElem.mp hF).1
          exact Array.mem_append_left _ (Array.mem_map.mpr
            ⟨g, Array.mem_of_find?_eq_some hF, beq_iff_eq.mp hP⟩)
      | none => simp [hI, hF] at hD

private theorem routeOneSpec_ok_and_preserves_guard
    {m : Fir.Wasm.Module} {name : Name}
    (hValid : validateModule m = .ok ())
    (hGuard : AllInitializersHaveCacheGuard m) :
    ∃ out, routeOneSpec m name = .ok out ∧
      validateModule out = .ok () ∧
      AllInitializersHaveCacheGuard out := by
  have hEx : ∃ out, routeOneSpec m name = .ok out := by
    unfold routeOneSpec
    cases hS : m.initializers.findIdx? (· == name) with
    | none => exact ⟨m, by simp [pure, Except.pure]⟩
    | some slot =>
        obtain ⟨hSlot, hSName, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hS
        have hNameInit : name ∈ m.initializers :=
          (beq_iff_eq.mp hSName) ▸ Array.getElem_mem hSlot
        cases hF : m.functions.findIdx? (·.name == name) with
        | none => exact ⟨m, by simp [pure, Except.pure]⟩
        | some index =>
            obtain ⟨hIdx, hFName, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hF
            have hBang : m.functions[index]! = m.functions[index]'hIdx :=
              Option.some.inj ((Array.getElem?_eq_some_getElem! m.functions index hIdx).symm.trans
                (Array.getElem?_eq_some_getElem m.functions index hIdx))
            have hFnName : (m.functions[index]'hIdx).name = name := beq_iff_eq.mp hFName
            obtain ⟨kind, hRes, hOpMem⟩ :=
              hGuard name hNameInit (m.functions[index]'hIdx) (Array.getElem_mem hIdx) hFnName
            have hSing : singletonResultSpec (m.functions[index]'hIdx).results = some kind := by
              rw [hRes]; rfl
            have hOpCont : m.runtimeOperations.contains (.cacheSet name kind) = true :=
              Array.contains_eq_true_of_mem hOpMem
            simp only [hBang, hSing, hOpCont, ↓reduceIte, pure, Except.pure]
            split
            · split
              · exact ⟨m, rfl⟩
              · exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩
  obtain ⟨out, hStep⟩ := hEx
  refine ⟨out, hStep, validateModule_of_routeOneSpec hValid hStep, ?_⟩
  rcases routeOneSpec_cases hStep with rfl |
    ⟨slot, index, _, hIdx, kind, _, _, _, _, hOutEq⟩
  · exact hGuard
  · subst hOutEq
    intro tgt hTgt fn hFn hFnEq
    rcases Array.mem_push.mp hFn with hSet | rfl
    · rcases Array.mem_or_eq_of_mem_setIfInBounds hSet with hOld | rfl
      · exact hGuard tgt hTgt fn hOld hFnEq
      · exact hGuard tgt hTgt (m.functions[index]'hIdx) (Array.getElem_mem hIdx) hFnEq
    · exfalso
      have hEvEq : freshEvaluatorSpec m name = tgt := hFnEq
      exact freshEvaluatorSpec_not_used m name (hEvEq ▸ initializer_in_used_of_valid hValid hTgt)

/-- Routing any export list succeeds and preserves symbolic validation on any
validated module satisfying `AllInitializersHaveCacheGuard`. -/
theorem route_ok_of_valid_and_guard
    {m : Fir.Wasm.Module} {entries : Array Name}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hGuard : AllInitializersHaveCacheGuard m) :
    ∃ routed,
      Fir.Wasm.Emit.CachedExport.route m entries = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () := by
  rw [route_eq_spec]
  unfold routeSpec
  rw [← Array.foldlM_toList]
  have go : ∀ (ns : List Name) (cur : Fir.Wasm.Module),
      validateModule cur = .ok () →
      AllInitializersHaveCacheGuard cur →
      ∃ out, ns.foldlM routeOneSpec cur = .ok out ∧ validateModule out = .ok () := by
    intro ns
    induction ns with
    | nil =>
        intro cur hV _
        exact ⟨cur, rfl, hV⟩
    | cons n rest ih =>
        intro cur hV hG
        obtain ⟨mid, hStep, hVM, hGM⟩ := routeOneSpec_ok_and_preserves_guard (name := n) hV hG
        obtain ⟨out, hRest, hVO⟩ := ih mid hVM hGM
        refine ⟨out, ?_, hVO⟩
        simp only [List.foldlM_cons, Bind.bind, Except.bind, hStep]
        exact hRest
  exact go entries.toList m hValid hGuard

/-! ### Linking `cachedDeclarationNames` to `.cacheSet` emission in `Fir.Wasm.lower` -/

private theorem addUniqueName_mem_iff (names : Array Name) (x q : Name) :
    q ∈ addUniqueName names x ↔ q ∈ names ∨ q = x := by
  unfold addUniqueName
  by_cases hC : names.contains x = true
  · simp only [hC, ↓reduceIte]
    have hIn : x ∈ names := Array.mem_of_contains_eq_true hC
    exact ⟨fun h => Or.inl h, fun h => by rcases h with h | rfl; exact h; exact hIn⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, Array.mem_push]

private theorem collectCachedCallsCode_mem_iff
    (code : LCNF.Code .impure) (acc : Array Name) (q : Name) :
    q ∈ collectCachedCallsCode acc code ↔ q ∈ acc ∨ HasNullaryFap q code := by
  match code with
  | .let decl cont =>
      simp only [collectCachedCallsCode, HasNullaryFap]
      cases hV : decl.value with
      | fap name args =>
          by_cases hE : args.isEmpty = true
          · have hEmpty : args = #[] := Array.isEmpty_iff.mp hE
            subst hEmpty
            simp only [hE, ↓reduceIte]
            rw [collectCachedCallsCode_mem_iff cont (addUniqueName acc name) q, addUniqueName_mem_iff]
            constructor
            · rintro ((h | rfl) | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨#[], rfl, rfl⟩)
              · exact Or.inr (Or.inr h)
            · rintro (h | ⟨args', hEq, _⟩ | h)
              · exact Or.inl (Or.inl h)
              · cases hEq; exact Or.inl (Or.inr rfl)
              · exact Or.inr h
          · simp only [hE, Bool.false_eq_true, ↓reduceIte]
            rw [collectCachedCallsCode_mem_iff cont acc q]
            constructor
            · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
            · rintro (h | ⟨args', hEq, hAEmpty⟩ | h)
              · exact Or.inl h
              · cases hEq; exact False.elim (hE hAEmpty)
              · exact Or.inr h
      | _ =>
          rw [collectCachedCallsCode_mem_iff cont acc q]
          simp
  | .fun _ _ h => nomatch h
  | .jp decl cont =>
      simp only [collectCachedCallsCode, HasNullaryFap]
      rw [collectCachedCallsCode_mem_iff cont _ q, collectCachedCallsCode_mem_iff decl.value acc q]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
             fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
  | .cases cases =>
      simp only [collectCachedCallsCode, HasNullaryFap]
      have goAlts : ∀ (alts : List (LCNF.Alt .impure)) (a : Array Name),
          (∀ alt ∈ alts, ∀ s, q ∈ collectCachedCallsAlt s alt ↔
            q ∈ s ∨ HasNullaryFap q alt.getCode) →
          (q ∈ alts.foldl collectCachedCallsAlt a ↔
            q ∈ a ∨ HasNullaryFapAlts q alts) := by
        intro alts
        induction alts with
        | nil => intro a _; simp [HasNullaryFapAlts]
        | cons alt rest ih =>
            intro a hStep
            rw [List.foldl_cons]
            have hHasCons : HasNullaryFapAlts q (alt :: rest) ↔
                HasNullaryFap q alt.getCode ∨ HasNullaryFapAlts q rest := by
              cases alt with
              | alt _ _ _ h => nomatch h
              | ctorAlt _ _ => simp [HasNullaryFapAlts, Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
              | default _ => simp [HasNullaryFapAlts, Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
            rw [hHasCons, ih _ (fun x hx => hStep x (List.mem_cons_of_mem _ hx)),
              hStep alt List.mem_cons_self a]
            exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
                   fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
      have hFoldEq : cases.alts.attach.foldl (fun a alt => collectCachedCallsAlt a alt.val) acc =
          cases.alts.toList.foldl collectCachedCallsAlt acc := by
        rw [← Array.foldl_toList, Array.toList_attach]
        have hGen : ∀ (P : LCNF.Alt .impure → Prop) (xs : List (LCNF.Alt .impure))
            (hP : ∀ x ∈ xs, P x) (a : Array Name),
            (xs.attachWith P hP).foldl (fun s alt => collectCachedCallsAlt s alt.val) a =
            xs.foldl collectCachedCallsAlt a := by
          intro P xs
          induction xs with
          | nil => intro _ _; rfl
          | cons x xs ih =>
              intro hP a
              simp only [List.attachWith_cons, List.foldl_cons]
              exact ih (fun y hy => hP y (List.mem_cons_of_mem _ hy)) (collectCachedCallsAlt a x)
        exact hGen (fun x => x ∈ cases.alts) cases.alts.toList _ acc
      rw [hFoldEq]
      apply goAlts
      intro alt hAlt s
      cases hAltEq : alt with
      | alt _ _ _ h => nomatch h
      | ctorAlt info body hP =>
          simp only [collectCachedCallsAlt, Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
          exact collectCachedCallsCode_mem_iff body s q
      | default body =>
          simp only [collectCachedCallsAlt, Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
          exact collectCachedCallsCode_mem_iff body s q
  | .oset _ _ _ cont | .uset _ _ _ cont | .sset _ _ _ _ _ cont
  | .setTag _ _ cont | .inc _ _ _ _ cont | .dec _ _ _ _ _ cont | .del _ cont =>
      simp only [collectCachedCallsCode, HasNullaryFap]
      exact collectCachedCallsCode_mem_iff cont acc q
  | .jmp .. | .return .. | .unreach .. =>
      simp only [collectCachedCallsCode, HasNullaryFap, or_false]
termination_by sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · cases decl; simp_wf; simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]; omega
  · have h1 := List.sizeOf_lt_of_mem hAlt
    rcases cases with ⟨tN, rT, dc, ⟨xs⟩⟩
    simp only [Fir.LeanIR.CoreBodies.cases_alts_mk, hAltEq] at h1
    have h2 : sizeOf body < sizeOf (LCNF.Alt.ctorAlt info body hP) := by simp; omega
    have h3 : sizeOf xs < sizeOf (LCNF.Cases.mk tN rT dc { toList := xs }) := by simp; omega
    omega
  · have h1 := List.sizeOf_lt_of_mem hAlt
    rcases cases with ⟨tN, rT, dc, ⟨xs⟩⟩
    simp only [Fir.LeanIR.CoreBodies.cases_alts_mk, hAltEq] at h1
    have h2 : sizeOf body < sizeOf (LCNF.Alt.default body) := by simp
    have h3 : sizeOf xs < sizeOf (LCNF.Cases.mk tN rT dc { toList := xs }) := by simp; omega
    omega

private theorem cachedDeclarationNames_mem_iff (program : ImpureProgram) (q : Name) :
    q ∈ cachedDeclarationNames program ↔
      (∃ d ∈ program.decls, ∃ code, d.value = .code code ∧ HasNullaryFap q code) ∨
      (∃ d ∈ program.decls, isCachedConstantDecl d = true ∧ d.name = q) := by
  have go : ∀ (ds : List (LCNF.Decl .impure)) (acc : Array Name),
      q ∈ ds.foldl (fun names d =>
        match d.value with
        | .code code => collectCachedCallsCode names code
        | .extern _ => names) acc ↔
      q ∈ acc ∨ ∃ d ∈ ds, ∃ code, d.value = .code code ∧ HasNullaryFap q code := by
    intro ds
    induction ds with
    | nil => intro acc; simp
    | cons d rest ih =>
        intro acc
        simp only [List.foldl_cons]
        cases hV : d.value with
        | extern _ =>
            rw [ih acc]
            constructor
            · rintro (h | ⟨x, hx, c, hxv, hf⟩)
              · exact Or.inl h
              · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, c, hxv, hf⟩
            · rintro (h | ⟨x, hx, c, hxv, hf⟩)
              · exact Or.inl h
              · rcases List.mem_cons.mp hx with rfl | hx
                · rw [hV] at hxv; cases hxv
                · exact Or.inr ⟨x, hx, c, hxv, hf⟩
        | code code =>
            rw [ih _, collectCachedCallsCode_mem_iff code acc q]
            constructor
            · rintro ((h | h) | ⟨x, hx, c, hxv, hf⟩)
              · exact Or.inl h
              · exact Or.inr ⟨d, List.mem_cons_self, code, hV, h⟩
              · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, c, hxv, hf⟩
            · rintro (h | ⟨x, hx, c, hxv, hf⟩)
              · exact Or.inl (Or.inl h)
              · rcases List.mem_cons.mp hx with rfl | hx
                · rw [hV] at hxv; cases hxv
                  exact Or.inl (Or.inr hf)
                · exact Or.inr ⟨x, hx, c, hxv, hf⟩
  have goConst : ∀ (ds : List (LCNF.Decl .impure)) (acc : Array Name),
      q ∈ ds.foldl (fun names d =>
        if isCachedConstantDecl d then
          if names.contains d.name then names else names.push d.name
        else names) acc ↔
      q ∈ acc ∨ ∃ d ∈ ds, isCachedConstantDecl d = true ∧ d.name = q := by
    intro ds
    induction ds with
    | nil => intro acc; simp
    | cons d rest ih =>
        intro acc
        simp only [List.foldl_cons]
        cases hC : isCachedConstantDecl d with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ih acc]
            constructor
            · rintro (h | ⟨x, hx, hc, hnm⟩)
              · exact Or.inl h
              · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hc, hnm⟩
            · rintro (h | ⟨x, hx, hc, hnm⟩)
              · exact Or.inl h
              · rcases List.mem_cons.mp hx with rfl | hx
                · rw [hC] at hc; cases hc
                · exact Or.inr ⟨x, hx, hc, hnm⟩
        | true =>
            simp only [↓reduceIte, ih _]
            have hStep : q ∈ (if acc.contains d.name then acc else acc.push d.name) ↔
                q ∈ acc ∨ d.name = q := by
              cases hIn : acc.contains d.name with
              | true =>
                  simp only [↓reduceIte]
                  exact ⟨Or.inl, fun h => h.elim id (fun e => e ▸ Array.mem_of_contains_eq_true hIn)⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_push]
                  exact ⟨fun h => h.imp_right Eq.symm, fun h => h.imp_right Eq.symm⟩
            rw [hStep]
            constructor
            · rintro ((h | h) | ⟨x, hx, hc, hnm⟩)
              · exact Or.inl h
              · exact Or.inr ⟨d, List.mem_cons_self, hC, h⟩
              · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hc, hnm⟩
            · rintro (h | ⟨x, hx, hc, hnm⟩)
              · exact Or.inl (Or.inl h)
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact Or.inl (Or.inr hnm)
                · exact Or.inr ⟨x, hx, hc, hnm⟩
  unfold cachedDeclarationNames
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  refine (goConst program.decls.toList _).trans ?_
  exact or_congr ((go program.decls.toList #[]).trans (by simp [Array.mem_toList_iff]))
    (by simp [Array.mem_toList_iff])

/-- Every `.cases` node inside `code` satisfies `caseAltsNormalized`. -/
private def AllCasesNormalized : LCNF.Code .impure → Prop
  | .let _ cont | .oset _ _ _ cont | .uset _ _ _ cont | .sset _ _ _ _ _ cont
  | .setTag _ _ cont | .inc _ _ _ _ cont | .dec _ _ _ _ _ cont | .del _ cont =>
      AllCasesNormalized cont
  | .jp decl cont => AllCasesNormalized decl.value ∧ AllCasesNormalized cont
  | .cases cases =>
      caseAltsNormalized cases.alts.toList = true ∧
      ∀ alt ∈ cases.alts.toList, AllCasesNormalized alt.getCode
  | .jmp .. | .return .. | .unreach .. => True
  | .fun _ _ h => nomatch h
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · cases decl; simp_wf; simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]; omega
  · have h1 := List.sizeOf_lt_of_mem ‹_›
    rcases cases with ⟨_, _, _, ⟨xs⟩⟩
    simp only [Fir.LeanIR.CoreBodies.cases_alts_mk] at h1 ⊢
    have h2 := Fir.LeanIR.CoreBodies.alt_getCode_size alt
    simp_all <;> omega

private theorem allCasesNormalized_of_supported
    {program : ImpureProgram} {joins : JoinPoints} {locals : LocalKinds}
    {expectedResult : Option AbiKind} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {code : LCNF.Code .impure}
    (hSup : supportedCodeWithJoins program joins locals expectedResult facts sharing code = true) :
    AllCasesNormalized code := by
  match code with
  | .let decl cont =>
      unfold AllCasesNormalized
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · exact allCasesNormalized_of_supported hSup
      · simp at hSup
  | .fun _ _ h => nomatch h
  | .jp decl cont =>
      unfold AllCasesNormalized
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · simp only [Bool.and_eq_true] at hSup
        exact ⟨allCasesNormalized_of_supported hSup.1.2,
               allCasesNormalized_of_supported hSup.2⟩
      · simp at hSup
  | .cases cases =>
      unfold AllCasesNormalized
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · simp only [Bool.and_eq_true] at hSup
        refine ⟨hSup.1.2, ?_⟩
        have hAlts := hSup.2
        split at hAlts
        · have goAlts : ∀ {mode : CaseDiscriminatorMode} (alts : List (LCNF.Alt .impure)),
              (∀ a ∈ alts, a ∈ cases.alts.toList) →
              supportedAltsWithJoins program joins locals expectedResult facts sharing
                mode cases.discr alts = true →
              ∀ alt ∈ alts, AllCasesNormalized alt.getCode := by
            intro mode alts
            induction alts with
            | nil => intro _ _ _ h; cases h
            | cons alt rest ih =>
                intro hSub hA x hx
                cases alt with
                | alt _ _ _ h => nomatch h
                | ctorAlt info body =>
                    have hInXs : LCNF.Alt.ctorAlt info body rfl ∈ cases.alts.toList :=
                      hSub _ List.mem_cons_self
                    simp only [supportedAltsWithJoins, Bool.and_eq_true] at hA
                    rcases List.mem_cons.mp hx with rfl | hx
                    · rw [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt]
                      exact allCasesNormalized_of_supported hA.1.2
                    · exact ih (fun a ha => hSub a (List.mem_cons_of_mem _ ha)) hA.2 x hx
                | default body =>
                    have hInXs : LCNF.Alt.default body ∈ cases.alts.toList :=
                      hSub _ List.mem_cons_self
                    simp only [supportedAltsWithJoins, Bool.and_eq_true] at hA
                    rcases List.mem_cons.mp hx with rfl | hx
                    · rw [Fir.LeanIR.CoreBodies.alt_getCode_default]
                      exact allCasesNormalized_of_supported hA.1
                    · exact ih (fun a ha => hSub a (List.mem_cons_of_mem _ ha)) hA.2 x hx
          exact goAlts cases.alts.toList (fun _ ha => ha) hAlts
        · simp at hAlts
      · simp at hSup
  | .oset _ _ _ cont =>
      unfold AllCasesNormalized
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · simp only [Bool.and_eq_true] at hSup
        exact allCasesNormalized_of_supported hSup.2
      · simp at hSup
  | .uset _ _ _ cont =>
      unfold AllCasesNormalized
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      exact allCasesNormalized_of_supported hSup.2
  | .sset _ _ _ _ _ cont =>
      unfold AllCasesNormalized
      simp only [supportedCodeWithJoins] at hSup
      split at hSup
      · simp only [Bool.and_eq_true] at hSup
        exact allCasesNormalized_of_supported hSup.2
      · simp at hSup
  | .setTag _ _ cont =>
      unfold AllCasesNormalized
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      exact allCasesNormalized_of_supported hSup.2
  | .inc _ _ _ persistent cont =>
      unfold AllCasesNormalized
      simp only [supportedCodeWithJoins] at hSup
      cases persistent with
      | true =>
          simp only [↓reduceIte] at hSup
          exact allCasesNormalized_of_supported hSup
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          exact allCasesNormalized_of_supported hSup.2
  | .dec _ _ _ persistent _ cont =>
      unfold AllCasesNormalized
      simp only [supportedCodeWithJoins] at hSup
      cases persistent with
      | true =>
          simp only [↓reduceIte] at hSup
          exact allCasesNormalized_of_supported hSup
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSup
          exact allCasesNormalized_of_supported hSup.2
  | .del _ cont =>
      unfold AllCasesNormalized
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at hSup
      exact allCasesNormalized_of_supported hSup.2
  | .jmp .. | .return .. | .unreach .. => unfold AllCasesNormalized; trivial
termination_by sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · cases decl; simp_wf; simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]; omega
  · have h1 := List.sizeOf_lt_of_mem hInXs
    rcases cases with ⟨tN, rT, dc, ⟨xs⟩⟩
    simp only [Fir.LeanIR.CoreBodies.cases_alts_mk] at h1
    have h2 : sizeOf body < sizeOf (LCNF.Alt.ctorAlt info body rfl) := by simp; omega
    have h3 : sizeOf xs < sizeOf (LCNF.Cases.mk tN rT dc { toList := xs }) := by simp; omega
    omega
  · have h1 := List.sizeOf_lt_of_mem hInXs
    rcases cases with ⟨tN, rT, dc, ⟨xs⟩⟩
    simp only [Fir.LeanIR.CoreBodies.cases_alts_mk] at h1
    have h2 : sizeOf body < sizeOf (LCNF.Alt.default body) := by simp
    have h3 : sizeOf xs < sizeOf (LCNF.Cases.mk tN rT dc { toList := xs }) := by simp; omega
    omega

private theorem caseAltsNormalized_find_default
    {alts : List (LCNF.Alt .impure)} {body : LCNF.Code .impure}
    (hNorm : caseAltsNormalized alts = true)
    (hMem : LCNF.Alt.default body ∈ alts) :
    alts.find? isDefaultAlt = some (.default body) := by
  induction alts with
  | nil => cases hMem
  | cons alt rest ih =>
      cases alt with
      | alt _ _ _ h => nomatch h
      | default b =>
          have hRest : rest = [] := by
            cases rest with
            | nil => rfl
            | cons _ _ => simp [caseAltsNormalized] at hNorm
          subst hRest
          simp only [List.mem_singleton, LCNF.Alt.default.injEq] at hMem
          subst hMem
          simp [isDefaultAlt]
      | ctorAlt info b =>
          simp only [caseAltsNormalized] at hNorm
          simp only [List.find?_cons, isDefaultAlt]
          rcases List.mem_cons.mp hMem with hEq | hMem
          · cases hEq
          · exact ih hNorm hMem

private theorem compileM_bind_ok {α β : Type} {m : CompileM α} {f : α → CompileM β} {v : β}
    (h : (m >>= f) = some (.ok v)) :
    ∃ a, m = some (.ok a) ∧ f a = some (.ok v) := by
  cases m with
  | none => cases h
  | some r =>
      cases r with
      | error _ => cases h
      | ok a => exact ⟨a, rfl, h⟩

private theorem compileM_pure_ok {α : Type} {a v : α}
    (h : (pure a : CompileM α) = some (.ok v)) : a = v :=
  Except.ok.inj (Option.some.inj h)

private theorem compileCaseChain_emits_fallback_and_ctors
    {compile : LCNF.Code .impure → CompileM (List Instruction)}
    {mode : CaseDiscriminatorMode} {discr : FVarId}
    {alts : List (LCNF.Alt .impure)} {fallback body : List Instruction}
    (hChain : compileCaseChainWithM compile mode discr alts fallback = some (.ok body)) :
    (∀ op, HasOpInInstrs op fallback → HasOpInInstrs op body) ∧
    (∀ info code, LCNF.Alt.ctorAlt info code ∈ alts →
      ∃ thenBody, compile code = some (.ok thenBody) ∧
        ∀ op, HasOpInInstrs op thenBody → HasOpInInstrs op body) := by
  induction alts generalizing body with
  | nil =>
      rw [compileCaseChainWithM.eq_def] at hChain
      have hEq := compileM_pure_ok hChain
      subst hEq
      exact ⟨fun _ h => h, fun _ _ h => by cases h⟩
  | cons alt rest ih =>
      rw [compileCaseChainWithM.eq_def] at hChain
      cases alt with
      | alt _ _ _ h => nomatch h
      | default _ =>
          have ⟨hFB, hCtors⟩ := ih hChain
          exact ⟨hFB, fun info code hm => by
            rcases List.mem_cons.mp hm with hEq | hm
            · cases hEq
            · exact hCtors info code hm⟩
      | ctorAlt info code =>
          by_cases hFit : caseConstructorTagFits mode info = true
          · simp only [hFit, ↓reduceIte] at hChain
            obtain ⟨thenBody, hC, hChain⟩ := compileM_bind_ok hChain
            obtain ⟨elseBody, hE, hPure⟩ := compileM_bind_ok hChain
            have hEq := compileM_pure_ok hPure
            subst hEq
            have ⟨hFB, hRest⟩ := ih hE
            have hInIf : ∀ op, HasOpInInstrs op thenBody ∨ HasOpInInstrs op elseBody →
                HasOpInInstrs op
                  (caseTagTest mode discr info ++ [caseTagEq mode, .ifElse thenBody elseBody]) := by
              intro op hOr
              rw [hasOpInInstrs_append]
              apply Or.inr
              simp only [HasOpInInstrs, HasOpInInstr]
              exact Or.inr (Or.inl hOr)
            refine ⟨fun op h => hInIf op (Or.inr (hFB op h)), fun i c hm => ?_⟩
            rcases List.mem_cons.mp hm with hEq | hm
            · cases hEq
              exact ⟨thenBody, hC, fun op h => hInIf op (Or.inl h)⟩
            · obtain ⟨tb, htb, hOp⟩ := hRest i c hm
              exact ⟨tb, htb, fun op h => hInIf op (Or.inr (hOp op h))⟩
          · simp only [hFit] at hChain
            obtain ⟨_, hErr, _⟩ := compileM_bind_ok hChain
            cases hErr

private theorem compileCode_emits_cacheSet
    {ctx : Context} {code : LCNF.Code .impure} {body : List Instruction}
    {name : Name} {target : LCNF.Decl .impure} {kind : AbiKind}
    (hNorm : AllCasesNormalized code)
    (hHas : HasNullaryFap name code)
    (hComp : compileCode ctx code = .ok body)
    (hFind : ctx.program.findDecl? name = some target)
    (hParams : target.params.isEmpty = true)
    (hEff : effectiveDeclarationResultKind? target = some kind) :
    HasOpInInstrs (.cacheSet name kind) body := by
  have hCore : compileCodeCore ctx code = some (.ok body) :=
    finishCompileResult_eq_ok_iff.mp hComp
  match code with
  | .let decl cont =>
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨valCode, hLVCore, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨restCode, hRest, hPure⟩ := compileM_bind_ok hCore
      have hLV : compileLetValue ctx decl = .ok valCode := Option.some.inj hLVCore
      have hEq := compileM_pure_ok hPure
      subst hEq
      simp only [AllCasesNormalized] at hNorm
      simp only [HasNullaryFap] at hHas
      rcases hHas with ⟨args, hVal, hAEmpty⟩ | hCont
      · have hEmpty : args = #[] := Array.isEmpty_iff.mp hAEmpty
        subst hEmpty
        unfold compileLetValue at hLV
        simp only [Bind.bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at hLV
        cases hK : letValueKind decl with
        | error _ => simp [hK] at hLV
        | ok rk =>
            simp only [hK, hVal, hFind, Array.isEmpty_empty, hParams,
              Bool.and_self, ↓reduceIte, hEff] at hLV
            cases hCI : ctx.cachedDeclarations.findIdx? (· == name) with
            | none => simp [hCI] at hLV
            | some ci =>
                simp only [hCI, Except.ok.injEq] at hLV
                subst hLV
                rw [hasOpInInstrs_append, hasOpInInstrs_append]
                apply Or.inl; apply Or.inl
                simp only [HasOpInInstrs, HasOpInInstr]
                exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl trivial))))
      · rw [hasOpInInstrs_append]
        exact Or.inr (compileCode_emits_cacheSet hNorm hCont
          (finishCompileResult_eq_ok_iff.mpr hRest) hFind hParams hEff)
  | .fun _ _ h => nomatch h
  | .jp decl cont =>
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨entryCode, hE, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨jpBody, hB, hPure⟩ := compileM_bind_ok hCore
      have hEq := compileM_pure_ok hPure
      subst hEq
      simp only [AllCasesNormalized] at hNorm
      simp only [HasNullaryFap] at hHas
      rw [hasOpInInstrs_append]
      rcases hHas with hVal | hCont
      · exact Or.inr (compileCode_emits_cacheSet hNorm.1 hVal
          (finishCompileResult_eq_ok_iff.mpr hB) hFind hParams hEff)
      · apply Or.inl
        simp only [HasOpInInstrs, HasOpInInstr]
        exact Or.inl (compileCode_emits_cacheSet hNorm.2 hCont
          (finishCompileResult_eq_ok_iff.mpr hE) hFind hParams hEff)
  | .cases cases =>
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨fallback, hFB, hChain⟩ := compileM_bind_ok hCore
      simp only [AllCasesNormalized] at hNorm
      simp only [HasNullaryFap] at hHas
      have ⟨hFBOps, hCtorOps⟩ := compileCaseChain_emits_fallback_and_ctors hChain
      have hAltMem : ∃ alt ∈ cases.alts.toList, HasNullaryFap name alt.getCode := by
        have go : ∀ (alts : List (LCNF.Alt .impure)),
            HasNullaryFapAlts name alts → ∃ alt ∈ alts, HasNullaryFap name alt.getCode := by
          intro alts
          induction alts with
          | nil => intro h; simp [HasNullaryFapAlts] at h
          | cons a as ih =>
              intro h
              cases a with
              | alt _ _ _ h => nomatch h
              | ctorAlt info b =>
                  simp only [HasNullaryFapAlts] at h
                  rcases h with h1 | h2
                  · exact ⟨.ctorAlt info b, List.mem_cons_self, by rwa [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt]⟩
                  · obtain ⟨x, hx, hfx⟩ := ih h2
                    exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
              | default b =>
                  simp only [HasNullaryFapAlts] at h
                  rcases h with h1 | h2
                  · exact ⟨.default b, List.mem_cons_self, by rwa [Fir.LeanIR.CoreBodies.alt_getCode_default]⟩
                  · obtain ⟨x, hx, hfx⟩ := ih h2
                    exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
        exact go cases.alts.toList hHas
      obtain ⟨alt, hAltIn, hAltHas⟩ := hAltMem
      cases hAltEq : alt with
      | alt _ _ _ h => nomatch h
      | ctorAlt info altCode =>
          subst hAltEq
          obtain ⟨thenBody, hThen, hThenOps⟩ := hCtorOps info altCode hAltIn
          rw [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt] at hAltHas
          have hAltNorm : AllCasesNormalized altCode := by
            have hNormAlt := hNorm.2 (.ctorAlt info altCode) hAltIn
            rwa [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt] at hNormAlt
          exact hThenOps _ (compileCode_emits_cacheSet hAltNorm hAltHas
            (finishCompileResult_eq_ok_iff.mpr hThen) hFind hParams hEff)
      | default altCode =>
          subst hAltEq
          have hFindDef := caseAltsNormalized_find_default hNorm.1 hAltIn
          unfold compileCaseFallbackWithM at hFB
          rw [hFindDef] at hFB
          rw [Fir.LeanIR.CoreBodies.alt_getCode_default] at hAltHas
          have hAltNorm : AllCasesNormalized altCode := by
            have hNormAlt := hNorm.2 (.default altCode) hAltIn
            rwa [Fir.LeanIR.CoreBodies.alt_getCode_default] at hNormAlt
          exact hFBOps _ (compileCode_emits_cacheSet hAltNorm hAltHas
            (finishCompileResult_eq_ok_iff.mpr hFB) hFind hParams hEff)
  | .oset _ _ _ cont =>
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨_, _, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨_, _, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨rest, hR, hPure⟩ := compileM_bind_ok hCore
      have hEq := compileM_pure_ok hPure
      subst hEq
      simp only [AllCasesNormalized] at hNorm
      simp only [HasNullaryFap] at hHas
      rw [hasOpInInstrs_append]
      exact Or.inr (compileCode_emits_cacheSet hNorm hHas
        (finishCompileResult_eq_ok_iff.mpr hR) hFind hParams hEff)
  | .uset _ _ _ cont =>
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨_, _, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨_, _, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨rest, hR, hPure⟩ := compileM_bind_ok hCore
      have hEq := compileM_pure_ok hPure
      subst hEq
      simp only [AllCasesNormalized] at hNorm
      simp only [HasNullaryFap] at hHas
      rw [hasOpInInstrs_append]
      exact Or.inr (compileCode_emits_cacheSet hNorm hHas
        (finishCompileResult_eq_ok_iff.mpr hR) hFind hParams hEff)
  | .sset _ _ _ _ _ cont =>
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨_, _, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨_, _, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨rest, hR, hPure⟩ := compileM_bind_ok hCore
      have hEq := compileM_pure_ok hPure
      subst hEq
      simp only [AllCasesNormalized] at hNorm
      simp only [HasNullaryFap] at hHas
      rw [hasOpInInstrs_append]
      exact Or.inr (compileCode_emits_cacheSet hNorm hHas
        (finishCompileResult_eq_ok_iff.mpr hR) hFind hParams hEff)
  | .setTag _ _ cont =>
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨_, _, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨rest, hR, hPure⟩ := compileM_bind_ok hCore
      have hEq := compileM_pure_ok hPure
      subst hEq
      simp only [AllCasesNormalized] at hNorm
      simp only [HasNullaryFap] at hHas
      rw [hasOpInInstrs_append]
      exact Or.inr (compileCode_emits_cacheSet hNorm hHas
        (finishCompileResult_eq_ok_iff.mpr hR) hFind hParams hEff)
  | .inc _ _ _ persistent cont =>
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨rest, hR, hCore⟩ := compileM_bind_ok hCore
      simp only [AllCasesNormalized] at hNorm
      simp only [HasNullaryFap] at hHas
      have hRec := compileCode_emits_cacheSet hNorm hHas
        (finishCompileResult_eq_ok_iff.mpr hR) hFind hParams hEff
      by_cases hP : persistent = true
      · simp only [hP, ↓reduceIte] at hCore
        have hEq := compileM_pure_ok hCore
        subst hEq; exact hRec
      · simp only [hP] at hCore
        obtain ⟨_, _, hPure⟩ := compileM_bind_ok hCore
        have hEq := compileM_pure_ok hPure
        subst hEq
        rw [hasOpInInstrs_append]
        exact Or.inr hRec
  | .dec _ _ _ persistent _ cont =>
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨rest, hR, hCore⟩ := compileM_bind_ok hCore
      simp only [AllCasesNormalized] at hNorm
      simp only [HasNullaryFap] at hHas
      have hRec := compileCode_emits_cacheSet hNorm hHas
        (finishCompileResult_eq_ok_iff.mpr hR) hFind hParams hEff
      by_cases hP : persistent = true
      · simp only [hP, ↓reduceIte] at hCore
        have hEq := compileM_pure_ok hCore
        subst hEq; exact hRec
      · simp only [hP] at hCore
        obtain ⟨_, _, hPure⟩ := compileM_bind_ok hCore
        have hEq := compileM_pure_ok hPure
        subst hEq
        rw [hasOpInInstrs_append]
        exact Or.inr hRec
  | .del _ cont =>
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨_, _, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨rest, hR, hPure⟩ := compileM_bind_ok hCore
      have hEq := compileM_pure_ok hPure
      subst hEq
      simp only [AllCasesNormalized] at hNorm
      simp only [HasNullaryFap] at hHas
      rw [hasOpInInstrs_append]
      exact Or.inr (compileCode_emits_cacheSet hNorm hHas
        (finishCompileResult_eq_ok_iff.mpr hR) hFind hParams hEff)
  | .jmp .. | .return .. | .unreach .. =>
      simp [HasNullaryFap] at hHas
termination_by sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · cases decl; simp_wf; simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]; omega
  · have h1 := List.sizeOf_lt_of_mem hAltIn
    rcases cases with ⟨tN, rT, dc, ⟨xs⟩⟩
    simp only [Fir.LeanIR.CoreBodies.cases_alts_mk] at h1
    have h2 : sizeOf altCode < sizeOf (LCNF.Alt.ctorAlt info altCode rfl) := by simp; omega
    have h3 : sizeOf xs < sizeOf (LCNF.Cases.mk tN rT dc { toList := xs }) := by simp; omega
    omega
  · have h1 := List.sizeOf_lt_of_mem hAltIn
    rcases cases with ⟨tN, rT, dc, ⟨xs⟩⟩
    simp only [Fir.LeanIR.CoreBodies.cases_alts_mk] at h1
    have h2 : sizeOf altCode < sizeOf (LCNF.Alt.default altCode) := by simp
    have h3 : sizeOf xs < sizeOf (LCNF.Cases.mk tN rT dc { toList := xs }) := by simp; omega
    omega

private theorem list_filterMapM_mem_inv {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : List α} {ys : List β} (h : xs.filterMapM f = .ok ys) :
    (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok (some y)) ∧
    (∀ x ∈ xs, ∃ opt, f x = .ok opt ∧ ∀ y, opt = some y → y ∈ ys) := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨(fun _ hy => by cases hy), (fun _ hx => by cases hx)⟩
  | cons x xs ih =>
      simp only [List.filterMapM_cons, Bind.bind, Except.bind] at h
      cases hfx : f x with
      | error _ => simp [hfx] at h
      | ok opt =>
          simp only [hfx] at h
          cases hRest : xs.filterMapM f with
          | error _ =>
              cases opt <;> simp [hRest] at h
          | ok rest =>
              have ⟨hInv, hFwd⟩ := ih hRest
              cases opt with
              | none =>
                  simp only [hRest, Except.ok.injEq] at h
                  subst h
                  refine ⟨fun y hy => ?_, fun a ha => ?_⟩
                  · obtain ⟨z, hz, hfz⟩ := hInv y hy
                    exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
                  · rcases List.mem_cons.mp ha with rfl | ha
                    · exact ⟨none, hfx, fun _ hEq => by cases hEq⟩
                    · obtain ⟨o, ho, hm⟩ := hFwd a ha
                      exact ⟨o, ho, hm⟩
              | some y0 =>
                  simp only [hRest, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  refine ⟨fun y hy => ?_, fun a ha => ?_⟩
                  · rcases List.mem_cons.mp hy with rfl | hy
                    · exact ⟨x, List.mem_cons_self, hfx⟩
                    · obtain ⟨z, hz, hfz⟩ := hInv y hy
                      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
                  · rcases List.mem_cons.mp ha with rfl | ha
                    · exact ⟨some y0, hfx, fun y hy => by cases hy; exact List.mem_cons_self⟩
                    · obtain ⟨o, ho, hm⟩ := hFwd a ha
                      exact ⟨o, ho, fun y hy => List.mem_cons_of_mem _ (hm y hy)⟩

private theorem lower_decls_filterMapM {program : ImpureProgram} {raw : Fir.Wasm.Module}
    (hLow : Fir.Wasm.lower program = .ok raw) :
    ∃ declared,
      program.decls.toList.filterMapM
        (lowerDeclWithClosureCandidates program (cachedDeclarationNames program) none) =
        .ok declared.toList ∧
      raw.functions = declared ++ applyFunctions program program.decls declared := by
  obtain ⟨declared, hRows, hFns⟩ := Coverage.lower_success_function_rows hLow
  refine ⟨declared, ?_, hFns⟩
  rw [← Array.toList_filterMapM, hRows]; rfl

private theorem lowerDecl_code_facts
    {program : ImpureProgram} {cached : Array Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {opt : Option Fir.Wasm.Function}
    (hVal : decl.value = .code code)
    (hLow : lowerDeclWithClosureCandidates program cached none decl = .ok opt) :
    ∃ fn, opt = some fn ∧
      fn.name = decl.name ∧
      (fn.params = #[] → decl.params.isEmpty = true) ∧
      (∀ k, effectiveDeclarationResultKind? decl = some k → fn.results = #[k]) ∧
      ∃ ctx : Context, ctx.program = program ∧ ctx.cachedDeclarations = cached ∧
        compileCode ctx code = .ok fn.body := by
  unfold lowerDeclWithClosureCandidates at hLow
  rw [hVal] at hLow
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hLow
  cases hP : addDeclarationParams program decl with
  | error _ => simp [hP] at hLow
  | ok paramLocals =>
      simp only [hP] at hLow
      cases hL : collectLocals [] code with
      | error _ => simp [hL] at hLow
      | ok bodyLocals =>
          simp only [hL] at hLow
          cases hR : refineNamedCallLocalKinds program bodyLocals code with
          | error _ => simp [hR] at hLow
          | ok bodyLocals' =>
              simp only [hR] at hLow
              cases hC : compileCode {
                program
                localKinds := paramLocals.reverse ++ bodyLocals'.reverse
                cachedDeclarations := cached
                closureCandidates? := none } code with
              | error _ => simp [hC] at hLow
              | ok body =>
                  simp only [hC] at hLow
                  have hParamEmpty : paramLocals.reverse.toArray = #[] → decl.params.isEmpty = true := by
                    intro hArr
                    have hNil : paramLocals = [] := by
                      have hRevNil : paramLocals.reverse = [] := by
                        simpa using congrArg Array.toList hArr
                      exact List.reverse_eq_nil_iff.mp hRevNil
                    have hNonEmpty : ∀ (ps : List (LCNF.Param .impure)) (acc out : LocalKinds),
                        ps.foldlM (fun locals param => do
                          let kind ← checkedDeclarationParamKind program decl param
                          pure (insertLocal locals param.fvarId kind)) acc = .ok out →
                        (acc ≠ [] ∨ ps ≠ []) → out ≠ [] := by
                      intro ps
                      induction ps with
                      | nil =>
                          intro acc out h hNE
                          simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
                          subst h
                          rcases hNE with hA | hP
                          · exact hA
                          · exact False.elim (hP rfl)
                      | cons p ps ih =>
                          intro acc out h _
                          simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
                          cases hk : checkedDeclarationParamKind program decl p with
                          | error _ => simp [hk] at h
                          | ok k =>
                              simp only [hk, pure, Except.pure] at h
                              exact ih (insertLocal acc p.fvarId k) out h (Or.inl (by simp [insertLocal]))
                    unfold addDeclarationParams at hP
                    rw [← Array.foldlM_toList] at hP
                    by_cases hEmpty : decl.params.toList = []
                    · exact Array.isEmpty_iff_size_eq_zero.mpr (by
                        have := congrArg List.length hEmpty; simpa using this)
                    · exact False.elim (hNonEmpty decl.params.toList [] paramLocals hP
                        (Or.inr hEmpty) hNil)
                  cases hEff : effectiveDeclarationResultKind? decl with
                  | some k =>
                      simp only [hEff, Except.ok.injEq] at hLow
                      subst hLow
                      refine ⟨_, rfl, rfl, hParamEmpty, ?_, _, rfl, rfl, hC⟩
                      intro k' hk'; cases hk'; rfl
                  | none =>
                      simp only [hEff] at hLow
                      cases hRK : resultKinds decl.type with
                      | error _ => simp [hRK] at hLow
                      | ok res =>
                          simp only [hRK, Except.ok.injEq] at hLow
                          subst hLow
                          refine ⟨_, rfl, rfl, hParamEmpty, ?_, _, rfl, rfl, hC⟩
                          intro k' hk'; cases hk'

private theorem findDecl?_eq_some_of_namesUnique
    {program : ImpureProgram} (hNames : program.NamesUnique)
    {d : LCNF.Decl .impure} (hMem : d ∈ program.decls) :
    program.findDecl? d.name = some d := by
  unfold Fir.LeanIR.Program.findDecl?
  apply Array.find?_eq_some_iff_getElem.mpr
  obtain ⟨idx, hIdx, rfl⟩ := Array.mem_iff_getElem.mp hMem
  refine ⟨by simp, idx, hIdx, rfl, ?_⟩
  intro j hj
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro hNameEq
  have hNodup : (program.decls.toList.map (·.name)).Nodup :=
    List.pairwise_map.mpr hNames
  have hEqIdx := List.nodup_iff_eq_of_getElem_eq.mp hNodup
    (i := j) (j := idx) (by simpa using Nat.lt_trans hj hIdx) (by simpa using hIdx)
    (by simpa using hNameEq)
  omega

private theorem effectiveDeclResultKind?_of_singleton_code
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {code : LCNF.Code .impure}
    {fn : Fir.Wasm.Function} {kind : AbiKind}
    (hVal : decl.value = .code code)
    (hLow : lowerDeclWithClosureCandidates program (cachedDeclarationNames program) none decl = .ok (some fn))
    (hRes : fn.results = #[kind]) :
    effectiveDeclarationResultKind? decl = some kind := by
  unfold lowerDeclWithClosureCandidates at hLow
  rw [hVal] at hLow
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hLow
  cases hP : addDeclarationParams program decl with
  | error _ => simp [hP] at hLow
  | ok _ =>
      simp only [hP] at hLow
      split at hLow
      · cases hLow
      · split at hLow
        · cases hLow
        · split at hLow
          · cases hLow
          · cases hEff : effectiveDeclarationResultKind? decl with
            | some k =>
                simp only [hEff, Except.ok.injEq, Option.some.injEq] at hLow
                subst hLow
                simp only [Array.mk.injEq, List.cons.injEq, and_true] at hRes
                exact congrArg some hRes
            | none =>
                simp only [hEff] at hLow
                cases hRK : resultKinds decl.type with
                | error _ => simp [hRK] at hLow
                | ok res =>
                    simp only [hRK, Except.ok.injEq, Option.some.injEq] at hLow
                    subst hLow
                    unfold effectiveDeclarationResultKind? at hEff
                    unfold resultKinds at hRK
                    simp only [Bind.bind, Except.bind, pure, Except.pure] at hRK
                    cases hA : abiKind? decl.type with
                    | error _ => simp [hA] at hRK
                    | ok opt =>
                        cases opt with
                        | none =>
                            simp only [hA, Except.ok.injEq] at hRK
                            subst hRK
                            simp at hRes
                        | some k =>
                            rw [hA, hVal] at hEff
                            simp only [Bind.bind, Option.bind, pure] at hEff
                            by_cases hNe : (k != AbiKind.tobject) = true
                            · simp [hNe] at hEff
                            · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hEff
                              split at hEff
                              · split at hEff
                                · split at hEff <;> cases hEff
                                · cases hEff
                              · cases hEff

private theorem allInitializersHaveCacheGuard_of_lower
    {program : ImpureProgram} {raw : Fir.Wasm.Module}
    (hSup : ValidatedProgram program)
    (hNames : program.NamesUnique)
    (hLow : Fir.Wasm.lower program = .ok raw)
    (hValid : Fir.Wasm.validateModule raw = .ok ()) :
    AllInitializersHaveCacheGuard raw := by
  have hEqs := lower_success_field_equations hLow
  obtain ⟨declared, hFM, _⟩ := lower_decls_filterMapM hLow
  have ⟨_, hFwd⟩ := list_filterMapM_mem_inv hFM
  have hAllSupDecl := Array.all_eq_true'.mp hSup.1
  intro name hNameInit fn hFnMem hFnName
  have hFnFind : raw.functions.find? (·.name == name) = some fn := by
    have hShape := validateModuleShape_of_validateModule hValid
    rw [validateModuleShape_eq_spec] at hShape
    unfold validateModuleShapeSpec at hShape
    simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hShape
    cases hDup : firstDup' (raw.functions.map (·.name)) with
    | some _ => simp [hDup] at hShape
    | none =>
        have hFnNodup := (firstDup'_none_iff_nodup _).mp hDup
        obtain ⟨idx, hIdx, rfl⟩ := Array.mem_iff_getElem.mp hFnMem
        apply Array.find?_eq_some_iff_getElem.mpr
        refine ⟨by simp [hFnName], idx, hIdx, rfl, ?_⟩
        intro j hj
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro hJ
        have hEqN : raw.functions[j].name = raw.functions[idx].name :=
          hJ.trans hFnName.symm
        have hIdxEq := List.nodup_iff_eq_of_getElem_eq.mp hFnNodup
          (i := j) (j := idx) (by simpa using Nat.lt_trans hj hIdx)
          (by simpa using hIdx) (by simpa using hEqN)
        omega
  have hExtDeclOfImp : ∀ imp, raw.imports.find? (·.declaration? == some name) = some imp →
      ∃ ed ∈ program.decls, ed.name = name ∧ ∃ attr, ed.value = .extern attr := by
    intro imp hI
    obtain ⟨declared0, exts, _, hE1, _, _, hModEq⟩ := lowerWithClosureTargetFilter_ok_iff.mp hLow
    subst hModEq
    have hImpMem := Array.mem_of_find?_eq_some hI
    have hImpPred := (Array.find?_eq_some_iff_getElem.mp hI).1
    have hImpDecl : imp.declaration? = some name := beq_iff_eq.mp hImpPred
    rcases Array.mem_append.mp hImpMem with hRT | hExt
    · obtain ⟨ri, _, rfl⟩ := Array.mem_iff_getElem.mp hRT
      simp [runtimeImport, Import.declaration?] at hImpDecl
    · have hE1L := congrArg (Functor.map Array.toList) hE1
      rw [Array.toList_filterMapM] at hE1L
      obtain ⟨ed, hedMem, hedLow⟩ :=
        (list_filterMapM_mem_inv hE1L).1 imp (Array.mem_toList_iff.mpr hExt)
      unfold externalDeclarationRow at hedLow
      cases hEV : ed.value with
      | code _ => simp [hEV, pure, Except.pure] at hedLow
      | extern attr =>
          simp only [hEV] at hedLow
          cases hEI : externalImport ed with
          | error _ => simp [hEI, throw, throwThe, MonadExceptOf.throw] at hedLow
          | ok imp' =>
              simp only [hEI, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hedLow
              subst hedLow
              have hEdName : ed.name = name := by
                unfold externalImport at hEI
                simp only [Bind.bind, Except.bind, pure, Except.pure] at hEI
                split at hEI
                · cases hEI
                · cases hEI
                  simpa [Import.declaration?] using hImpDecl
              exact ⟨ed, Array.mem_toList_iff.mp hedMem, hEdName, attr, hEV⟩
  have hLazy := lazyCacheInitializersValid_of_validateModule hValid
  simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true, Array.all_eq_true'] at hLazy
  have hInitCheck := hLazy.2 name hNameInit
  rcases Coverage.lower_success_function_source hLow hFnMem with
    ⟨targetDecl, hTargetArr, hTargetLow⟩ | ⟨k, hAppEq, hFresh⟩
  · cases hTV : targetDecl.value with
    | extern _ =>
        simp [lowerDeclWithClosureCandidates, hTV, pure, Except.pure] at hTargetLow
    | code targetCode =>
        obtain ⟨fn', hSomeEq, hFnName', hParamEmpty, _, _, _, _, _⟩ :=
          lowerDecl_code_facts hTV hTargetLow
        cases hSomeEq
        have hTargetName : targetDecl.name = name := hFnName'.symm.trans hFnName
        have hNoExt : raw.imports.find? (·.declaration? == some name) = none := by
          cases hI : raw.imports.find? (·.declaration? == some name) with
          | none => rfl
          | some imp =>
              exfalso
              obtain ⟨ed, hedArr, hEdName, attr, hEV⟩ := hExtDeclOfImp imp hI
              have hFind1 := findDecl?_eq_some_of_namesUnique hNames hTargetArr
              have hFind2 := findDecl?_eq_some_of_namesUnique hNames hedArr
              rw [hTargetName] at hFind1
              rw [hEdName] at hFind2
              have hEqD : targetDecl = ed := Option.some.inj (hFind1.symm.trans hFind2)
              rw [hEqD, hEV] at hTV; cases hTV
        have hCallSig : raw.callSignature? (.declaration name) = some fn.signature := by
          unfold Module.callSignature?
          simp [hNoExt, hFnFind]
        rw [hCallSig] at hInitCheck
        simp only [Bool.and_eq_true, Function.signature, beq_iff_eq] at hInitCheck
        have hFnParams : fn.params = #[] := by
          have hMapEmpty := Array.isEmpty_iff.mp hInitCheck.1
          have hSz : fn.params.size = 0 := by
            have h1 : (fn.params.map (·.snd)).size = fn.params.size := by simp
            rw [← h1, hMapEmpty]; rfl
          exact Array.isEmpty_iff.mp (Array.isEmpty_iff_size_eq_zero.mpr hSz)
        have hResSz : fn.results.size = 1 := hInitCheck.2
        have hResEq : fn.results = #[fn.results[0]'(by omega)] := by
          apply Array.ext
          · simpa using hResSz
          · intro j hj1 hj2
            have hj0 : j = 0 := by simp at hj2; omega
            subst hj0; rfl
        let kind := fn.results[0]'(by omega)
        refine ⟨kind, hResEq, ?_⟩
        have hNameCached : name ∈ cachedDeclarationNames program := hEqs.2.1 ▸ hNameInit
        obtain ⟨declared, hFnsEq, hOpsEq⟩ := hEqs.2.2.1
        rcases (cachedDeclarationNames_mem_iff program name).mp hNameCached with
          ⟨caller, hCallerMem, callerCode, hCallerVal, hCallerFap⟩ |
          ⟨constDecl, hConstMem, hConst, hConstName⟩
        · obtain ⟨optCaller, hCallerLow, _⟩ :=
            hFwd caller (Array.mem_toList_iff.mpr hCallerMem)
          obtain ⟨callerFn, hOptEq, _, _, _, ctx, hCtxProg, _, hCallerComp⟩ :=
            lowerDecl_code_facts hCallerVal hCallerLow
          have hCallerFnMem : callerFn ∈ raw.functions :=
            Coverage.lower_success_emitted_function_member hLow hCallerMem (hOptEq ▸ hCallerLow)
          have hCallerSup : supportedDecl program caller = true := hAllSupDecl caller hCallerMem
          have hCallerNorm : AllCasesNormalized callerCode := by
            unfold supportedDecl at hCallerSup
            rw [hCallerVal] at hCallerSup
            simp only [Bool.and_eq_true] at hCallerSup
            have hBodySup := hCallerSup.2.2
            cases hP : addSupportedDeclarationParams? program caller with
            | none => simp [hP] at hBodySup
            | some locs =>
                simp only [hP] at hBodySup
                unfold supportedCode at hBodySup
                exact allCasesNormalized_of_supported hBodySup
          have hFindTarget : ctx.program.findDecl? name = some targetDecl := by
            rw [hCtxProg, ← hTargetName]
            exact findDecl?_eq_some_of_namesUnique hNames hTargetArr
          have hTargetParamsEmpty : targetDecl.params.isEmpty = true := hParamEmpty hFnParams
          have hTargetEff : effectiveDeclarationResultKind? targetDecl = some kind :=
            effectiveDeclResultKind?_of_singleton_code hTV hTargetLow hResEq
          have hHasOp := compileCode_emits_cacheSet hCallerNorm hCallerFap hCallerComp
            hFindTarget hTargetParamsEmpty hTargetEff
          rw [hOpsEq]
          exact mem_addDeclaredCacheOps_of_mem
            ((collectRuntimeOps_mem_iff raw.functions (.cacheSet name kind)).mpr
              ⟨callerFn, hCallerFnMem, hHasOp⟩)
        · have hEqDecl : constDecl = targetDecl := by
            have h1 := findDecl?_eq_some_of_namesUnique hNames hConstMem
            have h2 := findDecl?_eq_some_of_namesUnique hNames hTargetArr
            rw [hConstName] at h1; rw [hTargetName] at h2
            exact Option.some.inj (h1.symm.trans h2)
          subst hEqDecl
          have hTargetEff : effectiveDeclarationResultKind? constDecl = some kind :=
            effectiveDeclResultKind?_of_singleton_code hTV hTargetLow hResEq
          have hKindNe : kind ≠ .erased := by
            unfold isCachedConstantDecl at hConst
            rw [hTV] at hConst
            simp only [Bool.and_eq_true] at hConst
            cases hAbi : abiKind? constDecl.type with
            | error _ => simp [hAbi] at hConst
            | ok k? =>
                cases k? with
                | none => simp [hAbi] at hConst
                | some k =>
                    simp only [hAbi, bne_iff_ne] at hConst
                    unfold effectiveDeclarationResultKind? at hTargetEff
                    simp only [hAbi, hTV, Bind.bind, Option.bind, pure] at hTargetEff
                    by_cases hT : (k != .tobject) = true
                    · simp only [hT, ↓reduceIte, Option.some.injEq] at hTargetEff
                      exact hTargetEff ▸ hConst.2
                    · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hTargetEff
                      have hKT : k = .tobject := by cases k <;> simp at hT <;> rfl
                      subst hKT
                      split at hTargetEff
                      · split at hTargetEff
                        · rename_i actual _
                          by_cases hR : actual.refines .tobject = true
                          · simp only [hR, ↓reduceIte, Option.some.injEq] at hTargetEff
                            rw [← hTargetEff]
                            cases actual <;> simp [AbiKind.refines] at hR <;> nofun
                          · simp only [hR, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hTargetEff
                            rw [← hTargetEff]; nofun
                        · simp only [Option.some.injEq] at hTargetEff
                          rw [← hTargetEff]; nofun
                      · simp only [Option.some.injEq] at hTargetEff
                        rw [← hTargetEff]; nofun
          obtain ⟨d0, _, hRows0, _, _, _, hModEq0⟩ := lowerWithClosureTargetFilter_ok_iff.mp hLow
          have hRows0L := congrArg (Functor.map Array.toList) hRows0
          rw [Array.toList_filterMapM] at hRows0L
          have hFnInDecl : fn ∈ d0 := by
            obtain ⟨opt, hOpt, hInD⟩ := (list_filterMapM_mem_inv hRows0L).2 constDecl
              (Array.mem_toList_iff.mpr hConstMem)
            simp only [Option.map_none] at hOpt
            rw [hTargetLow] at hOpt; cases hOpt
            exact Array.mem_toList_iff.mp (hInD fn rfl)
          have hDeclFind : d0.find? (·.name == name) = some fn := by
            have hNodupFn : (raw.functions.map (·.name)).toList.Nodup := by
              have hSh := validateModuleShape_of_validateModule hValid
              rw [validateModuleShape_eq_spec] at hSh
              unfold validateModuleShapeSpec at hSh
              simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hSh
              cases hD : firstDup' (raw.functions.map (·.name)) with
              | some _ => simp [hD] at hSh
              | none => exact (firstDup'_none_iff_nodup _).mp hD
            cases hFD : d0.find? (·.name == name) with
            | none =>
                exfalso
                have hBad := (Array.find?_eq_none.mp hFD) fn hFnInDecl
                simp [hFnName] at hBad
            | some fn2 =>
                have hFn2Mem : fn2 ∈ d0 := Array.mem_of_find?_eq_some hFD
                have hFn2Name : fn2.name = name :=
                  eq_of_beq (Array.find?_some (p := fun f : Fir.Wasm.Function => f.name == name) hFD)
                have hFns0 : raw.functions = d0 ++ applyFunctions program program.decls d0 := by
                  rw [hModEq0]; rfl
                have hFnInRaw : fn ∈ raw.functions := by rw [hFns0]; exact Array.mem_append_left _ hFnInDecl
                have hFn2InRaw : fn2 ∈ raw.functions := by rw [hFns0]; exact Array.mem_append_left _ hFn2Mem
                obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hFnInRaw
                obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hFn2InRaw
                have hIJ : i = j := by
                  have hPW := List.pairwise_iff_getElem.mp hNodupFn
                  by_cases hE : i = j
                  · exact hE
                  · rcases Nat.lt_or_gt_of_ne hE with hLt | hGt
                    · exfalso
                      exact hPW i j (by simpa using hi) (by simpa using hj) hLt
                        (by simp [hFnName, hFn2Name])
                    · exfalso
                      exact hPW j i (by simpa using hj) (by simpa using hi) hGt
                        (by simp [hFnName, hFn2Name])
                subst hIJ; rfl
          have hOps0 : raw.runtimeOperations =
              addDeclaredCacheOps (cachedDeclarationNames program) d0 (collectRuntimeOps raw.functions) := by
            rw [hModEq0]; rfl
          rw [hOps0]
          exact mem_addDeclaredCacheOps_iff.mpr
            (Or.inr ⟨name, hNameCached, fn, kind, hDeclFind, by rw [hResEq], hKindNe, rfl⟩)
  · exfalso
    have hNoExt : raw.imports.find? (·.declaration? == some name) = none := by
      cases hI : raw.imports.find? (·.declaration? == some name) with
      | none => rfl
      | some imp =>
          exfalso
          obtain ⟨ed, hedArr, hEdName, _, _⟩ := hExtDeclOfImp imp hI
          exact hFresh ed hedArr (hEdName.trans hFnName.symm)
    have hCallSig : raw.callSignature? (.declaration name) = some fn.signature := by
      unfold Module.callSignature?
      simp [hNoExt, hFnFind]
    rw [hCallSig] at hInitCheck
    simp only [Bool.and_eq_true, Function.signature, hAppEq, applyFunction] at hInitCheck
    have hSz := Array.isEmpty_iff_size_eq_zero.mp hInitCheck.1
    simp at hSz

/-! ## Section 4: Public Stage 2 `Covers` Theorems -/

/-- For any `ValidatedProgram`, `NamesUnique` program whose lowering and checked
tail-call elimination succeed, `CachedExport.route` succeeds on *any* requested
export list `entries` and preserves symbolic module validation. -/
theorem route_ok_of_validated
    {program : ImpureProgram} {raw lowered : Fir.Wasm.Module} {entries : Array Name}
    (hSup : ValidatedProgram program)
    (hNames : program.NamesUnique)
    (hLow : Fir.Wasm.lower program = .ok raw)
    (hTail : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered) :
    ∃ routed,
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () := by
  have ⟨raw', hLow', hImps, hExps, hInits, hOps, hFns⟩ :=
    Coverage.lowerWithTailCalls_preserves_module_tables hTail
  have hRawEq : raw' = raw := Except.ok.inj (hLow'.symm.trans hLow)
  subst raw'
  have hValLowered : validateModule lowered = .ok () :=
    Coverage.validateModule_of_lowerWithTailCalls_success hTail
  have hValRaw : validateModule raw = .ok () := by
    unfold Fir.Compiler.Contract.lowerWithTailCalls at hTail
    simp only [hLow, Except.mapError, Bind.bind, Except.bind] at hTail
    cases hTC : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls raw true with
    | error _ => simp [hTC] at hTail
    | ok res => exact Fir.Wasm.Emit.TailCall.validateInput_of_eliminateDirectSelfCalls hTC
  have hGuardRaw : AllInitializersHaveCacheGuard raw :=
    allInitializersHaveCacheGuard_of_lower hSup hNames hLow hValRaw
  have hGuardLowered : AllInitializersHaveCacheGuard lowered := by
    intro name hInit fn hFn hFnName
    rw [hFns] at hFn
    obtain ⟨rawFn, hRawFn, rfl⟩ := Array.mem_map.mp hFn
    have hShape := Coverage.tailCall_rewrite_preserves_shape rawFn
    obtain ⟨k, hRes, hOp⟩ := hGuardRaw name (hInits ▸ hInit) rawFn hRawFn (hShape.1.symm.trans hFnName)
    exact ⟨k, hShape.2.2.1.trans hRes, hOps.symm ▸ hOp⟩
  exact route_ok_of_valid_and_guard hValLowered hGuardLowered

/-- Unconditional end-to-end symbolic lowering, tail-call elimination, and
export routing coverage for every `ValidatedProgram`, `NamesUnique` program. -/
theorem routed_ok_of_validated
    {program : ImpureProgram} {entries : Array Name}
    (hSup : ValidatedProgram program)
    (hNames : program.NamesUnique) :
    ∃ raw lowered routed,
      Fir.Wasm.lower program = .ok raw ∧
      Fir.Wasm.validateModule raw = .ok () ∧
      Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered ∧
      Fir.Wasm.validateModule lowered = .ok () ∧
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () := by
  obtain ⟨raw, lowered, hLow, hValRaw, hTail, hValLow⟩ :=
    GeneralCoverage.lowerWithTailCalls_ok_of_validated hSup hNames
  obtain ⟨routed, hRoute, hValRouted⟩ :=
    route_ok_of_validated hSup hNames hLow hTail
  exact ⟨raw, lowered, routed, hLow, hValRaw, hTail, hValLow, hRoute, hValRouted⟩

/-- **Unconditional Stage 2 `Covers` coverage for `Accepted` & `ValidatedEntries`
modules:** every `Accepted`, `ValidatedEntries` module lowers, passes checked
tail-call elimination, routes all requested exports through `CachedExport.route`,
and validates at every stage, with every `e ∈ entries` exported in `routed.exports`
and defined in `routed.functions` with its original lowered signature. -/
theorem routed_ok_of_validatedEntries
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries) :
    ∃ raw lowered routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Wasm.validateModule raw = .ok () ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      Fir.Wasm.validateModule lowered = .ok () ∧
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () ∧
      (∀ e ∈ entries,
        e ∈ routed.exports ∧
        ∃ fn ∈ routed.functions, fn.name = e) := by
  have hNames := Coverage.accepted_program_names_unique hAcc
  obtain ⟨raw, lowered, routed, hLow, hValRaw, hTail, hValLow, hRoute, hValRouted⟩ :=
    routed_ok_of_validated hSup.1 hNames
  have ⟨raw', hLow', _, hTailExp, _, _, hTailFns⟩ :=
    Coverage.lowerWithTailCalls_preserves_module_tables hTail
  have hRawEq : raw' = raw := Except.ok.inj (hLow'.symm.trans hLow)
  subst raw'
  have hRouteMeta := route_preserves_metadata hRoute
  obtain ⟨_, hFM, _⟩ := lower_decls_filterMapM hLow
  have ⟨_, hFwd⟩ := list_filterMapM_mem_inv hFM
  refine ⟨raw, lowered, routed, hLow, hValRaw, hTail, hValLow, hRoute, hValRouted, ?_⟩
  intro e he
  obtain ⟨d, hdMem, hdName, code, hdVal⟩ := hSup.2.2 e he
  obtain ⟨opt, hdLow, _⟩ := hFwd d (Array.mem_toList_iff.mpr hdMem)
  obtain ⟨rawFn, hOptEq, hRawFnName, _, _, _, _, _, _⟩ := lowerDecl_code_facts hdVal hdLow
  have hRawFnMem : rawFn ∈ raw.functions :=
    Coverage.lower_success_emitted_function_member hLow hdMem (hOptEq ▸ hdLow)
  have hEInRawExp : e ∈ raw.exports := by
    have hExp := Coverage.lower_success_exported_member hLow hdMem (hOptEq ▸ hdLow)
    rwa [hRawFnName, hdName] at hExp
  have hEInRoutedExp : e ∈ routed.exports := by
    rw [hRouteMeta.2.1, hTailExp]
    exact hEInRawExp
  have hLowFnMem : (Fir.Wasm.Emit.TailCall.rewriteFunction rawFn).1 ∈ lowered.functions := by
    rw [hTailFns]
    exact Array.mem_map_of_mem hRawFnMem
  obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp hLowFnMem
  obtain ⟨hIdx', hRName, _, _⟩ := hRouteMeta.2.2.2.2.2 idx hIdx
  have hShape := Coverage.tailCall_rewrite_preserves_shape rawFn
  refine ⟨hEInRoutedExp, routed.functions[idx]'hIdx', Array.getElem_mem hIdx', ?_⟩
  rw [hRName, hAt, hShape.1, hRawFnName, hdName]

/-- Export-lookup-ready corollary directly matching `Covers`'s arguments
(`Accepted m entry`, `ValidatedEntries m.program entries`, `entry ∈ entries`),
also certifying duplicate-free `routed.exports` and that `entry` itself is
defined and exported in `routed`. -/
theorem routed_entry_export_ready_of_validated
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntry : entry ∈ entries) :
    ∃ raw lowered routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () ∧
      routed.exports.toList.Nodup ∧
      entry ∈ routed.exports ∧
      (∃ fn ∈ routed.functions, fn.name = entry) ∧
      (∀ e ∈ entries, e ∈ routed.exports ∧ ∃ fn ∈ routed.functions, fn.name = e) := by
  obtain ⟨raw, lowered, routed, hLow, _, hTail, _, hRoute, hValRouted, hAllEntries⟩ :=
    routed_ok_of_validatedEntries hAcc hSup
  have hExpNodup : routed.exports.toList.Nodup := by
    have hShape := validateModuleShape_of_validateModule hValRouted
    rw [validateModuleShape_eq_spec] at hShape
    unfold validateModuleShapeSpec at hShape
    simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hShape
    cases h1 : firstDup' (routed.functions.map (·.name)) with
    | some _ => simp [h1] at hShape
    | none =>
      simp only [h1] at hShape
      cases h2 : firstDup' routed.closureDispatch with
      | some _ => simp [h2] at hShape
      | none =>
        simp only [h2] at hShape
        cases h3 : firstDup' routed.closureDescriptors with
        | some _ => simp [h3] at hShape
        | none =>
          simp only [h3] at hShape
          split at hShape
          · cases hShape
          · by_cases h4 : runtimeOperationsValid routed routed.checkIndex.callSignature?
                routed.runtimeOperations (collectRuntimeOps routed.functions) = true
            · simp only [h4, ↓reduceIte] at hShape
              split at hShape
              · cases hShape
              · split at hShape
                · cases hShape
                · by_cases h5 : (firstDup' (routed.imports.map (·.key))).isSome = true
                  · simp [h5] at hShape
                  · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hShape
                    cases h6 : firstDup' (routed.imports.map fun i => (i.moduleName, i.itemName)) with
                    | some _ => simp [h6] at hShape
                    | none =>
                      simp only [h6] at hShape
                      cases h7 : firstDup' (routed.imports.filterMap (·.declaration?) ++
                          routed.functions.map (·.name)) with
                      | some _ => simp [h7] at hShape
                      | none =>
                        simp only [h7] at hShape
                        cases h8 : firstDup' routed.exports with
                        | some _ => simp [h8] at hShape
                        | none => exact (firstDup'_none_iff_nodup _).mp h8
            · simp [h4] at hShape
  obtain ⟨hEntryExp, hEntryFn⟩ := hAllEntries entry hEntry
  exact ⟨raw, lowered, routed, hLow, hTail, hRoute, hValRouted, hExpNodup,
    hEntryExp, hEntryFn, hAllEntries⟩

/-! Specializations to the current backend domain. -/

theorem route_ok_of_lowerWithTailCalls
    {program : ImpureProgram} {raw lowered : Fir.Wasm.Module} {entries : Array Name}
    (hSup : WasmSupported program)
    (hNames : program.NamesUnique)
    (hLow : Fir.Wasm.lower program = .ok raw)
    (hTail : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered) :
    ∃ routed,
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () :=
  route_ok_of_validated (validated_of_supported hSup) hNames hLow hTail

theorem routed_ok_of_supported
    {program : ImpureProgram} {entries : Array Name}
    (hSup : WasmSupported program)
    (hNames : program.NamesUnique) :
    ∃ raw lowered routed,
      Fir.Wasm.lower program = .ok raw ∧
      Fir.Wasm.validateModule raw = .ok () ∧
      Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered ∧
      Fir.Wasm.validateModule lowered = .ok () ∧
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () :=
  routed_ok_of_validated (validated_of_supported hSup) hNames

theorem routed_ok_of_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries) :
    ∃ raw lowered routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Wasm.validateModule raw = .ok () ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      Fir.Wasm.validateModule lowered = .ok () ∧
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () ∧
      (∀ e ∈ entries,
        e ∈ routed.exports ∧
        ∃ fn ∈ routed.functions, fn.name = e) :=
  routed_ok_of_validatedEntries hAcc (validatedEntries_of_supported hSup)

theorem routed_entry_export_ready_of_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hEntry : entry ∈ entries) :
    ∃ raw lowered routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () ∧
      routed.exports.toList.Nodup ∧
      entry ∈ routed.exports ∧
      (∃ fn ∈ routed.functions, fn.name = entry) ∧
      (∀ e ∈ entries, e ∈ routed.exports ∧ ∃ fn ∈ routed.functions, fn.name = e) :=
  routed_entry_export_ready_of_validated hAcc (validatedEntries_of_supported hSup) hEntry

end Fir.Compiler.RoutedCoverage

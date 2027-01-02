module

public import FirTalos.HostedValidate.ApplyArguments

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedValidate

open Fir.LeanIR Fir.Wasm FirTalos.HostedSteps

theorem applyClosureLocalKind {program : ImpureProgram}
    {targets : Array (Lean.Compiler.LCNF.Decl .impure)} {n : Nat} :
    findLocalKind? ((applyFunction program targets n).params.toList ++
      (applyFunction program targets n).locals.toList) applyClosureId = some .tobject := by
  simp [applyFunction, findLocalKind?]

theorem applyErasedLocalKind {program : ImpureProgram}
    {targets : Array (Lean.Compiler.LCNF.Decl .impure)} {n : Nat} :
    findLocalKind? ((applyFunction program targets n).params.toList ++
      (applyFunction program targets n).locals.toList) applyErasedId = some .erased := by
  have skip (is : List Nat) :
      findLocalKind? (is.map (fun i => (applyArgId i, AbiKind.tobject)) ++
        [(applyResultId, .tobject), (applyErasedId, .erased)]) applyErasedId = some .erased := by
    induction is with
    | nil => simp [findLocalKind?, applyResultId, applyErasedId]
    | cons i rest ih =>
      simpa [findLocalKind?, applyArgId, applyErasedId] using ih
  simp only [applyFunction, Array.toList_append, Array.toList_map, Array.toList_range]
  simpa [findLocalKind?, applyClosureId, applyErasedId] using skip (List.range n)

/-- A saturated call with leftover arguments feeds its temporary result to
the apply function for the remaining arity and stores the new result. -/
theorem strictFlow_applySuffix {prog : ImpureProgram} {raw : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {n taken : Nat}
    (hFn : fn = applyFunction prog prog.decls n)
    (hCall : physSig? raw fn (.call (.declaration (applyName (n - taken)))) =
      some (List.replicate (n - taken + 1) Wasm.ValueType.i32, [.i32]))
    (hBound : taken < n) (ls : LabelContext) :
    StrictFlow raw fn (none :: ls) [] (applyExcess n taken) [] := by
  have result : findLocalKind? (fn.params.toList ++ fn.locals.toList) applyResultId =
      some .tobject := by
    rw [hFn]
    exact applyResultLocalKind
  have args : ∀ m, taken + m ≤ n →
      StrictFlow raw fn (none :: ls) []
        ([.localGet applyResultId] ++
          (List.range m).map (fun i => .localGet (applyArgId (taken + i))))
        (List.replicate (m + 1) Wasm.ValueType.i32) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact StrictFlow.singleton_flat (pre := []) (ins := []) (outs := [.i32])
        (by simp [physSig?, result]; rfl)
    | succ m ih =>
      intro bound
      rw [List.range_succ, List.map_append, ← List.append_assoc, List.map_singleton,
        List.replicate_succ']
      have arg : findLocalKind? (fn.params.toList ++ fn.locals.toList)
          (applyArgId (taken + m)) = some .tobject := by
        rw [hFn]
        exact applyArgLocalKind (by omega)
      refine (ih (by omega)).append ?_
      simpa using (StrictFlow.singleton_flat (m := raw) (fn := fn) (ls := none :: ls)
        (pre := List.replicate (m + 1) Wasm.ValueType.i32)
        (inst := .localGet (applyArgId (taken + m))) (ins := []) (outs := [.i32])
        (by simp [physSig?, arg]; rfl))
  refine (args (n - taken) (by omega)).append ?_
  refine .flat (pre := []) hCall ?_
  exact StrictFlow.singleton_flat (pre := []) (ins := [.i32]) (outs := [])
    (by simp [physSig?, result]; rfl)

end FirTalos.HostedValidate

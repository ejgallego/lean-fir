import FirBlueprint.Targets.RcFlowTail
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Trace a compiled sequence of non-persistent `inc`/`dec` operations on one
local variable `x` through adaptation, extracting the resolved local index,
the list of runtime import call indices, the adapted continuation, and the
exact emitted `[.localGet index, .call id]` prefix. -/
theorem rcImport_trace
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {x : FVarId} {kind : AbiKind}
    {steps : List (Bool × Nat)} {k : LCNF.Code .impure} {code : Wasm.Program}
    (localCompiled : getLocal context x = .ok (.localGet x, kind))
    (adapted : CodeAdapted context sm sf labels (rcPrefix x steps k) code) :
    ∃ index ids rest,
      findFVar? (functionBindings sf) x = some index ∧
      List.Forall₂
        (fun step id =>
          callIndex? sm
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
            some id)
        steps ids ∧
      CodeAdapted context sm sf labels k rest ∧
      code = ids.flatMap (fun id => [.localGet index, .call id]) ++ rest := by
  obtain ⟨index, found, _⟩ := spec.localsAligned localCompiled
  suffices h : ∃ ids rest,
      List.Forall₂
        (fun step id =>
          callIndex? sm
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
            some id)
        steps ids ∧
      CodeAdapted context sm sf labels k rest ∧
      code = ids.flatMap (fun id => [.localGet index, .call id]) ++ rest by
    obtain ⟨ids, rest, hCalls, hRest, hCode⟩ := h
    exact ⟨index, ids, rest, found, hCalls, hRest, hCode⟩
  induction steps generalizing code with
  | nil =>
      exact ⟨[], code, .nil, adapted, rfl⟩
  | cons step tail ih =>
      rcases step with ⟨isInc, amount⟩
      cases isInc with
      | false =>
          obtain ⟨objectIndex, id, tailCode, found', _, callFound, tailAdapted, codeEq⟩ :=
            CodeAdapted.dec_eq spec.localsAligned localCompiled adapted
          cases Option.some.inj (found.symm.trans found')
          obtain ⟨ids, rest, hCalls, hRest, hTailCode⟩ := ih tailAdapted
          exact ⟨id :: ids, rest, .cons callFound hCalls, hRest, by
            simp [codeEq, hTailCode]⟩
      | true =>
          obtain ⟨objectIndex, id, tailCode, found', _, callFound, tailAdapted, codeEq⟩ :=
            CodeAdapted.inc_eq spec.localsAligned localCompiled adapted
          cases Option.some.inj (found.symm.trans found')
          obtain ⟨ids, rest, hCalls, hRest, hTailCode⟩ := ih tailAdapted
          exact ⟨id :: ids, rest, .cons callFound hCalls, hRest, by
            simp [codeEq, hTailCode]⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

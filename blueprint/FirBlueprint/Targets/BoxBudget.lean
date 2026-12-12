import FirBlueprint.Targets.AddressSpaceZero
import FirBlueprint.Targets.BoxEntry
import FirBlueprint.Targets.UnboxCriterion

/-! A validated allocating entry whose 40-byte charge can be paid,
although the universal address-space premise fails. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts

namespace FirBlueprint.Targets.AddressSpace.Writer

open UnifiedFragment.UnboxFrame.Entry (boxed prepare rootFrame)

variable {kind : BoxedScalarKind} {ctx sym fn target hosts}
  (row : ConcreteGeneratedInternalDeclaration (program kind) (declaration kind)
    ctx (body kind) sym fn target)
  (spec : ConcreteSupportedExport (program kind) ctx (body kind) sym fn target hosts name.toString)

theorem cacheEmpty (lower : lowerSupported (program kind) = .ok sym) :
    LazyCacheValidationFacts sym := by
  have result : ((lowerSupported (program kind)).toOption.map (·.initializers)) = some #[] := by
    cases kind <;> cbv
  rw [lower] at result
  have empty : sym.initializers = #[] := Option.some.inj result
  constructor
  · rw [empty]; rfl
  · intro _ h
    simp [empty] at h

def env (x : BoxedScalar) := bind [] input x.semanticValue

theorem entry (same : spec.targetFunction = row.targetFunction) {x : BoxedScalar}
    (sk : x.kind = kind) :
    LCNFEntryCondition spec rejectExternals [] 40 {} (env x)
      (initialStore sym target.wasmModule)
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) [physicalOfLane x.lane] := by
  subst kind
  have params : bindParams (declaration x.kind).params #[x.semanticValue] = .ok (env x) := rfl
  have args : ConstructorArgumentsRelated (initialWitness (closureDispatch sym) (closureDescriptors sym))
      [x.kind.abiKind] [physicalOfLane x.lane] [x.semanticValue] :=
    .cons (physicalOfLane_related (x.valueRel _)) .nil
  have inv := rootFrame row spec.adapted (cacheEmpty spec.lowered) (sources x.kind).2.1 params args
  unfold LCNFEntryCondition
  rw [same]
  exact ⟨(UnifiedFragment.generatedEntryFrame row (sources x.kind).2.1 params args).2.symm,
    inv.1.withBudget ⟨show 0 < heapBase by decide, show heapBase + 40 ≤ wordModulus by decide⟩, inv.2⟩

theorem advances (ctx : Fir.Wasm.Context) (x : BoxedScalar) (impl : ExternalImpl) (rt : RuntimeState) :
    executeStep impl (sourceCodeState ctx rt (env x) (body x.kind)) =
      .next (sourceCodeState ctx (boxed rt x).1
        (bind (env x) (binder x.kind).fvarId (boxed rt x).2)
        (.return (binder x.kind).fvarId)) := by
  simp [executeStep, coreStep, evalLetValue, lookupValue, body, binder, env, sourceCodeState,
    (prepare rt x).1, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem admitted (impl : ExternalImpl) (rt : RuntimeState) (locals : Env) :
    ConcreteStructuredCodeStepAdmission ctx sym impl spec.sourceResultKind [] rt locals 40
      (body kind) := by
  have mem := Array.mem_of_find?_eq_some spec.sourceDeclarationFound
  simp [program] at mem
  exact .directLet (.inl (.inr (selected spec.toConcreteSupportedFunction mem)))

theorem vacuity (x : BoxedScalar) :
    ∃ sym target hosts ctx fn,
      ∃ spec : ConcreteSupportedExport (program x.kind) ctx (body x.kind) sym fn target hosts name.toString,
        LCNFEntryCondition spec rejectExternals [] 40 {} (env x)
          (initialStore sym target.wasmModule)
          (initialWitness (closureDispatch sym) (closureDescriptors sym)) [physicalOfLane x.lane] ∧
        ¬ ConcreteStructuredCurrentStepAddressSpaceSafety (program x.kind) sym target hosts rejectExternals := by
  obtain ⟨supported, sym, target, hosts, lower, _, adapt, resolve⟩ := compiler x.kind
  obtain ⟨_, _, row, spec, same, _⟩ := rowExists supported lower adapt resolve
  have frame := entry row spec same (x := x) rfl
  exact ⟨_, _, _, _, _, spec, frame,
    impossible_at_entry (args := [physicalOfLane x.lane]) spec row.contextCaches frame.2
      (advances _ x _ {}) (admitted spec _ _ _) (by decide)⟩

end FirBlueprint.Targets.AddressSpace.Writer

import FirBlueprint.Targets.UnboxFinite

/-! A related, validated root that steps successfully but admits no
structured step, under every specification of successful externals. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry

theorem rejects (spec : ExternalSpec) : rejectExternals.Implements spec := by
  intro _ _ _ h
  contradiction

theorem ownershipFrame {p d ctx code sym fn target kinds args values sourceEnv w runtime} {st : Wasm.Store Host}
    (row : ConcreteGeneratedInternalDeclaration p d ctx code sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (bound : bindParams d.params values = .ok sourceEnv)
    (represented : ConstructorArgumentsRelated w kinds.toList args values.toList)
    (rt : ConcreteRuntimeRel st.host.runtime w runtime)
    (clear : st.host.failure? = none)
    (tables : ClosureTablesAgree st w)
    (space : st.host.runtime.heap.AddressSpaceBudget 0) :
    ConcreteReuseCapacityPureExternalOwnershipFrame fn rejectExternals [] 0 runtime sourceEnv
      st (row.targetFunction.toLocals args) w := by
  obtain ⟨entry, count⟩ := generatedEntryFrame row known bound represented
  have rel : StateRelated fn runtime sourceEnv st (row.targetFunction.toLocals args) w :=
    ⟨rt, clear, entry.related⟩
  refine ⟨⟨⟨rel.withEmptyReuseCapacity, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, tables.descriptors⟩
  · intro _ _ _ _ h
    cases h
  · obtain ⟨params, locals, _⟩ := function_preserves_signature row.functionAdapted
    simp [Wasm.Function.numParams, params] at count
    simp [ConcreteLocalFrameAligned, Wasm.Function.toLocals, locals, count]
  · exact space
  · intro _ _ _ _ _ _ _ _ _ _ h
    contradiction
  · intro _ _ _ _ _ _ _ _ _ _ h
    contradiction
  · intro _ _ _ _ _ _ _ _ h
    contradiction

/-- Build the actual production cache, ownership, frame, global and
external invariants from a generated row with represented parameters. -/
theorem rootFrame {p d ctx code sym fn target kinds args values sourceEnv}
    (row : ConcreteGeneratedInternalDeclaration p d ctx code sym fn target)
    (adapted : FirTalos.adapt sym = .ok target)
    (cache : LazyCacheValidationFacts sym)
    (known : declarationParameterKinds? p d = some kinds)
    (bound : bindParams d.params values = .ok sourceEnv)
    (represented : ConstructorArgumentsRelated
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) kinds.toList args values.toList) :
    ConcreteReuseCapacityCacheAbiFrame ctx sym fn rejectExternals [] 0 {} sourceEnv
      (initialStore sym target.wasmModule) (row.targetFunction.toLocals args)
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) := by
  refine ⟨ConcreteReuseCapacityCacheFrame.adaptedInitial ?_ cache adapted ⟨rfl, rfl⟩,
    ClosureAllocationsAbiAligned.initial _ _ _⟩
  exact ownershipFrame row known bound represented
    (ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)) rfl ⟨rfl, rfl⟩
    ⟨show 0 < heapBase by decide, show heapBase + 0 ≤ wordModulus by decide⟩

def seven : Value := .object (.tagged 7)

/-- The actual UInt32 unbox export has a validated root on the immediate
input seven. Its first let advances, forcing the impossible admission. -/
theorem noAdmission {sym target hosts}
    (supported : WasmSupported (program .uint32))
    (lower : lowerSupported (program .uint32) = .ok sym)
    (adapted : FirTalos.adapt sym = .ok target)
    (resolved : resolveHosts sym = .ok hosts) :
    ¬ ConcreteStructuredCompilerCurrentStepAdmission (program .uint32)
      sym target hosts rejectExternals := by
  intro admission
  obtain ⟨ctx, fn, row, spec, same, _⟩ := rowExists supported lower adapted resolved
  let st := initialStore sym target.wasmModule
  let w := initialWitness (closureDispatch sym) (closureDescriptors sym)
  have bound : bindParams (declaration .uint32).params #[seven] = .ok (env seven) := rfl
  have represented : ConstructorArgumentsRelated w [.tobject] [.i32 15] [seven] :=
    .cons (.word32 (.tobject (.tagged (.immediate 7 (by decide))))) .nil
  have inv : ConcreteReuseCapacityCacheAbiFrame ctx sym fn rejectExternals [] 0 {} (env seven)
      st (spec.targetFunction.toLocals [.i32 15]) w := by
    rw [same]
    exact rootFrame row adapted (cacheEmpty lower) (sources .uint32).2.1 bound represented
  have validated := spec.validatedCodeRoot (parameters := [.i32 15]) row.contextCaches inv
  have step : executeStep rejectExternals (sourceCodeState ctx {} (env seven) (body .uint32)) =
      .next (sourceCodeState ctx {}
        (bind (env seven) (binder .uint32).fvarId (.scalar (.uint32 7)))
        (.return (binder .uint32).fvarId)) := rfl
  obtain ⟨_, admitted⟩ := admission.code spec.toConcreteSupportedFunction rfl validated step
  exact excludedStep (decl := binder .uint32) (id := input) rfl admitted

theorem counterexample (spec : ExternalSpec) :
    ∃ sym target hosts,
      lowerSupported (program .uint32) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      rejectExternals.Implements spec ∧
      ConcreteStructuredCurrentStepFiniteRuntimeSafety (program .uint32) sym target hosts rejectExternals ∧
      ¬ ConcreteStructuredCompilerCurrentStepAdmission (program .uint32) sym target hosts rejectExternals := by
  obtain ⟨supported, sym, target, hosts, lower, valid, adapt, resolve⟩ := compiler .uint32
  exact ⟨_, _, _, lower, valid, adapt, resolve, rejects spec, finite lower,
    noAdmission supported lower adapt resolve⟩

end FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry

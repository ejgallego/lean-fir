import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A compiler-generated internal declaration whose body is a direct return
resolves its local index and physical result through `CodeAdapted.return_eq`
and `StateRelated.resolve`, yielding both physical value refinement and a
complete `DeclarationBodyWP` in every context that gives the same
lookup for the returned variable. Other locals, joins and caches
play no part in this instruction. -/
theorem adapted_parameter_return
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {id : FVarId}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {target : AdaptedModule}
    {kind : AbiKind} {rt : RuntimeState} {env : Env} {v : Value}
    {st : Wasm.Store Host} {args : List Wasm.Value} {w : RefinementWitness}
    (row : ConcreteGeneratedInternalDeclaration p d ctx (.return id) sm sf target)
    (localCompiled : Fir.Wasm.getLocal ctx id = .ok (.localGet id, kind))
    (sourceLookup : lookup env id = some v)
    (stateRelated : StateRelated sf rt env st (row.targetFunction.toLocals args) w)
    (arity : row.targetFunction.numParams = args.length)
    (hosts : Wasm.HostEnv Host) :
    ∃ physical,
      PhysicalValueRel w kind physical v ∧
        ∀ run : Fir.Wasm.Context, getLocal run id = getLocal ctx id →
          DeclarationBodyWP run sm sf target.wasmModule hosts rt env (.return id)
            row.targetFunction st st w args.reverse physical := by
  obtain ⟨actualKind, resultIndex, actualCompiled, resultFound, kindAt, bodyEq⟩ :=
    CodeAdapted.return_eq row.localsAligned row.bodyAdapted
  rw [localCompiled] at actualCompiled
  have kindEq : kind = actualKind :=
    (Prod.mk.inj (Except.ok.inj actualCompiled)).2
  subst actualKind
  obtain ⟨physical, targetLookup, valueRelated⟩ :=
    stateRelated.resolve sourceLookup resultFound kindAt
  refine ⟨physical, valueRelated, ?_⟩
  intro run same
  refine ⟨by simpa using arity.symm, row.singleResult,
    row.targetBody, row.targetBodyEq, ?_⟩
  rw [bodyEq, List.reverse_reverse]
  exact codeWP_return_to_exactControlPost (same.trans localCompiled) resultFound kindAt
    sourceLookup stateRelated targetLookup

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

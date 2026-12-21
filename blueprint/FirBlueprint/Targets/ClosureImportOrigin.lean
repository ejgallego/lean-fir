import Batteries.Tactic.OpenPrivate
import FirTalos.ConcreteRuntimeAlignment
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Every runtime call index in a lowered symbolic module comes from a runtime
operation collected from that module's lowered functions, never from an external
declaration import. -/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open FirTalos (callIndex?)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private exceptListFilterMapM_source_of_mem externalImport_declaration?
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

/-- Read the function rows and the two import segments from the same
lowering, with or without an early target filter. -/
theorem lowerWithClosureTargetFilter_parts
    {program : Fir.LeanIR.ImpureProgram}
    {closureTargets? : Option (Array Name)}
    {sm : Fir.Wasm.Module}
    (lowered : Fir.Wasm.lowerWithClosureTargetFilter program closureTargets? = .ok sm) :
    program.decls.filterMapM
        (Fir.Wasm.lowerDeclWithClosureCandidates program
          (Fir.Wasm.cachedDeclarationNames program)
          (closureTargets?.map fun names =>
            program.decls.filter fun target => names.contains target.name)) =
      .ok sm.functions ∧
    ∃ externalImports,
      sm.imports =
          (Fir.Wasm.collectRuntimeOps sm.functions).mapIdx
              Fir.Wasm.runtimeImport ++ externalImports ∧
        (program.decls.toList.filterMapM (fun declaration =>
            match declaration.value with
            | .extern _ => do
                match Fir.Wasm.externalImport declaration with
                | .ok import_ => return some import_
                | .error error => throw (Fir.Wasm.CompileError.abi error)
            | .code _ => pure none) :
          Except Fir.Wasm.CompileError (List Fir.Wasm.Import)) =
            .ok externalImports.toList := by
  unfold Fir.Wasm.lowerWithClosureTargetFilter at lowered
  dsimp only [Bind.bind, Except.bind] at lowered
  cases functionsEq :
      program.decls.filterMapM
          (Fir.Wasm.lowerDeclWithClosureCandidates program
            (Fir.Wasm.cachedDeclarationNames program)
            (closureTargets?.map fun names =>
              program.decls.filter fun target => names.contains target.name)) with
  | error error =>
      rw [functionsEq] at lowered
      contradiction
  | ok functions =>
      rw [functionsEq] at lowered
      dsimp only at lowered
      by_cases operations :
          (Fir.Wasm.collectRuntimeOps functions).all
              Fir.Wasm.RuntimeOp.abiWellFormed = true
      · simp only [operations, ↓reduceIte] at lowered
        split at lowered
        · contradiction
        · rename_i externalImports externalEq
          simp only [pure, Except.pure, Except.ok.injEq] at lowered
          subst sm
          refine ⟨rfl, externalImports, rfl, ?_⟩
          have members := congrArg (Array.toList <$> ·) externalEq
          rw [Array.toList_filterMapM] at members
          exact members
      · simp only [operations, throw, throwThe, MonadExceptOf.throw] at lowered
        contradiction

/-- Any runtime operation resolved by `callIndex?` in a lowered symbolic module
belongs to `collectRuntimeOps sm.functions`. -/
theorem runtimeOperation_of_callIndex
    {program : Fir.LeanIR.ImpureProgram} {filter : Option (Array Name)}
    {sm : Fir.Wasm.Module}
    {operation : RuntimeOp}
    {id : Nat}
    (lowered : Fir.Wasm.lowerWithClosureTargetFilter program filter = .ok sm)
    (found : callIndex? sm (.runtime operation) = some id) :
    operation ∈ collectRuntimeOps sm.functions := by
  obtain ⟨imp, impAt, impKey⟩ := runtimeImport_at_of_callIndex found
  obtain ⟨inBounds, impEq⟩ := Array.getElem?_eq_some_iff.mp impAt
  have impMem : imp ∈ sm.imports := by
    rw [← impEq]
    exact Array.getElem_mem inBounds
  obtain ⟨_, externalImports, importsEq, externalMappedList⟩ :=
    lowerWithClosureTargetFilter_parts lowered
  rw [importsEq] at impMem
  rcases Array.mem_append.mp impMem with runtimeMember | externalMember
  · obtain ⟨opIdx, opInBounds, runtimeEq⟩ :=
      Array.exists_of_mem_mapIdx runtimeMember
    rw [← runtimeEq] at impKey
    simp only [Fir.Wasm.runtimeImport, ImportKey.runtime.injEq] at impKey
    rw [← impKey]
    exact Array.getElem_mem opInBounds
  · exfalso
    have externalMemberList : imp ∈ externalImports.toList := by
      simpa using externalMember
    obtain ⟨externalDeclaration, _, selected⟩ :=
      exceptListFilterMapM_source_of_mem externalMappedList externalMemberList
    cases externalValue : externalDeclaration.value with
    | code _ =>
        simp [externalValue, pure, Except.pure] at selected
    | extern _ =>
        cases importedEq : Fir.Wasm.externalImport externalDeclaration with
        | error _ =>
            simp [externalValue, importedEq] at selected
        | ok extImp =>
            simp only [externalValue, importedEq, pure, Except.pure,
              Except.ok.injEq, Option.some.injEq] at selected
            subst extImp
            have decl := externalImport_declaration? importedEq
            simp [Fir.Wasm.Import.declaration?, impKey] at decl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

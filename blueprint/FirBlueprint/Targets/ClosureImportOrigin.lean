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

/-- Any runtime operation resolved by `callIndex?` in a lowered symbolic module
belongs to `collectRuntimeOps sm.functions`. -/
theorem runtimeOperation_of_callIndex
    {program : Fir.LeanIR.ImpureProgram}
    {sm : Fir.Wasm.Module}
    {operation : RuntimeOp}
    {id : Nat}
    (lowered : Fir.Wasm.lower program = .ok sm)
    (found : callIndex? sm (.runtime operation) = some id) :
    operation ∈ collectRuntimeOps sm.functions := by
  obtain ⟨imp, impAt, impKey⟩ := runtimeImport_at_of_callIndex found
  obtain ⟨inBounds, impEq⟩ := Array.getElem?_eq_some_iff.mp impAt
  have impMem : imp ∈ sm.imports := by
    rw [← impEq]
    exact Array.getElem_mem inBounds
  obtain ⟨externalImports, importsEq, externalMappedArray⟩ :=
    LoweredInternalDeclaration.imports_of_lower lowered
  rw [importsEq] at impMem
  rcases Array.mem_append.mp impMem with runtimeMember | externalMember
  · obtain ⟨opIdx, opInBounds, runtimeEq⟩ :=
      Array.exists_of_mem_mapIdx runtimeMember
    rw [← runtimeEq] at impKey
    simp only [Fir.Wasm.runtimeImport, ImportKey.runtime.injEq] at impKey
    rw [← impKey]
    exact Array.getElem_mem opInBounds
  · exfalso
    have externalMappedList := congrArg (Array.toList <$> ·) externalMappedArray
    rw [Array.toList_filterMapM] at externalMappedList
    change _ = Except.ok externalImports.toList at externalMappedList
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

import FirBlueprint.Targets.PapCheckTable
import FirBlueprint.Targets.PapCheckHosts
import FirBlueprint.Targets.PapCheckResolve
import FirBlueprint.Targets.PapPhysicalLayout

/-! Host-environment prefix alignment and physical host-call equality between
the filtered pair layout (`filteredPhysical q b`, `filteredHosts`) and the
ordinary layout (`q.physicalModule body`, `ordinaryHosts`), for arbitrary
`q : PairProgram.Invocation` without any width premise. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem pairModule_imports_getElem?_eq (q : PairProgram.Invocation)
    {idx : Nat} (hIdx : idx < (pairModule q).imports.size) :
    (pairModule q).imports[idx]? = q.symbolicModule.imports[idx]? := by
  obtain ⟨tail, hEq⟩ := pairModule_imports_isPrefix q
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, ← hEq]
  exact (List.getElem?_append_left (by simpa using hIdx)).symm

private theorem isPrefix_of_getElem?_eq {α : Type _} {xs ys : List α}
    (hAt : ∀ i < xs.length, xs[i]? = ys[i]?) :
    xs <+: ys := by
  have hTake : xs = ys.take xs.length := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < xs.length
    · rw [List.getElem?_take_of_lt hi, hAt i hi]
    · have hGe : xs.length ≤ i := Nat.le_of_not_lt hi
      rw [List.getElem?_eq_none hGe,
        List.getElem?_eq_none (Nat.le_trans (List.length_take_le xs.length ys) hGe)]
  exact ⟨ys.drop xs.length,
    (congrArg (· ++ ys.drop xs.length) hTake).trans (List.take_append_drop xs.length ys)⟩

/-- The physical import declarations of `filteredPhysical q b` form an exact
prefix of those of `q.physicalModule body`. -/
theorem filteredPhysical_imports_isPrefix
    (q : PairProgram.Invocation) (b body : Wasm.Program) :
    (filteredPhysical q b).imports <+: (q.physicalModule body).imports := by
  obtain ⟨tail, hEq⟩ := pairModule_imports_isPrefix q
  refine ⟨tail.map FirTalos.importDecl, ?_⟩
  simp only [filteredPhysical, physicalModule, ← List.map_append, hEq]

/-- For every retained import slot `idx < (pairModule q).imports.size`, the
physical import declaration in `filteredPhysical q b` agrees identically with
that in `q.physicalModule body`. -/
theorem filteredPhysical_imports_getElem?_eq
    (q : PairProgram.Invocation) (b body : Wasm.Program)
    {idx : Nat} (hIdx : idx < (pairModule q).imports.size) :
    (filteredPhysical q b).imports[idx]? = (q.physicalModule body).imports[idx]? := by
  simp only [filteredPhysical, physicalModule, List.getElem?_map, Array.getElem?_toList,
    pairModule_imports_getElem?_eq q hIdx]

/-- For every retained import slot `idx < (pairModule q).imports.size`, the
resolved concrete host environment of `pairModule q` selects the exact same
host function as that of `q.symbolicModule`. -/
theorem filteredHosts_env_funcs_getElem?_eq
    (q : PairProgram.Invocation)
    {filteredHosts ordinaryHosts : ResolvedHosts}
    (hFilt : FirTalos.Concrete.resolveHosts (pairModule q) = .ok filteredHosts)
    (hOrd : FirTalos.Concrete.resolveHosts q.symbolicModule = .ok ordinaryHosts)
    {idx : Nat} (hIdx : idx < (pairModule q).imports.size) :
    filteredHosts.env.funcs[idx]? = ordinaryHosts.env.funcs[idx]? := by
  have hIdxOps : idx < (pairModule q).runtimeOperations.size := by
    simpa [pairModule] using hIdx
  let op := (pairModule q).runtimeOperations[idx]'hIdxOps
  have hImpFilt : (pairModule q).imports[idx]? = some (runtimeImport idx op) := by
    rw [Array.getElem?_eq_getElem hIdx]
    simp [pairModule, op]
  have hImpOrd : q.symbolicModule.imports[idx]? = some (runtimeImport idx op) :=
    (pairModule_imports_getElem?_eq q hIdx).symm.trans hImpFilt
  obtain ⟨hostF, hAtF, hFnF, _⟩ :=
    FirTalos.Concrete.resolveHosts_runtime_at (operation := op) hFilt hImpFilt rfl
  obtain ⟨hostO, hAtO, hFnO, _⟩ :=
    FirTalos.Concrete.resolveHosts_runtime_at (operation := op) hOrd hImpOrd rfl
  have hFnEq : hostF.function = hostO.function :=
    Option.some.inj (hFnF.symm.trans hFnO)
  simp only [ResolvedHosts.env, List.getElem?_map, hAtF, hAtO, Option.map_some, hFnEq]

/-- The resolved host-function table `filteredHosts.env.funcs` for
`pairModule q` is an exact list prefix of `ordinaryHosts.env.funcs` for
`q.symbolicModule`. -/
theorem filteredHosts_env_funcs_isPrefix
    (q : PairProgram.Invocation)
    {filteredHosts ordinaryHosts : ResolvedHosts}
    (hFilt : FirTalos.Concrete.resolveHosts (pairModule q) = .ok filteredHosts)
    (hOrd : FirTalos.Concrete.resolveHosts q.symbolicModule = .ok ordinaryHosts) :
    filteredHosts.env.funcs <+: ordinaryHosts.env.funcs := by
  have hLenFilt : filteredHosts.env.funcs.length = (pairModule q).imports.size := by
    simp only [ResolvedHosts.env, List.length_map,
      FirTalos.Concrete.resolveHosts_preserves_import_count hFilt]
  apply isPrefix_of_getElem?_eq
  intro idx hIdx
  exact filteredHosts_env_funcs_getElem?_eq q hFilt hOrd (hLenFilt ▸ hIdx)

/-- For every retained import slot `idx < (pairModule q).imports.size` and
arbitrary `fuel`, `st`, `stack` (including traps, failures, throws, or
insufficient operands), executing the physical host call in
`filteredPhysical q b` under `filteredHosts.env` produces the exact same
`Wasm.Result` as in `q.physicalModule body` under `ordinaryHosts.env`. -/
theorem filteredPhysical_run_import_eq
    (q : PairProgram.Invocation) (b body : Wasm.Program)
    {filteredHosts ordinaryHosts : ResolvedHosts}
    (hFilt : FirTalos.Concrete.resolveHosts (pairModule q) = .ok filteredHosts)
    (hOrd : FirTalos.Concrete.resolveHosts q.symbolicModule = .ok ordinaryHosts)
    {idx : Nat} (hIdx : idx < (pairModule q).imports.size)
    (fuel : Nat) (st : Wasm.Store Host) (stack : List Wasm.Value) :
    Wasm.run fuel (filteredPhysical q b) idx st stack filteredHosts.env =
      Wasm.run fuel (q.physicalModule body) idx st stack ordinaryHosts.env := by
  have hLen : idx < (filteredPhysical q b).imports.length := by
    simpa [filteredPhysical] using hIdx
  have hFiltImp :
      (filteredPhysical q b).imports[idx]? =
        some ((filteredPhysical q b).imports[idx]'hLen) :=
    List.getElem?_eq_getElem hLen
  have hOrdImp :
      (q.physicalModule body).imports[idx]? =
        some ((filteredPhysical q b).imports[idx]'hLen) :=
    (filteredPhysical_imports_getElem?_eq q b body hIdx).symm.trans hFiltImp
  have hFnEq : filteredHosts.env.funcs[idx]? = ordinaryHosts.env.funcs[idx]? :=
    filteredHosts_env_funcs_getElem?_eq q hFilt hOrd hIdx
  simp only [Wasm.run, hFiltImp, hOrdImp, hFnEq]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

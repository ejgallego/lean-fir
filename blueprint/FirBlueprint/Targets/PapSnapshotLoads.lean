import FirBlueprint.Targets.PapSnapshotField
import FirBlueprint.Targets.PapTypedEntry
import FirTalos.ConcreteRuntimeAlignment
import FirTalos.ConcreteSupportedPipeline
import FirTalos.ConcreteStructuredSimulation

/-!
# Assemble the generated capture prefix from a saved application

The compiler emits a zero for an erased slot. For every other slot it
resolves a projection import. The saved lanes and source types determine
the argument relation. Only adapter and host resolution facts are needed
from the target module, so the proof applies after filtering.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {labels : LabelContext}
  {m : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {st : Wasm.Store Host} {ls : Wasm.Locals} {w : RefinementWitness}
  {app : ClosureApplication} {addr : Word32} {d : LCNF.Decl .impure}
  {ks kinds : Array AbiKind} {caps : Array Value} {code : Wasm.Program}
  {closureId : FVarId} {ci : Nat}

private theorem assembleField {i : Nat} {k : AbiKind} {v : Value}
    (adapted : FirTalos.adapt sm = .ok m)
    (resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts)
    (closure : findFVar? (functionBindings sf) closureId = some ci)
    (read : ls.get ci = some (.i32 (UInt32.ofNat addr.value)))
    (saved : st.host.closureApplication? = some app)
    (related : ClosureApplicationRel w app addr d.name ks.size kinds caps)
    (clear : clearFailure st = st)
    (expected : ks[i]? = some k) (value : caps[i]? = some v)
    (typed : SemanticValueAtAbi k v)
    (numeric : instructions sm sf labels
      (compileFixedClosureField closureId d ks.size caps.size ks i) = .ok code) :
    ∃ x, ClosureArgumentAssembly m.wasmModule hosts.env code [x] st ls ∧
      StructuredWasmFlatProgram m.wasmModule code ∧ PhysicalValueRel w k x v := by
  by_cases erased : k = .erased
  · subst k
    cases typed
    have eq : code = [.const 0] := by
      simpa [compileFixedClosureField, expected, instructions, instruction, Bind.bind,
        Except.bind, pure, Except.pure] using numeric.symm
    subst code
    exact ⟨_, .erased .nil, .cons (.atomic (by trivial)) .nil, .word32 .erased⟩
  obtain ⟨lane, _, step, val⟩ := snapshot_field saved related value typed
  unfold functionBindings at closure
  cases index : callIndex? sm (.runtime (.closureProj d.name ks.size caps.size i
      (closureProjectionKind k))) with
  | none =>
    simp [compileFixedClosureField, expected, instructions, instruction, closure,
      index, Bind.bind, Except.bind, pure, Except.pure] at numeric
  | some id =>
    have eq : code = [.localGet ci, .call id] := by
      simpa [compileFixedClosureField, expected, erased, instructions, instruction, closure,
        index, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure] using numeric.symm
    subst code
    obtain ⟨imp, found, bound, law, inputs, outputs⟩ :=
      concreteRuntimeCallsAligned_ofPipeline adapted resolved index
    exact ⟨_, .closureProj read found (resolveHosts_satisfy_of_adapt adapted resolved)
      bound law inputs outputs step clear .nil,
      .cons (.atomic (by trivial)) (.cons (.importedCall found) .nil), val⟩

open private typed_index from FirBlueprint.Targets.PapTypedEntry

/-- Assemble every captured operand in source order. The physical row is
related at the parameter kinds and its numeric code has no internal call. -/
theorem assembleCaptures
    (adapted : FirTalos.adapt sm = .ok m)
    (resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts)
    (closure : findFVar? (functionBindings sf) closureId = some ci)
    (read : ls.get ci = some (.i32 (UInt32.ofNat addr.value)))
    (saved : st.host.closureApplication? = some app)
    (related : ClosureApplicationRel w app addr d.name ks.size kinds caps)
    (clear : clearFailure st = st)
    (typed : SemanticValuesAtAbi (ks.extract 0 caps.size).toList caps.toList)
    (numeric : instructions sm sf labels
      (compileFixedClosureFields closureId d ks.size caps.size ks) = .ok code) :
    ∃ vs, ClosureArgumentAssembly m.wasmModule hosts.env code vs st ls ∧
      StructuredWasmFlatProgram m.wasmModule code ∧
      ConstructorArgumentsRelated w (ks.extract 0 caps.size).toList vs caps.toList := by
  have fits : caps.size ≤ ks.size := by
    have len := typed.length
    simp only [Array.length_toList, Array.size_extract, Nat.sub_zero] at len
    omega
  have build (n : Nat) (le : n ≤ caps.size) {out : Wasm.Program}
      (comp : instructions sm sf labels
        ((List.range n).flatMap (compileFixedClosureField closureId d ks.size caps.size ks)) =
          .ok out) :
      ∃ vs, ClosureArgumentAssembly m.wasmModule hosts.env out vs st ls ∧
        StructuredWasmFlatProgram m.wasmModule out ∧
        ConstructorArgumentsRelated w (ks.toList.take n) vs (caps.toList.take n) := by
    induction n generalizing out with
    | zero =>
      have eq : out = [] := by simpa [instructions, pure, Except.pure] using comp.symm
      subst out
      exact ⟨[], .nil, .nil, .nil⟩
    | succ n ih =>
      have lt : n < caps.size := le
      have hk : n < ks.size := lt.trans_le fits
      have ty : SemanticValueAtAbi ks[n] caps[n] := by
        have idx := typed_index typed n (by rw [typed.length, Array.length_toList]; exact lt)
        simpa [Array.getElem_extract] using idx
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at comp
      obtain ⟨left, right, start, last, rfl⟩ := instructions_append_eq_ok comp
      obtain ⟨vs, assembled, flat, values⟩ := ih lt.le start
      obtain ⟨v, load, shape, val⟩ := assembleField adapted resolved closure read
        saved related clear (Array.getElem?_eq_getElem hk) (Array.getElem?_eq_getElem lt) ty last
      refine ⟨vs ++ [v], assembled.append load, StructuredWasmFlatProgram.append flat shape, ?_⟩
      rw [List.take_succ_eq_append_getElem (by simpa using hk),
        List.take_succ_eq_append_getElem (by simpa using lt)]
      exact values.append (.cons val .nil)
  have full : caps.toList.take caps.size = caps.toList :=
    List.take_of_length_le (by simp)
  simpa [Array.toList_extract, List.extract_eq_take_drop, full] using
    build caps.size (le_refl _) numeric

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

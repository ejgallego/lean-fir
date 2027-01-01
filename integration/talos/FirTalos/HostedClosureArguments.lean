module

public import FirTalos.HostedClosureSite

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

/-- Source arguments of a closure application are wasm32 object lanes. The
compiler's emitted operand sequence can therefore use the generic word-load
segment without converting or reordering the values. -/
theorem closureApplyArgumentWords
    {m : AddrMap} {ctx : Fir.Wasm.Context}
    {raw : Array Spec.Arg} {code : List Fir.Wasm.Instruction}
    {kinds : Array AbiKind} {sc : Spec.Scope .bits32}
    {locals : FVarId → Option ConcreteValue} {xs : Array (Spec.Value .bits32)}
    (compiled : compileArgs ctx raw = .ok (code, kinds))
    (read : ReadsLocals m sc locals raw)
    (mapped : raw.mapM sc.arg = .ok xs)
    (objects : ∀ v ∈ xs, v.matchesType .tobject = true) :
    ∃ fields : List Word32,
      fields = (xs.map (wordOf m)).toList ∧
      code = (raw.map operand).toList ∧
      fields.length = raw.size ∧
      TraceRel (Loads locals) code.toArray (fields.map ConcreteValue.word32).toArray ∧
      TraceRel (SpecValueRel m) (fields.map ConcreteValue.word32).toArray xs := by
  obtain ⟨xsSize, fieldSize, loads, words⟩ := read.fields mapped objects
  let fields := (xs.map (wordOf m)).toList
  have codeEq := (Fir.Wasm.Concrete.SpecHeap.compileArgs_shape compiled).1
  have canonicalLoads :
      TraceRel (Loads locals) code.toArray (fields.map ConcreteValue.word32).toArray := by
    simpa [codeEq, fields, ← Array.toList_map, Array.toArray_toList] using loads
  have canonicalValues : TraceRel (SpecValueRel m)
      (fields.map ConcreteValue.word32).toArray xs := by
    refine ⟨by simp [fields, xsSize], ?_⟩
    intro i hiArgs hiXs
    have atXs : xs[i]? = some xs[i] := Array.getElem?_eq_getElem hiXs
    obtain ⟨word, atField, objectRel⟩ := words i xs[i] atXs
    have atCanonical : fields.toArray[i]? = some (wordOf m xs[i]) := by
      simp [fields, hiXs]
    have wordEq : word = wordOf m xs[i] := by
      rw [atCanonical] at atField
      exact (Option.some.inj atField).symm
    subst word
    simpa [fields, hiXs] using objectRel.toValueRel
  exact ⟨fields, rfl, codeEq, fieldSize, canonicalLoads, canonicalValues⟩

end FirTalos.HostedSteps

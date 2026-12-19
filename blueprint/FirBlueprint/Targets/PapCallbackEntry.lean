import FirBlueprint.Targets.PapResumeIndex
import FirBlueprint.Targets.PapNumericPrefix

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {prog : Fir.LeanIR.ImpureProgram} {name : Name}
  {d : LCNF.Decl .impure} {ks : Array AbiKind} {result : AbiKind}
  {sm : Fir.Wasm.Module} {m : AdaptedModule} {filter : Option (Array Name)}
  {idx : Nat} {w : RefinementWitness} {caps actual : Array Value}
  {env : Wasm.HostEnv Host} {st : Wasm.Store Host}
  {captured args : List Wasm.Value} {ls : Wasm.Locals} {supplied rest : Wasm.Program}
  {frames : List StructuredWasmFrame}

/-- After the captured row is on the stack, evaluate the supplied
operands and enter the callback selected in this module. The ABI
derivation uses the semantic typing of the full source argument row.
No assumption on the body's execution or on the caller's suffix. -/
theorem enterCallback
    (unique : prog.NamesUnique)
    (source : prog.findDecl? name = some d)
    (distinct : (d.params.map (·.fvarId)).toList.Nodup)
    (known : declarationParameterKinds? prog d = some ks)
    (output : effectiveDeclarationResultKind? d = some result)
    (lowered : lowerWithClosureTargetFilter prog filter = .ok sm)
    (adapted : FirTalos.adapt sm = .ok m)
    (index : findFunctionTarget? sm d.name = some idx)
    {left right : List AbiKind}
    (typed : SemanticValuesAtAbi ks.toList (caps ++ actual).toList)
    (headRow : ConstructorArgumentsRelated w left captured caps.toList)
    (ready : ConstructorArgsReady ls supplied args)
    (suffix : ConstructorArgumentsRelated w right args actual.toList) :
    ∃ sf ∈ sm.functions, sf.name = d.name ∧
      sf.params.toList = (d.params.toList.zip ks.toList).map (fun p => (p.1.fvarId, p.2)) ∧
      sf.results = #[result] ∧ ∃ fn, FirTalos.function sm sf = .ok fn ∧
        m.wasmModule.imports.length ≤ idx ∧
        m.wasmModule.funcs[idx - m.wasmModule.imports.length]? = some fn ∧
        fn.numParams = ks.size ∧ fn.results.length = 1 ∧
        ConstructorArgumentsRelated w ks.toList (captured ++ args) (caps ++ actual).toList ∧
        FinitePath (StructuredWasmStep m.wasmModule env) (supplied.length + 1)
          ⟨st, .running {ls with values := captured.reverse ++ ls.values}
            (supplied ++ .call idx :: rest), frames⟩
          ⟨st, .running (fn.toLocals (captured ++ args)) fn.body,
            .call 1 ls.values {ls with values := (captured ++ args).reverse ++ ls.values}
              rest :: frames⟩ := by
  have names : (d.params.toList.map (·.fvarId.name)).Nodup := by
    rw [Array.toList_map] at distinct
    simpa only [List.map_map, Function.comp_def] using
      distinct.map (f := FVarId.name) (fun _ _ eq => congrArg FVarId.mk eq)
  obtain ⟨bound, sf, mem, same, params, res, fn, row, found, arity, one⟩ :=
    lowered_internal_function unique source names known output lowered adapted index
  have related := (headRow.append suffix).ofSemanticValuesAtAbi
    (by simpa only [Array.toList_append] using typed : SemanticValuesAtAbi ks.toList _)
  have count : (captured ++ args).length = fn.numParams := by
    rw [related.physicalLength, Array.length_toList, arity]
  refine ⟨sf, mem, same, params, res, fn, row, bound, found, arity, one, ?_, ?_⟩
  · simpa only [Array.toList_append] using related
  · have step := papResume_enterCall_step (locals := ls) (env := env) (m := m.wasmModule)
      (st := st) (rest := rest) (frames := frames) bound found count
    rw [one] at step
    apply (ready.finitePath (captured.reverse ++ ls.values)).trans
    exact .single (by simpa only [List.reverse_append, List.append_assoc] using step)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

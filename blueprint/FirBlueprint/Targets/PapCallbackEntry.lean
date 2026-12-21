import FirBlueprint.Targets.PapParameterFrame

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {prog : Fir.LeanIR.ImpureProgram} {name : Name}
  {d : LCNF.Decl .impure} {ks : Array AbiKind} {result : AbiKind}
  {sm : Fir.Wasm.Module} {m : AdaptedModule} {filter : Option (Array Name)}
  {idx : Nat} {w : RefinementWitness} {caps actual : Array Value}
  {env : Wasm.HostEnv Host} {st : Wasm.Store Host}
  {captured args : List Wasm.Value} {ls : Wasm.Locals} {supplied rest : Wasm.Program}
  {frames : List StructuredWasmFrame} {start : StructuredWasmState Host} {paid : Nat}

/-- The actual callback row and full path into its body. The count
includes the path already paid at the capture boundary. All caller frames remain
under the new call frame. The postcondition inspects this same callee
and its initial locals. -/
def CallbackEntry (m : AdaptedModule) (env : Wasm.HostEnv Host) (sm : Fir.Wasm.Module)
    (st : Wasm.Store Host) (w : RefinementWitness) (ls : Wasm.Locals)
    (d : LCNF.Decl .impure) (ks : Array AbiKind) (result : AbiKind)
    (caps actual : Array Value) (captured args : List Wasm.Value)
    (idx : Nat) (supplied rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (start : StructuredWasmState Host) (paid : Nat)
    (post : Fir.Wasm.Function → Wasm.Locals → Prop := fun _ _ => True) : Prop :=
    ∃ sf ∈ sm.functions, sf.name = d.name ∧
      sf.params.toList = (d.params.toList.zip ks.toList).map (fun p => (p.1.fvarId, p.2)) ∧
      sf.results = #[result] ∧ ∃ fn, FirTalos.function sm sf = .ok fn ∧
        m.wasmModule.imports.length ≤ idx ∧
        m.wasmModule.funcs[idx - m.wasmModule.imports.length]? = some fn ∧
        fn.numParams = ks.size ∧ fn.results.length = 1 ∧
        ConstructorArgumentsRelated w ks.toList (captured ++ args) (caps ++ actual).toList ∧
        post sf (fn.toLocals (captured ++ args)) ∧
        FinitePath (StructuredWasmStep m.wasmModule env) (paid + supplied.length + 1) start
          ⟨st, .running (fn.toLocals (captured ++ args)) fn.body,
            .call 1 ls.values {ls with values := (captured ++ args).reverse ++ ls.values}
              rest :: frames⟩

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
    (suffix : ConstructorArgumentsRelated w right args actual.toList)
    (loaded : FinitePath (StructuredWasmStep m.wasmModule env) paid start
      ⟨st, .running {ls with values := captured.reverse ++ ls.values}
        (supplied ++ .call idx :: rest), frames⟩)
    (post : Fir.Wasm.Function → Wasm.Locals → Prop := fun _ _ => True)
    (finish : ∀ sf ls, (∀ callee, bindParams d.params (caps ++ actual) = .ok callee →
      FirTalos.Concrete.EnvLocalsRelated w (functionBindings sf) callee ls) → post sf ls := by intros; trivial) :
    CallbackEntry m env sm st w ls d ks result caps actual captured args idx supplied rest frames start paid post := by
  unfold CallbackEntry
  obtain ⟨bound, sf, mem, same, params, fn, row, found, arity, results⟩ :=
    lowered_internal_function unique source (distinct_parameter_names distinct) known lowered adapted index
  obtain ⟨res, one⟩ := results _ output
  have related := (headRow.append suffix).ofSemanticValuesAtAbi
    (by simpa only [Array.toList_append] using typed : SemanticValuesAtAbi ks.toList _)
  have count : (captured ++ args).length = fn.numParams := by
    rw [related.physicalLength, Array.length_toList, arity]
  have related : ConstructorArgumentsRelated w ks.toList (captured ++ args) (caps ++ actual).toList := by
    simpa only [Array.toList_append] using related
  refine ⟨sf, Array.mem_of_getElem? mem, same, params, res, fn, row, bound, found, arity, one, related, ?_, ?_⟩
  · exact finish sf _ fun _ bind => envOfParams distinct params bind related
  · have step := papResume_enterCall_step (locals := ls) (env := env) (m := m.wasmModule)
      (st := st) (rest := rest) (frames := frames) bound found count
    rw [one] at step
    apply (loaded.trans (ready.finitePath (captured.reverse ++ ls.values))).trans
    exact .single (by simpa only [List.reverse_append, List.append_assoc] using step)

/-- Operand programs reading the freshly bound receiver local or an
erased lane, in any order and with any multiplicity. This relates source
operands to instructions alone. It assumes no physical values. -/
inductive BoxOperands (dst : Nat) (loc : Location) : Wasm.Program → List Value → Prop where
  /-- An empty supplied row consumes no instructions. -/
  | nil : BoxOperands dst loc [] []
  /-- Read the pointer written by the receiver’s box operation. -/
  | fresh {code : Wasm.Program} {xs : List Value} : BoxOperands dst loc code xs →
      BoxOperands dst loc (.localGet dst :: code) (.object (.heap loc) :: xs)
  /-- Supply a zero word for the erased position. -/
  | erased {code : Wasm.Program} {xs : List Value} : BoxOperands dst loc code xs →
      BoxOperands dst loc (.const 0 :: code) (.erased :: xs)

/-- Execute the read obligations from one observed binding. The result
kinds can be strengthened at callback entry using its semantic row. -/
theorem BoxOperands.reads {dst : Nat} {loc : Location} {xs : List Value} {v : Wasm.Value}
    (operands : BoxOperands dst loc supplied xs)
    (read : ls.get dst = some v) (value : PhysicalValueRel w .tobject v (.object (.heap loc))) :
    ∃ args kinds, ConstructorArgsReady ls supplied args ∧
      ConstructorArgumentsRelated w kinds args xs := by
  induction operands with
  | nil => exact ⟨[], [], .nil, .nil⟩
  | fresh _ ih =>
    obtain ⟨_, _, ready, vals⟩ := ih
    exact ⟨_, _, .localGet read ready, .cons value vals⟩
  | erased _ ih =>
    obtain ⟨_, _, ready, vals⟩ := ih
    exact ⟨_, _, .erased ready, .cons (.word32 .erased) vals⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

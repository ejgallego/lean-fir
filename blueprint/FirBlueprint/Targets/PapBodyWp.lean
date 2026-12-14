import FirBlueprint.Targets.UnifiedUnderapplicationDispatch

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private partialApplicationContract partialApplicationLength
  from FirBlueprint.Targets.UnifiedUnderapplicationDispatch

private theorem decodePhysicalLanes_length
    {index : Nat} {kinds : List AbiKind} {args : List Wasm.Value}
    {lanes : List LaneValue}
    (decoded : decodePhysicalLanes index kinds args = .ok lanes) :
    kinds.length = args.length := by
  induction kinds generalizing index args lanes with
  | nil =>
    cases args with
    | nil => rfl
    | cons _ _ => simp [decodePhysicalLanes] at decoded
  | cons k ks ih =>
    cases args with
    | nil => simp [decodePhysicalLanes] at decoded
    | cons a as =>
      simp only [decodePhysicalLanes, Bind.bind, Except.bind, pure, Except.pure] at decoded
      cases h1 : decodePhysicalLane k a with
      | error e =>
        cases e <;> simp [h1] at decoded
      | ok lane =>
        simp only [h1] at decoded
        cases h2 : decodePhysicalLanes (index + 1) ks as with
        | error e => simp [h2] at decoded
        | ok tail =>
          simp only [List.length_cons, ih h2]

private theorem partialApplicationFieldsSize
    {fn : Name} {arity fixed : Nat} {fields : Array AbiKind} {kind : AbiKind}
    {initial next : Wasm.Store Host} {args results : List Wasm.Value}
    (invoked : partialApplyStep fn arity fixed fields kind initial args = .Return results next) :
    fields.size = args.length := by
  have hFixed := partialApplicationLength invoked
  simp only [partialApplyStep, hFixed, ite_true] at invoked
  cases hDec : decodePhysicalLanes 0 fields.toList args with
  | error _ => simp [hDec, trap] at invoked
  | ok lanes =>
    simpa [Array.length_toList] using decodePhysicalLanes_length hDec

/-- Execute an adapted partial-application body and its enclosing `let` local
store against any continuation `Wasm.wp`. The import contract and parameter
count are recovered directly from the supported function and successful host
invocation. -/
theorem papBody_wp
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {fn : Name} {arity fixed id index : Nat}
    {fields : Array AbiKind} {kind : AbiKind}
    {argsCode : Wasm.Program} {physicalArgs : List Wasm.Value}
    {initial next : Wasm.Store Host} {locals updated : Wasm.Locals}
    {word : Word32}
    (callFound : callIndex? sm (.runtime (.partialApply fn arity fixed fields kind)) = some id)
    (assembly :
      ClosureArgumentAssembly module.wasmModule hosts.env argsCode physicalArgs initial locals)
    (invoked :
      partialApplyStep fn arity fixed fields kind initial physicalArgs =
        .Return [.i32 (UInt32.ofNat word.value)] next)
    (resultSet : locals.set? index (.i32 (UInt32.ofNat word.value)) = some updated) :
    ∀ (rest : Wasm.Program) (Q : Wasm.Assertion Host) (tail : List Wasm.Value),
      Wasm.wp module.wasmModule rest Q next { updated with values := tail } hosts.env →
      Wasm.wp module.wasmModule ((argsCode ++ [.call id]) ++ .localSet index :: rest)
        Q initial { locals with values := tail } hosts.env := by
  obtain ⟨imp, imported, inBounds, contract, params, results⟩ :=
    partialApplicationContract spec callFound
  have count : imp.params.length = physicalArgs.length :=
    params.trans (partialApplicationFieldsSize invoked)
  intro rest Q tail continued
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    wp_partialApplyBody_of_assembly assembly imported spec.hostsSatisfy inBounds
      contract count results invoked resultSet continued

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

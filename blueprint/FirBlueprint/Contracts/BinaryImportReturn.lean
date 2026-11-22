import Interpreter.Wasm.Wp.Atomic
import Interpreter.Wasm.Wp.Call

/-!
# Returning the result of a binary imported call

These rules concern Talos's executable instructions and the installed host
function. They expose the reversal at the host boundary: reading `left` and
then `right` puts `[right, left]` on the operand stack, and the primitive is
invoked with `[left, right]`. No property of the enclosing export is assumed.
-/

namespace FirBlueprint.Contracts.BinaryImportReturn

/-- The numeric straight-line caller used by binary imported operations. -/
def body (leftIndex rightIndex importIndex resultIndex : Nat) : Wasm.Program :=
  [.localGet leftIndex, .localGet rightIndex, .call importIndex,
    .localSet resultIndex, .localGet resultIndex, .ret]

private theorem set_get (locals : Wasm.Locals) (index : Nat) (value : Wasm.Value)
    (bounded : index < locals.params.length + locals.locals.length) :
    ∃ updated, locals.set? index value = some updated ∧
      updated.get index = some value ∧ updated.values = locals.values := by
  by_cases parameter : index < locals.params.length
  · refine ⟨{ locals with params := locals.params.set index value }, ?_, ?_, rfl⟩
    · simp [Wasm.Locals.set?, parameter]
    · simp [Wasm.Locals.get, List.length_set, parameter]
  · have localBound : index - locals.params.length < locals.locals.length := by omega
    refine ⟨{ locals with locals := locals.locals.set (index - locals.params.length) value },
      ?_, ?_, rfl⟩
    · simp [Wasm.Locals.set?, parameter, bounded]
    · simp [Wasm.Locals.get, List.length_set, parameter, bounded, localBound]

/-- One successful call of the installed primitive determines the exact
return of the six-instruction body, including the full final store and
untouched operand tail. The primitive receives its arguments in local-read
order; no commutativity assumption is used. -/
theorem body_wp
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {importIndex leftIndex rightIndex resultIndex : Nat}
    {imp : Wasm.ImportDecl} {primitive : Wasm.HostFn host}
    {initial final : Wasm.Store host} {locals : Wasm.Locals}
    {left right result : Wasm.Value}
    (imported : module.imports[importIndex]? = some imp)
    (installed : env.funcs[importIndex]? = some primitive)
    (parameters : imp.params.length = 2) (results : imp.results.length = 1)
    (leftFound : locals.get leftIndex = some left)
    (rightFound : locals.get rightIndex = some right)
    (resultBound : resultIndex < locals.params.length + locals.locals.length)
    (called : primitive.invoke initial [left, right] = .Return [result] final) :
    Wasm.wp module (body leftIndex rightIndex importIndex resultIndex)
      (fun control => control = .Return final (result :: locals.values))
      initial locals env := by
  simp only [body, Wasm.wp_localGet_cons, leftFound]
  have rightFound' :
      ({ locals with values := left :: locals.values } : Wasm.Locals).get rightIndex =
        some right := by simpa [Wasm.Locals.get] using rightFound
  simp only [rightFound']
  apply Wasm.wp_call_host_cons imported installed
  · intro actualResults actualFinal execution
    simp only [parameters, List.take_succ_cons, List.take_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append] at execution
    rw [called] at execution
    cases execution
    obtain ⟨updated, stored, loaded, _⟩ :=
      set_get ({ locals with values := result :: locals.values } : Wasm.Locals)
        resultIndex result resultBound
    simp only [parameters, results, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.singleton_append]
    simp only [Wasm.wp_localSet_cons, stored, Wasm.wp_localGet_cons]
    have loaded' :
        ({ updated with values := locals.values } : Wasm.Locals).get resultIndex =
          some result := by simpa [Wasm.Locals.get] using loaded
    simp only [loaded', Wasm.wp_ret_cons]
  · intro trapped message execution
    simp [parameters, called] at execution
  · intro thrown tag arguments execution
    simp [parameters, called] at execution

/-- The binary caller's actual function invocation returns the primitive's
single result and preserves the caller's operand tail. Talos's public `run`
interface takes the last argument first, hence `[right, left] ++ tail`; the
primitive invocation premise remains in declaration order `[left, right]`.
Parameter and local carrier types are unrestricted. -/
theorem function_terminatesWith
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {functionIndex importIndex : Nat} {function : Wasm.Function}
    {imp : Wasm.ImportDecl} {primitive : Wasm.HostFn host}
    {initial final : Wasm.Store host} {left right result : Wasm.Value}
    (tail : List Wasm.Value)
    (notImport : module.imports[functionIndex]? = none)
    (found : module.funcs[functionIndex - module.imports.length]? = some function)
    (functionParams : function.params.length = 2)
    (functionLocals : 0 < function.locals.length)
    (functionResults : function.results.length = 1)
    (functionBody : function.body = body 0 1 importIndex 2)
    (imported : module.imports[importIndex]? = some imp)
    (installed : env.funcs[importIndex]? = some primitive)
    (parameters : imp.params.length = 2) (results : imp.results.length = 1)
    (called : primitive.invoke initial [left, right] = .Return [result] final) :
    Wasm.TerminatesWith env module functionIndex initial ([right, left] ++ tail)
      (fun reached values => reached = final ∧ values = result :: tail) := by
  have correct := body_wp (locals := function.toLocals [left, right])
    (leftIndex := 0) (rightIndex := 1) (resultIndex := 2)
    imported installed parameters results
    (by simp [Wasm.Function.toLocals])
    (by simp [Wasm.Function.toLocals])
    (by simpa [Wasm.Function.toLocals] using functionLocals) called
  rw [← functionBody] at correct
  unfold Wasm.wp at correct
  obtain ⟨bound, correct⟩ := correct
  refine ⟨bound, fun fuel enough => ⟨result :: tail, final, ?_, rfl, rfl⟩⟩
  have execution := correct fuel enough
  rw [Wasm.run_eq notImport, found]
  simp [Wasm.Function.numParams, functionParams, functionResults, execution]

/-- Name-directed export form of `function_terminatesWith`. Every execution
hypothesis still concerns just the installed primitive, never this export. -/
theorem export_terminatesWith
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {exportName : String} {functionIndex importIndex : Nat}
    {function : Wasm.Function} {imp : Wasm.ImportDecl}
    {primitive : Wasm.HostFn host} {initial final : Wasm.Store host}
    {left right result : Wasm.Value}
    (tail : List Wasm.Value)
    (exported : module.findExport exportName = some functionIndex)
    (notImport : module.imports[functionIndex]? = none)
    (found : module.funcs[functionIndex - module.imports.length]? = some function)
    (functionParams : function.params.length = 2)
    (functionLocals : 0 < function.locals.length)
    (functionResults : function.results.length = 1)
    (functionBody : function.body = body 0 1 importIndex 2)
    (imported : module.imports[importIndex]? = some imp)
    (installed : env.funcs[importIndex]? = some primitive)
    (parameters : imp.params.length = 2) (results : imp.results.length = 1)
    (called : primitive.invoke initial [left, right] = .Return [result] final) :
    ∃ index, module.findExport exportName = some index ∧
      Wasm.TerminatesWith env module index initial ([right, left] ++ tail)
        (fun reached values => reached = final ∧ values = result :: tail) :=
  ⟨functionIndex, exported, function_terminatesWith tail notImport found
    functionParams functionLocals functionResults functionBody imported
    installed parameters results called⟩

end FirBlueprint.Contracts.BinaryImportReturn

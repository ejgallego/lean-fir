import FirBlueprint.Targets.PapNamedTransfer
import FirBlueprint.Targets.PapRelocatedEntry
import FirBlueprint.Targets.ReturnKindAt

/-!
# Source-derived callback entry in the two dispatchers

Keep the ordinary and filtered modules' store and capacity conditions.
Recover the typed callee from the source trace, before using either module.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- A PAP in the continuation is also a site in the enclosing function. -/
theorem OperandSteps.occurrence {heap : OperandHeap} {start stop : MachineState} {ext : LocalKinds}
    {fn : Name} {code : LCNF.Code .impure}
    (path : OperandSteps start stop ext heap) (control : stop.control = .code code)
    (site : PapSite fn code) :
    stop.program = start.program ∧ ∃ body, start.control = .code body ∧ PapSite fn body := by
  induction path generalizing code with
  | nil => exact ⟨rfl, code, control, site⟩
  | step _ prior _ _ ih =>
    simp only [MachineState.continueWith, Control.code.injEq] at control
    subst code
    exact ih prior (.letTail site)

/-- The allocating function witnesses scan membership independently of
any unrelated closures in the incoming heap. -/
theorem Capture.pointwise {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {caps : Array Value} (a : Capture s fn d ks caps) :
    ClosureOrigin s.program (targets s.program) fn d.params.size caps := by
  obtain ⟨prog, body, control, site⟩ := a.preparation.occurrence a.control (.here a.pap)
  rw [a.entry.control] at control
  cases control
  refine ⟨?_, d, a.found, rfl, by rw [evalArgs_size_of_ok a.read]; exact a.short⟩
  rw [prog, Array.contains_iff_mem, mem_targets_iff]
  exact ⟨a.entry.owner, Array.mem_of_find?_eq_some a.entry.found,
    a.entry.body, a.entry.internal, site⟩

/-- For a closure passed through one named parameter, the observed source
entry supplies the callee premise of both dispatch paths. Only the
target paths require room to retain the captures. The paths stop
at the direct body. They make no claim about return or its continuation. -/
theorem source_dispatch_both
    {s ready pending t : MachineState} {fn : Name} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}
    (h : NamedHop a)
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    (site : SaturatedClosureCallSite ctx decl ready.env)
    {k body : LCNF.Code .impure} {extra : LocalKinds} {actual : Array AbiKind}
    {result : AbiKind}
    (program : s.program = ctx.program)
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none)
    (control : ready.control = .code (.let decl k))
    (parameter : site.closureId = h.parameter)
    (classified : site.args.mapM (supportedArgKind? (extra ++
      semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList)) = some actual)
    (fits : kindsRefine actual (ks.extract caps.size ks.size) = true)
    (push : coreStep ready = .next pending) (invoke : coreStep pending = .next t)
    (entered : t.control = .code body) (same : t.frames = pending.frames)
    (distinct : (d.params.map (·.fvarId)).toList.Nodup)
    (ordinary : ctx.closureCandidates? = none) (unique : ctx.program.NamesUnique)
    (caller : SemanticEnvAtLocalKinds ctx.localKinds ready.env)
    (output : effectiveDeclarationResultKind? d = some result)
    (produces : result.isObjectLike = true)
    (expects : site.resultKind.isObjectLike = true) :
    (∃ n, NamedEntry.CoreSteps n a.start t) ∧
    SemanticValuesAtAbi ks.toList (caps ++ site.semanticArgs).toList ∧
    CallbackSource ready t decl k d (caps ++ site.semanticArgs) body ∧
    takeClosureApplication pending.runtime s.runtime.nextLocation =
      .ok (t.runtime, d.name, ks.size, caps) ∧
    (CaptureRoom pending.runtime s.runtime.nextLocation caps →
      EntersDirectBody site none pending.runtime s.runtime.nextLocation d ks caps ∧
      EntersDirectBody (selectSite (targets ctx.program) site) (some (targets ctx.program))
        pending.runtime s.runtime.nextLocation d ks caps) := by
  have call := site.valueEq
  rw [parameter] at call
  obtain ⟨path, _, _, take, callState, _, _, typed⟩ :=
    h.enter steps clear control call classified fits site.argumentsEvaluated site.nonempty
      push invoke entered same
  have name : d.name = fn := beq_iff_eq.mp
    (Array.find?_some (p := fun a : LCNF.Decl .impure => a.name == fn) a.found)
  have names : d.params.toList.Pairwise (fun p q => p.fvarId.name ≠ q.fvarId.name) := by
    rw [Array.toList_map, List.Nodup, List.pairwise_map] at distinct
    exact distinct.imp fun ne eq => ne (congrArg FVarId.mk eq)
  have env := typed.semanticEnv_of_bindParams
    (by rw [Array.length_toList, declarationParameterKinds?_size_of_some a.params]) callState.bound
  refine ⟨path, typed, callState, by rw [name, declarationParameterKinds?_size_of_some a.params]; exact take,
    fun space => typed_dispatch_both site ordinary unique take callState.internal callState.bound
      (program ▸ a.pointwise)
    (program ▸ a.found)
    distinct (program ▸ a.params) caller ?_ output produces expects space⟩
  intro i hi hk
  exact env.binding (parameter_kind_at_index names
    (Array.getElem?_eq_getElem hi) (Array.getElem?_eq_getElem hk))

/-- Derive the actual invoke step from the short capture and the kinds of the
residual arguments. Closure-flow checks concern the continuation. They are
not needed for the arity or the internal entry. -/
theorem NamedHop.invokeSaturated
    {s ready : MachineState} {fn : Name} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}
    (h : NamedHop a)
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    (site : SaturatedClosureCallSite ctx decl ready.env)
    {k body : LCNF.Code .impure} {extra : LocalKinds} {actual : Array AbiKind}
    {consumed : RuntimeState}
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none)
    (control : ready.control = .code (.let decl k))
    (parameter : site.closureId = h.parameter)
    (classified : site.args.mapM (supportedArgKind? (extra ++
      semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList)) = some actual)
    (fits : kindsRefine actual (ks.extract caps.size ks.size) = true)
    (internal : d.value = .code body)
    (success : ∃ name arity fixed, takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, name, arity, fixed)) :
    let pending : MachineState := { pushBindFrame ready decl k with
      control := .invokeValue (.object (.heap s.runtime.nextLocation)) site.semanticArgs }
    caps.size + site.semanticArgs.size = d.params.size ∧
    coreStep ready = .next pending ∧
    ∃ t, coreStep pending = .next t ∧ t.control = .code body ∧ t.frames = pending.frames := by
  have call := site.valueEq
  rw [parameter] at call
  obtain ⟨_, progEq, push, take⟩ :=
    h.applyReceiver steps clear control call site.argumentsEvaluated site.nonempty success
  have rightTyped := steps.values h.caller classified fits site.argumentsEvaluated
  have ksSize := declarationParameterKinds?_size_of_some a.params
  have arity : caps.size + site.semanticArgs.size = d.params.size := by
    have len := rightTyped.length
    simp only [Array.length_toList, Array.size_extract, Nat.min_self, ksSize] at len
    have short : caps.size < d.params.size := by rw [evalArgs_size_of_ok a.read]; exact a.short
    omega
  have total : (caps ++ site.semanticArgs).size = d.params.size := by rw [Array.size_append, arity]
  have positive : (caps ++ site.semanticArgs).isEmpty = false := by
    have nz := site.nonempty
    simp only [Array.isEmpty, Array.size_append, site.semanticArgs_size, decide_eq_false_iff_not] at nz ⊢
    omega
  let pending : MachineState :=
    { pushBindFrame ready decl k with
      control := .invokeValue (.object (.heap s.runtime.nextLocation)) site.semanticArgs }
  have foundFn : ({ pending with runtime := consumed } : MachineState).program.findDecl? fn =
      some d := by
    change ready.program.findDecl? fn = some d
    rw [progEq, a.found]
  obtain ⟨env, _, invoked⟩ := invokeDecl_exact foundFn internal total positive
  let t : MachineState :=
    { pending with runtime := consumed, control := .code body, env, joins := [] }
  have invoke : coreStep pending = .next t := by
    simpa only [coreStep, pending, invokeClosure, pushBindFrame, take, t] using invoked
  exact ⟨arity, push, t, invoke, rfl, rfl⟩

/-- Construct the two source steps that enter the callback, then dispatch
in both modules. Require a successful take and an internal body. The
actual operands determine the target, saturation and callback frame. -/
theorem source_dispatch_both_of_flow
    {s ready : MachineState} {fn : Name} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}
    (h : NamedHop a)
    (callerShapes : ClosureShapes)
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    (site : SaturatedClosureCallSite ctx decl ready.env)
    {k body : LCNF.Code .impure} {extra : LocalKinds} {actual : Array AbiKind}
    {result : AbiKind} {consumed : RuntimeState}
    (program : s.program = ctx.program)
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none)
    (control : ready.control = .code (.let decl k))
    (parameter : site.closureId = h.parameter)
    (classified : site.args.mapM (supportedArgKind? (extra ++
      semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList)) = some actual)
    (fits : kindsRefine actual (ks.extract caps.size ks.size) = true)
    (template : ClosureShape)
    (sameRem : remainingArity template = remainingArity a.exactShape)
    (templateSafe : closureFlowSafeCode s.program
      (insertClosureShape [] h.parameter (some template)) h.body = true)
    (internal : d.value = .code body)
    (success : ∃ name arity fixed, takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, name, arity, fixed))
    (distinct : (d.params.map (·.fvarId)).toList.Nodup)
    (ordinary : ctx.closureCandidates? = none) (unique : ctx.program.NamesUnique)
    (caller : SemanticEnvAtLocalKinds ctx.localKinds ready.env)
    (output : effectiveDeclarationResultKind? d = some result)
    (produces : result.isObjectLike = true)
    (expects : site.resultKind.isObjectLike = true) :
    let readyShapes := h.readyShapes callerShapes extra
    let nextShapes := insertClosureShape readyShapes decl.fvarId
      (closureResultShape? ctx.program readyShapes decl.value)
    closureFlowSafeCode ctx.program nextShapes k = true ∧
    findClosureShape? nextShapes decl.fvarId = none ∧
    ∃ (pending t : MachineState),
      (∃ n, NamedEntry.CoreSteps n a.start t) ∧
      SemanticValuesAtAbi ks.toList (caps ++ site.semanticArgs).toList ∧
      CallbackSource ready t decl k d (caps ++ site.semanticArgs) body ∧
      takeClosureApplication pending.runtime s.runtime.nextLocation =
        .ok (t.runtime, d.name, ks.size, caps) ∧
      (CaptureRoom pending.runtime s.runtime.nextLocation caps →
        EntersDirectBody site none pending.runtime s.runtime.nextLocation d ks caps ∧
        EntersDirectBody (selectSite (targets ctx.program) site) (some (targets ctx.program))
          pending.runtime s.runtime.nextLocation d ks caps) := by
  obtain ⟨arity, push, t, invoke, entered, same⟩ := h.invokeSaturated site
    steps clear control parameter classified fits internal success
  obtain ⟨atReady, readyFlow⟩ :=
    h.readyFlow callerShapes steps clear control template sameRem templateSafe
  rw [program] at readyFlow
  obtain ⟨_, found, _, contSafe, _, satDest⟩ := closureFlow_step site readyFlow
  rw [parameter, atReady] at found
  cases Option.some.inj found
  refine ⟨contSafe, satDest ?_, _, t,
    source_dispatch_both h site program steps clear control parameter classified fits
      push invoke entered same distinct ordinary unique caller output produces expects⟩
  rw [site.argumentKinds_size, ← site.semanticArgs_size]
  exact arity

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

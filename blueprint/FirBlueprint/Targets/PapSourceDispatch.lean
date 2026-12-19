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
theorem OperandSteps.occurrence {start stop : MachineState} {ext : LocalKinds}
    {fn : Name} {code : LCNF.Code .impure}
    (path : OperandSteps start stop ext) (control : stop.control = .code code)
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
entry supplies the callee premise of both dispatch paths. The paths stop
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
    (expects : site.resultKind.isObjectLike = true)
    (space : ∀ l c, findCell? pending.runtime.heap l = some c → c.live = true →
      c.rc + caps.toList.countP (fun v => match v with
        | .object (.heap x) => x == l | _ => false) < UInt32.size) :
    (∃ n, NamedEntry.CoreSteps n a.start t) ∧
    SemanticValuesAtAbi ks.toList (caps ++ site.semanticArgs).toList ∧
    CallbackSource ready t decl k d (caps ++ site.semanticArgs) body ∧
    takeClosureApplication pending.runtime s.runtime.nextLocation =
      .ok (t.runtime, d.name, ks.size, caps) ∧
    EntersDirectBody site none pending.runtime s.runtime.nextLocation d ks caps ∧
    EntersDirectBody (selectSite (targets ctx.program) site) (some (targets ctx.program))
      pending.runtime s.runtime.nextLocation d ks caps := by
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
    typed_dispatch_both site ordinary unique take callState.internal callState.bound
      (program ▸ a.pointwise)
    (program ▸ a.found)
    distinct (program ▸ a.params) caller ?_ output produces expects space⟩
  intro i hi hk
  exact env.binding (parameter_kind_at_index names
    (Array.getElem?_eq_getElem hi) (Array.getElem?_eq_getElem hk))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

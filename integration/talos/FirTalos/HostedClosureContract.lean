import FirTalos.HostedClosureAllocation

/-!
# Returning a newly created partial application

A unary caller places its argument in a partial application and returns
that closure. The proof computes the exact state before the terminal
observation, for any initial runtime and any larger boxed callee.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace
open scoped Fir.LeanIR.Spec.RC
open private hostedCompile_lower_and_route from FirTalos.HostedBackend
open private route_empty_rc from FirTalos.HostedBalancedRC

/-- The actual compiled artifact has no startup initializer rows for this
fragment. This follows from its source declaration bodies and the production
lower, tail-call, and route pipeline. -/
theorem noClosureInitializers {program : ImpureProgram}
    {entries : Array Name} {entry : Name}
    (fragment : cachedDeclarationNames program = #[])
    (art : CompiledArtifact FirTalos.hostedBackend program entries entry) :
    art.artifact.symbolic.initializers = #[] := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, _imports, _exports, initializers, _runtimeOps, _functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact fragment
  have loweredEmpty : lowered.initializers = #[] := initializers.trans sourceEmpty
  have noOp : Fir.Wasm.Emit.CachedExport.route lowered entries = .ok lowered :=
    route_empty_rc loweredEmpty entries
  have same : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  rw [← same]
  exact loweredEmpty

private theorem atTime_succ_of_step
    {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {start before after : Spec.State .bits32}
    {n : Nat}
    (reached : Spec.atTime mod policy oracle start n = .inr before)
    (step : Spec.step mod policy oracle before = .inr after) :
    Spec.atTime mod policy oracle start (n + 1) = .inr after := by
  simp [Spec.atTime, reached, step]

private theorem unary_start
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code}
    {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
    {ty : ImpureType}
    (noInit : mod.initOrder = [])
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (nonempty : input.args.isEmpty = false)
    (result : ImpureType.ofExpr? decl.type = some ty)
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
        .inr ⟨.code (entryScope decl input ty) body, [], input.rt⟩ := by
  have bind : Spec.bindParams [] decl.params input.args =
      .ok (Spec.RC.pairs decl.params.toList input.args.toList).reverse := inputs.bind
  have stepInit : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) =
        .inr ⟨.call entry input.args, [], input.rt⟩ := by
    simp [Spec.step, Spec.advance, Spec.start, Spec.initNext, noInit,
      Bind.bind, Except.bind, Except.pure, pure]
  have atOne := atTime_succ_of_step (n := 0) (by rfl) stepInit
  have invokeEntry : Spec.invoke mod oracle ⟨.call entry input.args, [], input.rt⟩
      entry input.args = .ok ⟨.code (entryScope decl input ty) body, [], input.rt⟩ := by
    unfold Spec.invoke
    simp only [found, Spec.need, Bind.bind, Except.bind, Except.pure, pure]
    rw [bind]
    simp only [result,regular,isCode,nonempty]
    rfl
  have stepEntry : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.call entry input.args, [], input.rt⟩ =
        .inr ⟨.code (entryScope decl input ty) body, [], input.rt⟩ := by
    simp only [Spec.step,Spec.advance,invokeEntry]
    rfl
  exact atTime_succ_of_step atOne stepEntry

/-- The real Spec machine enters the unary entry, allocates the captured PAP,
then returns it. The target declaration and the input heap/world are arbitrary.
The result is the state before the Spec machine's terminal observation step. -/
theorem pap_return_atTime4
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code}
    {papDecl : LCNF.LetDecl .impure} {function : Name} {x : FVarId}
    {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
    {entryParam : Spec.Param} {value : Spec.Value .bits32}
    {targetDecl : Spec.Decl} {targetParam : Spec.Param}
    (noInit : mod.initOrder = [])
    (entryFound : mod.program.findDecl? entry = some decl)
    (entryRegular : (mod.metaOf entry).initClass = .regular)
    (entryParams : decl.params = #[entryParam])
    (entryArg : input.args = #[value])
    (entryResult : ImpureType.ofExpr? decl.type = some .object)
    (entryParamType : ImpureType.ofExpr? entryParam.type = some .tobject)
    (entryBody : decl.value = .code body)
    (bodyShape : body = .let papDecl (.return papDecl.fvarId))
    (capture : x = entryParam.fvarId)
    (pap : papDecl.value = .pap function #[.fvar x])
    (papType : ImpureType.ofExpr? papDecl.type = some .object)
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList)
    (targetFound : mod.program.findDecl? function = some targetDecl)
    (metaBoxed : (mod.metaOf function).boxedABI = true)
    (targetBoxed : Spec.boxedABI targetDecl = true)
    (targetEnough : 2 ≤ targetDecl.params.size)
    (targetFirst : targetDecl.params[0]? = some targetParam)
    (targetParamType : ImpureType.ofExpr? targetParam.type = some .tobject) :
    let allocated := Spec.alloc input.rt.heap
      (.closure function targetDecl.params.size #[value])
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 4 =
      .inr ⟨.ret allocated.2, [], {input.rt with heap := allocated.1}⟩ := by
  have atEntry := unary_start (oracle := oracle) noInit entryFound entryRegular entryBody
    (by simp [entryArg]) entryResult inputs
  rw [bodyShape] at atEntry
  let sc := entryScope decl input .object
  let obj := Spec.HeapObject.closure (a := .bits32) function targetDecl.params.size #[value]
  let newRt := {input.rt with heap := (Spec.alloc input.rt.heap obj).1}
  let out := (Spec.alloc input.rt.heap obj).2
  have typed : Spec.RC.HasType value .tobject := by
    rw [entryParams,entryArg] at inputs
    change Spec.RC.Inputs [entryParam] [value] at inputs
    cases inputs with
    | cons ty h _ => rw [entryParamType] at ty; cases ty; exact h
  have first : targetDecl.params.extract 0 1 = #[targetParam] := by
    apply Array.ext
    · simp; omega
    · intro i _ hi
      have zi : i = 0 := by simp at hi; omega
      subst i
      simp only [Array.getElem_extract,Nat.zero_add,Array.getElem_singleton]
      exact (Array.getElem?_eq_some_iff.mp targetFirst).choose_spec
  have arguments : Spec.RC.Inputs [targetParam] [value] :=
    .cons targetParamType typed .nil
  have binding : Spec.bindParams [] (targetDecl.params.extract 0 1) #[value] =
      .ok [(targetParam.fvarId,value)] := by
    rw [first]
    simpa [Spec.RC.pairs] using arguments.bind
  have lookup : sc.env.lookup x = some value := by
    simp [sc,entryScope,entryParams,entryArg,capture,Spec.RC.pairs]
  have mapped : (#[LCNF.Arg.fvar x] : Array Spec.Arg).mapM sc.arg = .ok #[value] := by
    simp [Spec.Scope.arg,Spec.Scope.get,lookup,Spec.need]
  have alloc : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let papDecl (.return papDecl.fvarId)),[],input.rt⟩ =
      .inr ⟨.code (Spec.boundScope sc papDecl.fvarId out) (.return papDecl.fvarId),[],newRt⟩ := by
    have more : 1 < targetDecl.params.size := targetEnough
    simp only [Spec.step,Spec.advance,Spec.runCode,Spec.evalLet,papType,pap,
      Spec.need,bind,Except.bind,targetFound,metaBoxed,targetBoxed,Array.size_singleton,
      Spec.ensure,decide_eq_true more,Bool.and_self,↓reduceIte,mapped,binding]
    rfl
  have returned : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code (Spec.boundScope sc papDecl.fvarId out) (.return papDecl.fvarId),[],newRt⟩ =
      .inr ⟨.ret out,[],newRt⟩ := by
    simp only [Spec.step,Spec.advance,Spec.runCode,Spec.Scope.get,Spec.boundScope,
      List.lookup_cons_self]
    rfl
  exact atTime_succ_of_step (atTime_succ_of_step atEntry alloc) returned

end FirTalos.HostedSteps

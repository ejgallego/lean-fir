import FirBlueprint.Targets.FactorialArithmetic
import FirBlueprint.Targets.UnifiedFragmentFunctions
import FirBlueprint.Targets.UnifiedFragmentExternalValues
import FirBlueprint.Targets.UnifiedFragmentObjectValues
import FirBlueprint.Targets.UnifiedFragmentConstructors
import FirBlueprint.Targets.UnifiedFragmentCases

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

open private abiOfUnified from FirBlueprint.Targets.UnifiedFragmentLowering

private theorem declarationAbi {program entry decl} (src : UnifiedProgram program entry)
    (member : decl ∈ program.decls.toList) : ∃ k, abiKind? decl.type = .ok (some k) := by
  have h := src.declarations _ member
  rw [checkUnifiedDecl, Bool.and_eq_true] at h
  cases a : unifiedAbi? decl.type with
  | none => simp [a] at h
  | some k => exact ⟨k, abiOfUnified a⟩

private def RunsBody (program : ImpureProgram) (symbolic : Fir.Wasm.Module) (target : AdaptedModule)
    (hosts : FirTalos.Concrete.ResolvedHosts) (joins : JoinEnv) (runtime : RuntimeState) (env : Env)
    (source : LCNF.Code .impure) (final : RuntimeState) (outcome : UnifiedOutcome) (bytes : Nat) : Prop :=
  ∀ {ctx scope result fn labels code st ls w reserve}, ctx.program = program →
    ctx.cachedDeclarations = cachedDeclarationNames program →
    PreparedBody program ctx scope joins result source → LocalLayoutAligned ctx fn →
    CodeAdapted ctx symbolic fn labels source code → ExecutionState unifiedProvider runtime st w (bytes + reserve) →
    LocalFrame fn w env ls → ∀ suffix, BodyRun target.wasmModule hosts fn labels result
      (code ++ suffix) st ls w final outcome reserve

private theorem runDeclaration {program entry rootCtx rootCode symbolic rootFn target hosts exportName
    decl body kinds env values args runtime final value bytes w st reserve}
    (src : UnifiedProgram program entry)
    (root : ConcreteSupportedExport program rootCtx rootCode symbolic rootFn target hosts exportName)
    (found : program.findDecl? decl.name = some decl) (source : decl.value = .code body)
    (parameters : declarationParameterKinds? program decl = some kinds) (bound : bindParams decl.params values = .ok env)
    (prs : ConstructorArgumentsRelated w kinds.toList args values.toList)
    (state : ExecutionState unifiedProvider runtime st w (bytes + reserve))
    (simulate : RunsBody program symbolic target hosts [] runtime env body final (.returned value) bytes) :
    ∃ idx kind after next physical, callIndex? symbolic (.declaration decl.name) = some idx ∧
      target.wasmModule.findExport decl.name.toString = some idx ∧
      effectiveDeclarationResultKind? decl = some kind ∧ w.Extends next ∧
      ExecutionState unifiedProvider final after next reserve ∧ PhysicalValueRel next kind physical value ∧
      Wasm.TerminatesWith hosts.env target.wasmModule idx st args.reverse (ExactReturnPost after physical []) := by
  obtain ⟨_, abi⟩ := declarationAbi src (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
  let caller : Context := {program, localKinds := [], cachedDeclarations := cachedDeclarationNames program}
  obtain ⟨_, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline (caller := caller)
    rfl rfl src.namesUnique root.lowered root.adapted found source abi
  let spec := row.toSupportedFunction root
  obtain ⟨scope, ready⟩ := PreparedBody.entry src spec
  obtain ⟨frame, size⟩ := generatedEntryFrame row parameters bound prs
  have run := simulate row.contextProgram row.contextCaches ready row.localsAligned row.bodyAdapted state frame
    (functionTerminal symbolic fn)
  rw [← row.targetBodyEq] at run
  obtain ⟨after, next, physical, ext, st', repr, ran⟩ := generatedFunctionReturns row size run
  exact ⟨_, _, _, _, _, row.callIndexEq, row.canonicalExport src.namesUnique root.lowered root.adapted,
    row.sourceResultSelected, ext, st', repr, ran⟩

private theorem runValue {program entry ctx scope decl middle value cost declared kind raw tape symbolic fn labels
    target hosts runtime env st ls w reserve}
    (src : UnifiedProgram program entry) (prog : ctx.program = program)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (calls : ConcreteRuntimeCallsAligned symbolic target hosts) (externalCalls : ConcreteExternalCallsAligned program symbolic target hosts)
    (valid : hosts.env.Satisfies target.wasmModule hosts.spec)
    (step : UnifiedLetExecution program runtime env decl middle value cost)
    (ann : unifiedAbi? decl.type = some declared) (admiss : checkLet program scope declared decl.value = true)
    (selected : supportedLetDeclKind? program scope decl = some kind) (compiled : compileLetValue ctx decl = .ok raw)
    (adapted : instructions symbolic fn labels raw = .ok tape) (state : ExecutionState unifiedProvider runtime st w (cost + reserve))
    (frame : LocalFrame fn w env ls) : ValueRun target.wasmModule hosts tape st ls w middle kind value reserve := by
  rw [← prog] at admiss selected
  cases step with
  | lit src =>
    exact ValueRun.literal (ctx := ctx) ann src admiss selected compiled adapted calls valid state frame.empty
  | ctor src args allocated =>
    exact ValueRun.constructor ann src admiss selected compiled adapted layout align
      calls valid state frame args allocated
  | proj src looked projected =>
    exact ValueRun.projection ann src admiss selected compiled adapted layout align
      calls valid (by simpa using state) frame looked projected
  | box src looked boxed =>
    exact ValueRun.box ann src admiss selected compiled adapted layout align
      calls valid state frame looked boxed
  | unbox src looked unboxed compatible =>
    exact ValueRun.unbox ann src admiss selected compiled adapted layout align
      calls valid (by simpa using state) frame looked unboxed compatible
  | natExternal binder operands found extern name l r =>
    rw [prog] at admiss selected
    exact ValueRun.naturalExternal src prog layout align found binder ann admiss selected compiled adapted operands
      extern name l r externalCalls valid state frame
  | arrayExternal binder operands found extern name step =>
    rw [prog] at admiss selected
    exact ValueRun.arrayExternal src prog layout align found binder ann admiss selected compiled adapted operands
      extern name step externalCalls valid state frame

private theorem preserveBody {program entry rootCtx rootCode symbolic rootFn target hosts exportName
    joins runtime env code final outcome bytes}
    (src : UnifiedProgram program entry)
    (root : ConcreteSupportedExport program rootCtx rootCode symbolic rootFn target hosts exportName)
    (execution : UnifiedExecutionBudget program joins runtime env code final outcome bytes) :
    RunsBody program symbolic target hosts joins runtime env code final outcome bytes := by
  have valid := resolveHosts_satisfy_of_adapt root.adapted root.hostsResolved
  induction execution with
  | ret found =>
    intro ctx scope result fn labels code st ls w reserve prog cache ready layout ad state frame suffix
    exact BodyRun.returnLocal (by simpa using state) frame found ready.checked ready.aligned layout ad suffix
  | letBind step tail ih =>
    intro ctx scope result fn labels code st ls w reserve prog cache ready layout ad state frame suffix
    apply BodyRun.bindValue ready layout ad frame suffix (pending := _ + reserve)
    · intro declared kind raw tape ann admiss selected compiled adapted
      rw [Nat.add_assoc] at state
      exact runValue src prog layout ready.aligned root.runtimeCallsAligned root.externalCallsAligned valid step
        ann admiss selected compiled adapted state frame
    · intro kind code after next updated tailReady adapted middle frame'
      exact ih prog cache tailReady layout adapted middle frame' suffix
  | cases selected body ih =>
    intro ctx scope result fn labels code st ls w reserve prog cache ready layout ad state frame suffix
    apply BodyRun.caseOf ready layout root.runtimeCallsAligned valid ad state frame selected suffix
    intro alt labs code mem eq adapted endCode
    exact ih prog cache (eq ▸ ready.caseArm mem) layout adapted state frame endCode
  | call binder operands found source bound callee tail calleeIH tailIH =>
    intro ctx scope result fn labels code st ls w reserve prog cache ready layout ad state frame suffix
    apply BodyRun.bindValue ready layout ad frame suffix (pending := _ + reserve)
    · intro declared kind raw tape ann admiss selected compiled adapted
      obtain ⟨ps, _, _, _, psEq, res, idx, rfl, prefixReady, prs⟩ := namedCallArguments prog layout ready.aligned
        found binder ann admiss selected compiled adapted
        operands ⟨state.related, state.clear, frame.related⟩
      rw [Nat.add_assoc] at state
      obtain ⟨_, _, after, next, physical, called, _, typeEq, ext, middle, repr, ran⟩ :=
        runDeclaration src root found source psEq bound prs state calleeIH
      obtain rfl := Option.some.inj (idx.symm.trans called)
      obtain rfl := Option.some.inj (res.symm.trans typeEq)
      exact ValueRun.internalCall prefixReady frame.empty ran ext middle repr
    · intro kind code after next updated tailReady adapted middle frame'
      exact tailIH prog cache tailReady layout adapted middle frame' suffix
  | inc found source room tail ih =>
    intro ctx scope result fn labels code st ls w reserve prog cache ready layout ad state frame suffix
    obtain ⟨_, read, obj, prepared⟩ := ready.incParts
    apply BodyRun.increment ad layout ready.aligned read obj root.runtimeCallsAligned valid state frame found source room
    exact fun adapted next => ih prog cache prepared layout adapted next frame suffix
  | dec found source tail ih =>
    intro ctx scope result fn labels code st ls w reserve prog cache ready layout ad state frame suffix
    obtain ⟨_, read, obj, prepared⟩ := ready.decParts
    apply BodyRun.decrement ad layout ready.aligned read obj root.runtimeCallsAligned valid state frame found source
    exact fun adapted next => ih prog cache prepared layout adapted next frame suffix
  | jump found operands bound =>
    intro ctx scope result fn labels code st ls w reserve prog cache ready layout ad state frame suffix
    obtain ⟨actual, slots, admitted⟩ := ready.jumpParts found
    obtain ⟨depth, updated, label, dest, wp⟩ := unifiedJumpTransfer admitted actual layout ready.aligned slots.2 slots.1
      ad frame operands bound
    exact ⟨w, _, .refl _, .transfer label (by simpa using state) dest, wp _ _ _ _⟩
  | pass body outward ih =>
    intro ctx scope result fn labels code st ls w reserve prog cache ready layout ad state frame suffix
    obtain ⟨_, entry, tailAd, _, rfl⟩ := CodeAdapted.jp_eq ad
    obtain ⟨_, _, tailReady⟩ := ready.joinParts
    apply BodyRun.pass _ outward
    simpa using ih (ctx := {ctx with joins := (‹LCNF.FunDecl .impure›.fvarId, ‹LCNF.FunDecl .impure›) :: ctx.joins}) prog cache tailReady layout tailAd state frame []
  | «catch» entry dest ihEntry ihDest =>
    intro ctx scope result fn labels code st ls w reserve prog cache ready layout ad state frame suffix
    obtain ⟨_, _, tailAd, destAd, rfl⟩ := CodeAdapted.jp_eq ad
    obtain ⟨_, destReady, tailReady⟩ := ready.joinParts
    rw [Nat.add_assoc] at state
    apply BodyRun.catchTransfer frame.empty (by simpa using ihEntry (ctx := {ctx with joins := (‹LCNF.FunDecl .impure›.fvarId, ‹LCNF.FunDecl .impure›) :: ctx.joins}) prog cache tailReady layout tailAd state frame [])
    exact fun middle frame' => ihDest (ctx := {ctx with joins := (‹LCNF.FunDecl .impure›.fvarId, ‹LCNF.FunDecl .impure›) :: ctx.joins}) prog cache destReady layout destAd middle frame' suffix

/-- Preservation for every admitted declaration and every finite, charged unified
source execution. Physical operands are in declaration order. The Wasm call
stack receives them in reverse order. The postcondition uses the checked
effective result kind and the exact source final runtime. -/
theorem unifiedCompilerPreservation {program entry symbolic target hosts decl body env final value totalBytes
    runtime w start inputValues physicalArgs paramKinds resultKind}
    (source : UnifiedProgram program entry)
    (lowered : lowerSupported program = .ok symbolic) (adapted : FirTalos.adapt symbolic = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts symbolic = .ok hosts)
    (clear : start.host.failure? = none) (installed : start.host.externals = unifiedProvider)
    (related : ConcreteRuntimeRel start.host.runtime w runtime)
    (objects : FirBlueprint.Targets.CoreFragment.AllObjectFields runtime) (tables : ClosureTablesAgree start w)
    (budget : start.host.runtime.heap.AddressSpaceBudget totalBytes)
    (found : program.findDecl? entry = some decl) (sourceBody : decl.value = .code body)
    (bound : bindParams decl.params inputValues = .ok env)
    (parameters : declarationParameterKinds? program decl = some paramKinds)
    (operands : ConstructorArgumentsRelated w paramKinds.toList physicalArgs inputValues.toList)
    (result : effectiveDeclarationResultKind? decl = some resultKind)
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) totalBytes) :
    ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString start physicalArgs.reverse
      (RefinedReturnPost final value resultKind []) := by
  have name : decl.name = entry := beq_iff_eq.mp (Array.find?_some (p := fun d : LCNF.Decl .impure => d.name == entry) found)
  subst entry
  obtain ⟨_, abi⟩ := declarationAbi source (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
  obtain ⟨_, _, root, _, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lowered).mp source.supported) lowered adapted resolved found sourceBody abi
  have initial : ExecutionState unifiedProvider runtime start w (totalBytes + 0) := ⟨related, objects, installed, clear, tables, budget⟩
  obtain ⟨index, _, after, next, physical, _, exported, sel, _, post, repr, fuel, ran⟩ :=
    runDeclaration source root found sourceBody parameters bound operands initial (preserveBody source root execution)
  obtain rfl := Option.some.inj (sel.symm.trans result)
  refine ⟨index, exported, fuel, fun amount enough => ?_⟩
  obtain ⟨vs, st, finished, rfl, rfl⟩ := ran amount enough
  exact ⟨_, _, finished, next, physical, post.related, post.clear, repr, rfl⟩

open FirBlueprint.Targets (NatArgument decodeNaturalLane decodeNaturalLane_refines)
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)
open private natRequest from FirBlueprint.Targets.UnifiedFragmentExecution

namespace Examples

open LCNF.ImpureType (tobject uint8)
open private factorialStep decideFactorial factorialDecl natImport showcaseDecl finish someInfo
  from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private evalOne evalTwo codeOf from FirBlueprint.Targets.CoreFragmentPreservation
open FirBlueprint.Targets.NatFragment (literalNatArgument)

private abbrev flag (n : Nat) : UInt8 := if n = 0 then 1 else 0
private abbrev comparisonRuntime (runtime : RuntimeState) (input : Value) (n : Nat) :=
  semanticExternalRuntimeAfter
    (natRequest (natImport ``Nat.decEq uint8) input (.object (.tagged 0))) runtime
    (semanticScalarExternalResponse runtime (.uint8 (flag n)))

private abbrev decisionEnv (input : Value) (n : Nat) : Env :=
  [(⟨`isZero⟩, .scalar (.uint8 (flag n))), (⟨`condition⟩, .scalar (.uint8 (flag n))),
   (⟨`one⟩, .object (.tagged 1)), (⟨`zero⟩, .object (.tagged 0)), (⟨`n⟩, input)]

private theorem factorialPrefix {runtime final : RuntimeState} {input value : Value} {n bytes : Nat}
    (arg : NatArgument runtime input n)
    (branch : UnifiedExecutionBudget showcaseProgram [] (comparisonRuntime runtime input n)
      (decisionEnv input n) decideFactorial.value final (.returned value) bytes) :
    UnifiedExecutionBudget showcaseProgram [] runtime [(⟨`n⟩, input)] (codeOf factorialDecl)
      final (.returned value) bytes := by
  suffices UnifiedExecutionBudget showcaseProgram [] runtime [(⟨`n⟩, input)] (codeOf factorialDecl)
      final (.returned value) (0 + (0 + (0 + (0 + bytes)))) by simpa using this
  refine .letBind (headBytes := 0) (.lit (lit := .nat 0) rfl) ?_
  refine .letBind (headBytes := 0) (.lit (lit := .nat 1) rfl) ?_
  refine .letBind (headBytes := 0) (.natExternal (op := .eq) (target := natImport ``Nat.decEq uint8)
    rfl (evalTwo rfl rfl) rfl rfl rfl arg (.tagged 0)) ?_
  exact .catch (.jump rfl (evalOne rfl) rfl) branch

/-- Each recursive call allocates the predecessor and the product according to
their concrete natural representations. Literals 0 and 1 and the test are free. -/
def factorialAllocationBytes : Nat → Nat
  | 0 => 0
  | n + 1 => naturalAllocationBytes n + (factorialAllocationBytes n +
      naturalAllocationBytes (n + 1).factorial)

private abbrev Fresh (runtime : RuntimeState) :=
  ∀ location cell, findCell? runtime.heap location = some cell → location < runtime.nextLocation

private abbrev Retains (before after : RuntimeState) :=
  ∀ location cell, findCell? before.heap location = some cell → findCell? after.heap location = some cell

private theorem retainedArgument {before after : RuntimeState} {value : Value} {n : Nat}
    (keep : Retains before after) (arg : NatArgument before value n) : NatArgument after value n := by
  cases arg with
  | tagged p => exact .tagged p
  | heap loc cell n live obj =>
    refine .heap loc cell n ?_ obj
    cases found : findCell? before.heap loc with
    | none => simp [getLiveCell, found] at live
    | some row => simpa only [getLiveCell, keep _ _ found] using
        (show (if row.live then Except.ok row else Except.error (RuntimeFault.deadObject loc)) = .ok cell
          from by simpa [getLiveCell, found] using live)

private theorem literalHeap {runtime : RuntimeState} (fresh : Fresh runtime) (n : Nat) :
    Fresh (literal runtime (.nat n)).1 ∧ Retains runtime (literal runtime (.nat n)).1 := by
  by_cases small : n ≤ maxTaggedPayload
  · exact ⟨by simpa [literal, small] using fresh, by simp [Retains, literal, small]⟩
  · constructor
    · intro loc cell found
      by_cases named : runtime.nextLocation = loc
      · simp [literal, small, alloc, named]
      · have old : findCell? runtime.heap loc = some cell := by
          simpa [literal, small, alloc, findCell?, named] using found
        simpa [literal, small, alloc] using Nat.lt_succ_of_lt (fresh _ _ old)
    · intro loc cell found
      have ne := Nat.ne_of_gt (fresh _ _ found)
      simp [literal, small, alloc, findCell?, ne, found]

private def factorialProduct (n : Nat) (input : Value) (result : RuntimeState × Value) : RuntimeState × Value :=
  let answer := semanticNaturalExternalResponse result.1 (n + 1).factorial
  (semanticExternalRuntimeAfter (natRequest (natImport ``Nat.mul tobject) input result.2) result.1 answer,
    answer.value)

/-- The semantic state and value returned by the source factorial, including
the comparison, subtraction and multiplication events in execution order. -/
def factorialResult : Nat → RuntimeState → Value → RuntimeState × Value
  | 0, runtime, input => (comparisonRuntime runtime input 0, .object (.tagged 1))
  | n + 1, runtime, input =>
    let compared := comparisonRuntime runtime input (n + 1)
    let pred := semanticNaturalExternalResponse compared n
    let beforeCall := semanticExternalRuntimeAfter
      (natRequest (natImport ``Nat.sub tobject) input (.object (.tagged 1))) compared pred
    factorialProduct n input (factorialResult n beforeCall pred.value)

private theorem factorialDerivation (n : Nat) {runtime : RuntimeState} {input : Value}
    (fresh : Fresh runtime) (arg : NatArgument runtime input n) :
    ∃ final value, UnifiedExecutionBudget showcaseProgram [] runtime [(⟨`n⟩, input)]
        (codeOf factorialDecl) final (.returned value) (factorialAllocationBytes n) ∧
      NatArgument final value n.factorial ∧
      (n.factorial ≤ maxTaggedPayload → value = .object (.tagged (UInt64.ofNat n.factorial))) ∧
      Fresh final ∧ Retains runtime final ∧
      (n.factorial ≤ maxTaggedPayload → final.heap = runtime.heap) ∧
      factorialResult n runtime input = (final, value) := by
  induction n generalizing runtime input with
  | zero =>
    exact ⟨comparisonRuntime runtime input 0, .object (.tagged 1), factorialPrefix arg
      (.cases ⟨_, 1, rfl, rfl, rfl⟩ (.ret rfl)), .tagged 1, fun _ => rfl,
      fresh, (fun _ _ h => h), (fun _ => rfl), rfl⟩
  | succ n ih =>
    let compared := comparisonRuntime runtime input (n + 1)
    let pred := literal compared (.nat n)
    let beforeCall := semanticExternalRuntimeAfter
      (natRequest (natImport ``Nat.sub tobject) input (.object (.tagged 1))) compared
      (semanticNaturalExternalResponse compared n)
    have hf := literalHeap (runtime := compared) fresh n
    have predArg : NatArgument beforeCall pred.2 n :=
      FirBlueprint.Targets.NatFragment.NatArgument.transportHeap (literalNatArgument compared n) rfl
    obtain ⟨middle, recur, recursive, recurArg, _, freshMiddle, keep, sameHeap, exactRecur⟩ :=
      ih (runtime := beforeCall) hf.1 predArg
    have keepInput : Retains runtime middle := fun loc cell old => keep loc cell (hf.2 loc cell old)
    let answer := literal middle (.nat (n + 1).factorial)
    let final := semanticExternalRuntimeAfter (natRequest (natImport ``Nat.mul tobject) input recur)
      middle (semanticNaturalExternalResponse middle (n + 1).factorial)
    have last := literalHeap freshMiddle (n + 1).factorial
    refine ⟨final, answer.2, factorialPrefix arg ?_, ?_, ?_, last.1,
      (fun loc cell old => last.2 loc cell (keepInput loc cell old)), ?_, ?_⟩
    · refine .cases (arm := factorialStep) ⟨_, 0, rfl, rfl, rfl⟩ ?_
      refine .letBind (headBytes := naturalAllocationBytes n)
        (.natExternal (op := .sub) (target := natImport ``Nat.sub tobject) rfl
          (evalTwo rfl rfl) rfl rfl rfl (FirBlueprint.Targets.NatFragment.NatArgument.transportHeap (after := compared) arg rfl) (.tagged 1)) ?_
      refine .call (target := factorialDecl) rfl (evalOne rfl) rfl rfl rfl recursive ?_
      exact .letBind (.natExternal (op := .mul) (target := natImport ``Nat.mul tobject) rfl
        (evalTwo rfl rfl) rfl rfl rfl (retainedArgument keepInput arg) recurArg) (.ret rfl)
    · exact FirBlueprint.Targets.NatFragment.NatArgument.transportHeap (literalNatArgument _ _) rfl
    · intro small
      simp [answer, literal, small]
    · intro small
      have midSmall := Nat.le_trans (Nat.factorial_le (Nat.le_succ n)) small
      have predSmall := Nat.le_trans (Nat.self_le_factorial n) midSmall
      change (literal middle (.nat (n + 1).factorial)).1.heap = runtime.heap
      simp only [literal, small, ite_true]
      rw [sameHeap midSmall]
      change (literal compared (.nat n)).1.heap = runtime.heap
      simp only [literal, predSmall, ite_true]
      rfl
    · exact congrArg (factorialProduct n input) exactRecur

/-- Every natural input has a finite source derivation for the recursive
showcase export, with the exact charge and mathematical factorial result. -/
theorem factorialSourceExecution (n : Nat) {runtime : RuntimeState} {input : Value}
    (fresh : ∀ location cell, findCell? runtime.heap location = some cell → location < runtime.nextLocation)
    (arg : NatArgument runtime input n) :
    ∃ (decl : LCNF.Decl .impure) (body : LCNF.Code .impure) (env : Env) (final : RuntimeState) (value : Value),
      showcaseProgram.findDecl? factorialName = some decl ∧ decl.value = .code body ∧
      bindParams decl.params #[input] = .ok env ∧
      UnifiedExecutionBudget showcaseProgram [] runtime env body final (.returned value)
        (factorialAllocationBytes n) ∧ NatArgument final value n.factorial ∧
      (n.factorial ≤ maxTaggedPayload → value = .object (.tagged (UInt64.ofNat n.factorial))) := by
  obtain ⟨final, value, run, natural, small, _, _⟩ := factorialDerivation n fresh arg
  exact ⟨factorialDecl, codeOf factorialDecl, _, final, value, rfl, rfl, rfl, run, natural, small⟩

/-- Even the final multiplication alone can exceed the entire Wasm32 heap.
A concrete factorial theorem for arbitrary inputs needs a capacity premise. -/
theorem factorialExceedsWasm32 (n : Nat) (large : 8 * wordModulus ≤ n)
    (heap : MemoryState) : ¬ heap.AddressSpaceBudget (naturalAllocationBytes (n + 1).factorial) := by
  intro fits
  set value := (n + 1).factorial with hv
  have lower : 2 ^ n ≤ value := by
    simpa [hv, Nat.add_comm] using (Nat.factorial_mul_pow_le_factorial (m := 1) (n := n))
  have exp : 64 ≤ n := by change 8 * 4294967296 ≤ n at large; omega
  have big : maxTaggedPayload < value :=
    calc maxTaggedPayload < 2 ^ 64 := by decide
         _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) exp
         _ ≤ value := lower
  have upper := naturalLimbsValue_lt_pow_length (naturalLimbs value)
  rw [naturalLimbs_value, show UInt64.size = 2 ^ 64 by rfl, ← Nat.pow_mul] at upper
  have lengthBound : n < 64 * (naturalLimbs value).length :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt lower upper)
  have size := fits.endWithinAddressSpace
  simp only [naturalAllocationBytes, Nat.not_le.mpr big, ite_false] at size
  have aligned := align8_ge (headerBytes + target.semanticSlotBytes * (naturalLimbs value).length)
  change 32 + 8 * (naturalLimbs value).length ≤ _ at aligned
  omega

open FirBlueprint.Targets.ScalarFragment.Examples (roundTripProgram roundTripEntry roundTripRuntime)
open private roundTripBudget from FirBlueprint.Targets.ScalarFragmentUniversalPreservation
open private roundTripBody roundTripDecl from FirBlueprint.Targets.ScalarFragmentLowering

set_option maxRecDepth 8192 in
theorem uint64BoxRoundTripAdmitted : UnifiedProgram roundTripProgram roundTripEntry := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

/-- All input words follow the same box, constructor, function call, projection,
and unbox path, including values above the signed 64-bit range. -/
theorem uint64BoxRoundTripSourceExecution (x : UInt64) :
    ∃ (decl : LCNF.Decl .impure) (body : LCNF.Code .impure),
      roundTripProgram.findDecl? roundTripEntry = some decl ∧ decl.value = .code body ∧
      UnifiedExecutionBudget roundTripProgram [] {} [(⟨`input⟩, .scalar (.uint64 x))] body
        (roundTripRuntime x) (.returned (.scalar (.uint64 x)))
        (boxScalarAllocationBytes + constructorAllocationBytes FirBlueprint.Targets.ScalarFragment.Examples.someInfo) :=
  ⟨roundTripDecl, roundTripBody, rfl, rfl, ofScalarExecution (roundTripBudget x)⟩

/-- The box round trip executes with the unified provider installed.
Its source and target agree on the returned word and the final heap for
every UInt64 input. -/
theorem uint64BoxRoundTripUnifiedPreservation (x : UInt64) :
    let symbolic := FirBlueprint.Targets.ScalarFragment.Examples.roundTripSymbolic
    let target := FirBlueprint.Targets.ScalarFragment.Examples.roundTripTarget
    let hosts := FirBlueprint.Targets.ScalarFragment.Examples.roundTripHosts
    ConcreteExportTerminatesWith hosts.env target.wasmModule roundTripEntry.toString
      (initialStore symbolic target.wasmModule unifiedProvider) [.i64 x]
      (RefinedReturnPost (roundTripRuntime x) (.scalar (.uint64 x)) .uint64 []) := by
  obtain ⟨symbolic, target, hosts, lowered, _, adapted, resolved, preserves⟩ :=
    FirBlueprint.Targets.ScalarFragment.wellTypedScalarUniversalPreservation
      FirBlueprint.Targets.ScalarFragment.Examples.uint64BoxRoundTripWellTyped
  obtain ⟨compiled, _, accepted, linked⟩ :=
    FirBlueprint.Targets.ScalarFragment.Examples.roundTripCompilerAcceptance
  obtain rfl := Except.ok.inj (compiled.symm.trans lowered)
  obtain rfl := Except.ok.inj (accepted.symm.trans adapted)
  obtain rfl := Except.ok.inj (linked.symm.trans resolved)
  exact preserves (witness := initialWitness #[] #[])
    (ConcreteRuntimeRel.moduleInitial #[] #[] []) (by simp [FirBlueprint.Targets.CoreFragment.AllObjectFields])
    rfl (by constructor <;> decide +kernel) (decl := roundTripDecl) rfl rfl
    (scope := [(`input, .uint64)]) rfl (result := .uint64) rfl rfl
    (.cons (.word64 .uint64) .nil) (roundTripBudget x)

private abbrev mixedEnv (x : UInt64) : Env := [(⟨`inputNat⟩, .object (.tagged 5)), (⟨`inputWord⟩, .scalar (.uint64 x))]

private theorem showcaseDerivation (x : UInt64) {middle final : RuntimeState}
    (recursive : UnifiedExecutionBudget showcaseProgram [] (roundTripRuntime x) [(⟨`n⟩, .object (.tagged 5))]
      (codeOf factorialDecl) middle (.returned (.object (.tagged 120))) (factorialAllocationBytes 5))
    (dec : decValue middle (.object (.heap 1)) 1 true = .ok final) :
    UnifiedExecutionBudget showcaseProgram [] {} (mixedEnv x) (codeOf showcaseDecl) final
      (.returned (.scalar (.uint64 x))) (boxScalarAllocationBytes + constructorAllocationBytes someInfo) := by
  let before := roundTripRuntime x
  refine .letBind (headBytes := boxScalarAllocationBytes)
    (.box (middle := semanticBoxResult {} (.uint64 x)) (value := .object (.heap 0)) rfl rfl rfl) ?_
  refine .letBind (tailBytes := 0)
    (.ctor (info := someInfo) (middle := before) (value := .object (.heap 1)) rfl (evalOne rfl) rfl) ?_
  let destination : Env := [(⟨`result⟩, .scalar (.uint64 x)), (⟨`unboxed⟩, .scalar (.uint64 x)),
    (⟨`field⟩, .object (.heap 0)), (⟨`option⟩, .object (.heap 1)), (⟨`box⟩, .object (.heap 0))] ++ mixedEnv x
  refine UnifiedExecutionBudget.catch (middle := before) (destination := destination)
    (entryBytes := 0) (bodyBytes := 0) (.cases ⟨_, 1, rfl, rfl, rfl⟩ ?_) ?_
  · refine .letBind (tailBytes := 0) (.proj (value := .object (.heap 0)) rfl rfl rfl) ?_
    refine .letBind (tailBytes := 0) (.unbox (value := .scalar (.uint64 x)) rfl rfl rfl ?_)
      (.jump rfl (evalOne rfl) rfl)
    intro kind type
    have same : kind = .uint64 := by
      cases kind <;> first | rfl | exact absurd (congrArg Expr.constName! type) (by decide +kernel)
    subst kind
    exact .heap _ (.uint64 x) rfl rfl rfl rfl
  · exact .call (target := factorialDecl) (tailBytes := 0) rfl (evalOne rfl) rfl rfl rfl
      recursive (.dec rfl rfl (.dec rfl dec (.ret rfl)))

/-- The combined example executes both decrements after the recursive factorial
call. Its only charged allocations are the UInt64 box and the Option cell. -/
theorem crossFeatureShowcaseSourceExecution (x : UInt64) :
    ∃ (decl : LCNF.Decl .impure) (body : LCNF.Code .impure) (env : Env) (final : RuntimeState),
      showcaseProgram.findDecl? showcaseName = some decl ∧ decl.value = .code body ∧
      bindParams decl.params #[.scalar (.uint64 x), .object (.tagged 5)] = .ok env ∧
      UnifiedExecutionBudget showcaseProgram [] {} env body final (.returned (.scalar (.uint64 x)))
        (boxScalarAllocationBytes + constructorAllocationBytes someInfo) := by
  let before := roundTripRuntime x
  have fresh : Fresh before := by
    intro loc cell found
    change loc < 2
    cases loc with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k => contradiction
  obtain ⟨middle, value, recursive, _, immediate, _, _, heap, _⟩ :=
    factorialDerivation 5 fresh (.tagged 5)
  have fits : (5 : Nat).factorial ≤ maxTaggedPayload := by decide
  have returned : value = .object (.tagged 120) := immediate fits
  subst value
  have heapEq := heap fits
  obtain ⟨final, dec⟩ : ∃ final, decValue middle (.object (.heap 1)) 1 true = .ok final := by
    cases middle
    subst_vars
    exact ⟨_, rfl⟩
  exact ⟨showcaseDecl, codeOf showcaseDecl, mixedEnv x, final, rfl, rfl, rfl,
    showcaseDerivation x recursive dec⟩

private def runShowcase (entry : Name) (args : List Wasm.Value) : Option (List Wasm.Value) := do
  let compiled ← (checkUnifiedCompilation showcaseProgram).toOption
  let wasm := compiled.target.wasmModule
  let index ← wasm.findExport entry.toString
  let initial := initialStore compiled.symbolic wasm unifiedProvider
  match Wasm.run 4096 wasm index initial args compiled.hosts.env with
  | .Success values final => if final.host.failure?.isNone then some values else none
  | _ => none

-- Factorial's input and result use the tagged i32 representation.
#guard runShowcase factorialName [.i32 11] == some [.i32 241]
-- Wasm's call takes its arguments in operand-stack order.
#guard runShowcase showcaseName [.i32 11, .i64 0xfedcba9876543210] ==
  some [.i64 0xfedcba9876543210]

end Examples

end FirBlueprint.Targets.UnifiedFragment

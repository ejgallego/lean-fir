import FirBlueprint.Targets.UnifiedFragmentPreservation
import FirTalos.ConcreteObservationSensitivity

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.Examples

namespace ShowcaseCompiler
open private generated validated shape from FirBlueprint.Targets.UnifiedFragmentShowcaseAcceptance
private abbrev sym := generated.1
private theorem loweredRow : lowerSupported showcaseProgram = .ok sym := generated.2
private theorem valid : validateModule sym = .ok () := validated shape
end ShowcaseCompiler
open ShowcaseCompiler
open private resolveImports from FirTalos.ConcreteResolver

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def artifact : {target : FirTalos.AdaptedModule // FirTalos.adapt sym = .ok target} :=
  ⟨_, by
    simp only [FirTalos.adapt, valid, pure, Except.pure, Bind.bind, Except.bind]
    conv_lhs =>
      pattern List.mapM ..
      cbv
    simp only
    conv_lhs =>
      pattern Wasm.Module.validate _
      cbv⟩

section
attribute [local cbv_opaque] boxStep allocCtorStep getTagStep objectProjStep unboxStep decrementStep
  naturalLiteralStep externalStep

private def linked : {hosts : ResolvedHosts // resolveHosts sym = .ok hosts} :=
  ⟨_, by
    simp only [resolveHosts, valid, pure, Except.pure, Bind.bind, Except.bind]
    conv_lhs =>
      pattern resolveImports ..
      cbv⟩

end

private abbrev wasm := artifact.1.wasmModule
private abbrev hosts := linked.1
private abbrev start := initialStore sym wasm unifiedProvider

open private factorialDecl showcaseDecl someInfo from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private factorialDerivation mixedEnv from FirBlueprint.Targets.UnifiedFragmentPreservation
open private codeOf from FirBlueprint.Targets.CoreFragmentPreservation

private theorem compilerRows {symbolic target resolved}
    (lowered : lowerSupported showcaseProgram = .ok symbolic)
    (adapted : FirTalos.adapt symbolic = .ok target)
    (resolvedEq : resolveHosts symbolic = .ok resolved) :
    symbolic = sym ∧ target = artifact.val ∧ resolved = hosts := by
  obtain rfl := Except.ok.inj (lowered.symm.trans loweredRow)
  exact ⟨rfl, Except.ok.inj (adapted.symm.trans artifact.2),
    Except.ok.inj (resolvedEq.symm.trans linked.2)⟩

/-- The compiler-produced recursive export terminates for each represented natural
whose exact recursive allocation charge fits in the initial store. -/
theorem factorialUnifiedPreservation {symbolic target resolved}
    (lowered : lowerSupported showcaseProgram = .ok symbolic)
    (adapted : FirTalos.adapt symbolic = .ok target) (resolvedEq : resolveHosts symbolic = .ok resolved)
    (n : Nat) {runtime : RuntimeState} {input : Value} {st : Wasm.Store Host}
    {witness : RefinementWitness} {w : Word32}
    (state : ExecutionState unifiedProvider runtime st witness (factorialAllocationBytes n))
    (repr : ValueRel witness .tobject (.word32 w) input) (arg : NatArgument runtime input n) :
    ∃ final value, UnifiedExecutionBudget showcaseProgram [] runtime [(⟨`n⟩, input)]
        (codeOf factorialDecl) final (.returned value) (factorialAllocationBytes n) ∧
      NatArgument final value n.factorial ∧
      ConcreteExportTerminatesWith resolved.env target.wasmModule factorialName.toString st
        [physicalOfLane (.word32 w)] (RefinedReturnPost final value .tobject []) := by
  obtain ⟨final, value, run, argOut, _⟩ := factorialDerivation n state.related.heap.locationsBeforeNext arg
  refine ⟨final, value, run, argOut, ?_⟩
  exact unifiedCompilerPreservation (decl := factorialDecl) (inputValues := #[input]) (paramKinds := #[.tobject])
    (physicalArgs := [physicalOfLane (.word32 w)]) factorialAdmitted lowered adapted resolvedEq state.clear state.installed
    state.related state.objects state.tables state.budget rfl rfl rfl (by cbv) (.cons (.word32 repr) .nil) (by cbv) run

private theorem initialState {bytes} (fits : start.host.runtime.heap.AddressSpaceBudget bytes) :
    ExecutionState unifiedProvider {} start (initialWitness #[] #[]) bytes :=
  ⟨ConcreteRuntimeRel.moduleInitial #[] #[] [], by simp [FirBlueprint.Targets.CoreFragment.AllObjectFields],
    rfl, rfl, ⟨rfl, rfl⟩, fits⟩

private theorem factorialIndex : wasm.findExport factorialName.toString = some 13 := by cbv

open LCNF.ImpureType (tobject uint8)
open FirBlueprint.Contracts.UnifiedFragment (NatOperation)

private abbrev physical (w : Word32) := physicalOfLane (.word32 w)

private def operation (name : Name) (resultType : Expr) (kind : AbiKind) : FirTalos.ExternalOperation :=
  { name, paramTypes := #[tobject, tobject], resultType,
    signature := ⟨#[.tobject, .tobject], #[kind]⟩ }

private abbrev eqOp := operation ``Nat.decEq uint8 .uint8
private abbrev mulOp := operation ``Nat.mul tobject .tobject
private abbrev subOp := operation ``Nat.sub tobject .tobject

private def factorialFn : Wasm.Function := {
  params := [.i32], results := [.i32], locals := List.replicate 7 .i32
  body := [.call 7, .localSet 1, .call 8, .localSet 2, .localGet 0, .localGet 1,
    .call 9, .localSet 3, .block 0 0 [.localGet 3, .localSet 4, .br 0] [] [],
    .localGet 4, .const 1, .eq,
    .iff 0 0 [.localGet 2, .ret]
      [.localGet 0, .localGet 2, .call 11, .localSet 5, .localGet 5, .call 13,
       .localSet 6, .localGet 0, .localGet 6, .call 10, .localSet 7, .localGet 7, .ret] [] [],
    .unreachable] }

private theorem factorialFound : wasm.funcs[13 - wasm.imports.length]? = some factorialFn := by cbv

/-- An import with a successful concrete invocation can be used as a Wasm
call at any fuel bound, with its input stack in caller order. -/
private theorem importRun {idx : Nat} {imp : Wasm.ImportDecl} {hf : Wasm.HostFn Host}
    {st final : Wasm.Store Host} {args : List Wasm.Value} {value : Wasm.Value}
    (imported : wasm.imports[idx]? = some imp) (installed : hosts.env.funcs[idx]? = some hf)
    (arity : imp.params.length = args.length) (count : imp.results.length = 1)
    (invoked : hf.invoke st args.reverse = .Return [value] final) :
    Wasm.TerminatesWith hosts.env wasm idx st args (ExactReturnPost final value []) := by
  -- The showcase imports used here each return one value.
  unfold Wasm.TerminatesWith
  refine ⟨0, fun fuel _ => ⟨[value], final, ?_, ?_⟩⟩
  · simp only [Wasm.run.eq_def, imported, installed, arity, List.take_length, invoked, count,
      List.drop_length, List.append_nil]
    rfl
  · exact ⟨rfl, rfl⟩

private abbrev Call (idx : Nat) (st : Wasm.Store Host) (args : List Wasm.Value)
    (final : Wasm.Store Host) (value : Wasm.Value) :=
  Wasm.TerminatesWith hosts.env wasm idx st args (ExactReturnPost final value [])

private theorem eqCall {st final : Wasm.Store Host} {a b c : Wasm.Value}
    (h : (externalFn eqOp .uint8).invoke st [a,b] = .Return [c] final) : Call 9 st [b,a] final c :=
  importRun (idx := 9) (by rfl) (hf := externalFn eqOp .uint8) (by rfl) rfl rfl h

private theorem subCall {st final : Wasm.Store Host} {a b c : Wasm.Value}
    (h : (externalFn subOp .tobject).invoke st [a,b] = .Return [c] final) : Call 11 st [b,a] final c :=
  importRun (idx := 11) (by rfl) (hf := externalFn subOp .tobject) (by rfl) rfl rfl h

private theorem mulCall {st final : Wasm.Store Host} {a b c : Wasm.Value}
    (h : (externalFn mulOp .tobject).invoke st [a,b] = .Return [c] final) : Call 10 st [b,a] final c :=
  importRun (idx := 10) (by rfl) (hf := externalFn mulOp .tobject) (by rfl) rfl rfl h

open private FirBlueprint.Targets.CoreFragment.clearFailure_eq from FirBlueprint.Targets.CoreFragmentUniversal

private theorem smallLiteralCalls (st : Wasm.Store Host) (clear : st.host.failure? = none) :
    Call 7 st [] st (.i32 1) ∧ Call 8 st [] st (.i32 3) := by
  constructor
  · apply importRun (idx := 7) (by rfl) (hf := naturalLiteralFn 0) (by rfl) rfl rfl
    change Wasm.HostResult.Return _ (replaceHeap (clearFailure st) (clearFailure st).host.runtime.heap) = _
    rw [FirBlueprint.Targets.CoreFragment.clearFailure_eq clear]
    simp only [replaceHeap, FirBlueprint.Targets.CoreFragment.clearFailure_eq clear]
    rfl
  · apply importRun (idx := 8) (by rfl) (hf := naturalLiteralFn 1) (by rfl) rfl rfl
    change Wasm.HostResult.Return _ (replaceHeap (clearFailure st) (clearFailure st).host.runtime.heap) = _
    rw [FirBlueprint.Targets.CoreFragment.clearFailure_eq clear]
    simp only [replaceHeap, FirBlueprint.Targets.CoreFragment.clearFailure_eq clear]
    rfl

private theorem wpCall {idx : Nat} {s : Wasm.Locals} {st next : Wasm.Store Host} {x : Wasm.Value}
    {rest : Wasm.Program} {post : Wasm.Assertion Host} (call : Call idx st s.values next x)
    (tail : Wasm.wp wasm rest post next {s with values := [x]} hosts.env) :
    Wasm.wp wasm (.call idx :: rest) post st s hosts.env := by
  apply Wasm.wp_call_tw call
  rintro t vs ⟨ht, hv⟩
  subst t vs
  exact tail

local macro "showcase_locals" : tactic => `(tactic|
  simp (config := { decide := true }) only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_constI64_cons, Wasm.wp_eqI64_cons, Wasm.wp_br_cons, Wasm.wp_ret_cons,
    Wasm.Locals.get, Wasm.Locals.set?, Wasm.Function.numParams, Wasm.Function.toLocals,
    Wasm.ValueType.zero, List.take, List.drop, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.replicate, List.length, List.map, List.set,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte])

private theorem factorialPath {st compared final : Wasm.Store Host} {input answer : Wasm.Value}
    {flag : UInt32} (clear : st.host.failure? = none)
    (test : Call 9 st [.i32 1, input] compared (.i32 flag))
    (branch : (flag = 1 ∧ final = compared ∧ answer = .i32 3) ∨
      (flag ≠ 1 ∧ ∃ pred recur before middle,
        Call 11 compared [.i32 3, input] before pred ∧ Call 13 before [pred] middle recur ∧
        Call 10 middle [recur, input] final answer)) : Call 13 st [input] final answer := by
  obtain ⟨zero, one⟩ := smallLiteralCalls st clear
  apply terminatesWith_of_wp_body_at (function := factorialFn) (by rfl) factorialFound
  unfold factorialFn
  apply wpCall zero
  showcase_locals
  apply wpCall one
  showcase_locals
  apply wpCall test
  showcase_locals
  apply Wasm.wp_block_cons
  showcase_locals
  apply Wasm.wp_iff_cons rfl
  rcases branch with ⟨rfl, rfl, rfl⟩ | ⟨different, pred, recur, before, middle, subtract, recurse, multiply⟩
  · rw [ite_eq_left (by decide)]
    showcase_locals
    exact ⟨rfl, rfl⟩
  · simp only [different, ↓reduceIte, ne_eq, not_true_eq_false]
    showcase_locals
    apply wpCall subtract
    showcase_locals
    apply wpCall recurse
    showcase_locals
    apply wpCall multiply
    showcase_locals
    exact ⟨rfl, rfl⟩

open FirBlueprint.Targets (NatArgument)
open FirBlueprint.Targets.NatFragment (literalNatArgument)
open private factorialDecl showcaseDecl from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private factorialDerivation retainedArgument comparisonRuntime Retains literalHeap factorialProduct from FirBlueprint.Targets.UnifiedFragmentPreservation

private abbrev zeroWord := Word32.encodeImmediate 0 (by decide)
private abbrev oneWord := Word32.encodeImmediate 1 (by decide)

private theorem bytePhysical {w : Word32} {b : UInt8} {witness : RefinementWitness}
    (repr : ValueRel witness .uint8 (.word32 w) (.scalar (.uint8 b))) :
    physicalOfLane (.word32 w) = .i32 (UInt32.ofNat b.toNat) := by
  cases repr with | uint8 h => exact congrArg (fun n => Wasm.Value.i32 (UInt32.ofNat n)) h

private theorem multiplyImmediate {st final : Wasm.Store Host} {a b : Word32}
    {out : Wasm.Value} {l r : Nat} (fits : l * r ≤ maxImmediatePayload)
    (installed : st.host.externals = unifiedProvider)
    (left : FirBlueprint.Targets.decodeNaturalLane st.host.runtime.heap (.word32 a) = .ok l)
    (right : FirBlueprint.Targets.decodeNaturalLane st.host.runtime.heap (.word32 b) = .ok r)
    (ran : (externalFn mulOp .tobject).invoke st [physical a, physical b] = .Return [out] final) :
    out = physical (Word32.encodeImmediate (l * r) fits) := by
  let lanes : List LaneValue := [.word32 a, .word32 b]
  have decoded : decodePhysicalLanes 0 mulOp.signature.params.toList [physical a, physical b] =
      .ok lanes := by
    change decodePhysicalLanes 0 [.tobject, .tobject] _ = _
    simp [physical, lanes, decodePhysicalLanes, decodePhysicalLane, physicalOfLane, AbiKind.valueType,
      Word32.ofUInt32_ofNat_value, Bind.bind, Except.bind, pure, Except.pure]
  let req := concreteExternalRequest mulOp .tobject lanes.toArray
  have tagged : l * r ≤ maxTaggedPayload := fits.trans (by decide)
  have bounded : l * r < UInt64.size := Nat.lt_of_le_of_lt tagged (by decide)
  have allocated : allocateNatural st.host.runtime.heap (l * r) =
      .ok (st.host.runtime.heap, Word32.encodeImmediate (l * r) fits) := by
    simp only [allocateNatural, tagged, ↓reduceIte, encodeTagged, UInt64.toNat_ofNat_of_lt' bounded, fits, dite_true]
  have called : unifiedProvider.call req st.host.runtime =
      .ok (concreteNaturalExternalResponse st.host.runtime st.host.runtime.heap
        (Word32.encodeImmediate (l * r) fits)) := by
    change (do
      let l ← FirBlueprint.Targets.decodeNaturalLane st.host.runtime.heap (.word32 a)
      let r ← FirBlueprint.Targets.decodeNaturalLane st.host.runtime.heap (.word32 b)
      let (heap, word) ← allocateNatural st.host.runtime.heap (l * r)
      pure (concreteNaturalExternalResponse st.host.runtime heap word)) = _
    simp only [left, right, Bind.bind, Except.bind, allocated, pure, Except.pure]
  simp only [externalFn, externalStep, decoded, installed, ConcreteExternalImpl.invoke,
    show concreteExternalRequest mulOp .tobject lanes.toArray = req from rfl, called,
    Bind.bind, Except.bind, pure, Except.pure] at ran
  exact (Wasm.HostResult.Return.inj ran).1.symm |> List.cons.inj |> And.left

private theorem factorialRun (n : Nat) {runtime : RuntimeState} {input : Value}
    {st : Wasm.Store Host} {witness : RefinementWitness} {w : Word32} {reserve : Nat}
    (state : ExecutionState unifiedProvider runtime st witness (factorialAllocationBytes n + reserve))
    (repr : ValueRel witness .tobject (.word32 w) input) (arg : NatArgument runtime input n) :
    let result := factorialResult n runtime input
    ∃ final word next, witness.Extends next ∧
      ExecutionState unifiedProvider result.1 final next reserve ∧
      ValueRel next .tobject (.word32 word) result.2 ∧
      Call 13 st [physical w] final (physical word) ∧ (∀ fits : n.factorial ≤ maxImmediatePayload, physical word = physical (Word32.encodeImmediate n.factorial fits)) := by
  induction n generalizing st witness w runtime input reserve with
  | zero =>
    have zero : ValueRel witness .tobject (.word32 zeroWord) (.object (.tagged 0)) :=
      .tobject (.tagged (.immediate 0 (by decide)))
    obtain ⟨after, flag, next, growth, invoked, post, flagRel⟩ :=
      naturalExternalHostStep (op := .eq) eqOp rfl rfl rfl
        (reserve := reserve) (by simpa [factorialAllocationBytes, naturalBytes, NatOperation.evaluate] using state)
        repr zero arg (.tagged 0)
    have test := eqCall invoked
    rw [bytePhysical (b := 1) flagRel] at test
    exact ⟨after, oneWord, next, growth, post, .tobject (.tagged (.immediate 1 (by decide))),
      factorialPath state.clear test (.inl ⟨rfl, rfl, rfl⟩), fun _ => rfl⟩
  | succ n ih =>
    let compared := comparisonRuntime runtime input (n + 1)
    let beforeCall := semanticExternalRuntimeAfter (subOp.request #[input, .object (.tagged 1)]) compared
      (semanticNaturalExternalResponse compared n)
    let pred := (literal compared (.nat n)).2
    have zero : ValueRel witness .tobject (.word32 zeroWord) (.object (.tagged 0)) :=
      .tobject (.tagged (.immediate 0 (by decide)))
    obtain ⟨afterTest, flag, testW, testGrowth, tested, testState, flagRel⟩ := naturalExternalHostStep
      (op := .eq) eqOp rfl rfl rfl (reserve := factorialAllocationBytes (n+1) + reserve)
      (by simpa [naturalBytes, NatOperation.evaluate] using state) repr zero arg (.tagged 0)
    have test := eqCall tested
    rw [bytePhysical (b := 0) flagRel] at test
    have one : ValueRel testW .tobject (.word32 oneWord) (.object (.tagged 1)) :=
      .tobject (.tagged (.immediate 1 (by decide)))
    have current : NatArgument compared input (n+1) :=
      FirBlueprint.Targets.NatFragment.NatArgument.transportHeap arg rfl
    change ExecutionState unifiedProvider compared afterTest testW (factorialAllocationBytes (n+1) + reserve) at testState
    have subState : ExecutionState unifiedProvider compared afterTest testW
        (naturalAllocationBytes n + (factorialAllocationBytes n + (naturalAllocationBytes (n+1).factorial + reserve))) := by
      simpa only [factorialAllocationBytes, Nat.add_assoc] using testState
    obtain ⟨before, predWord, subW, subGrowth, subtracted, predState, predRel⟩ := naturalExternalHostStep
      (op := .sub) subOp rfl rfl rfl (reserve := factorialAllocationBytes n + (naturalAllocationBytes (n+1).factorial + reserve))
      subState (repr.witnessExtension testGrowth) one current (.tagged 1)
    have predArg : NatArgument beforeCall pred n := FirBlueprint.Targets.NatFragment.NatArgument.transportHeap
      (literalNatArgument compared n) rfl
    change ExecutionState unifiedProvider beforeCall before subW
      (factorialAllocationBytes n + (naturalAllocationBytes (n+1).factorial + reserve)) at predState
    obtain ⟨middleStore, rwrd, recW, recGrowth, middleState, recRel, recursive, _⟩ :=
      ih (runtime := beforeCall) (input := pred) (reserve := naturalAllocationBytes (n+1).factorial + reserve)
        (by simpa only [Nat.add_assoc] using predState) predRel predArg
    obtain ⟨mid, value, _, natural, _, _, keep, _, precise⟩ :=
      factorialDerivation (runtime := beforeCall) (input := pred) n predState.related.heap.locationsBeforeNext predArg
    rw [precise] at middleState recRel
    have keepBefore : Retains compared beforeCall :=
      (literalHeap (runtime := compared) testState.related.heap.locationsBeforeNext n).2
    have old := retainedArgument (fun loc cell found => keep loc cell (keepBefore loc cell found)) current
    have saved := repr.witnessExtension (testGrowth.trans (subGrowth.trans recGrowth))
    obtain ⟨final, word, next, mulGrowth, multiplied, endState, product⟩ := naturalExternalHostStep
      (op := .mul) mulOp rfl rfl rfl (reserve := reserve)
      (by simpa only [NatOperation.evaluate, naturalBytes, ← Nat.factorial_succ] using middleState)
      saved recRel old natural
    have step : factorialResult (n+1) runtime input = factorialProduct n input (mid, value) :=
      congrArg (factorialProduct n input) precise
    dsimp only
    rw [step]
    refine ⟨final, word, next, testGrowth.trans (subGrowth.trans (recGrowth.trans mulGrowth)),
      endState, product, factorialPath state.clear test (.inr ⟨by decide, _, _, before, middleStore,
        subCall subtracted, recursive, mulCall multiplied⟩), ?_⟩
    rw [Nat.factorial_succ]
    intro fits
    exact multiplyImmediate fits middleState.installed
      (FirBlueprint.Targets.decodeNaturalLane_refines middleState.related.heap saved old)
      (FirBlueprint.Targets.decodeNaturalLane_refines middleState.related.heap recRel natural) multiplied

/-- The exported factorial of tagged five returns the exact tagged word for 120. -/
theorem factorialUnified_5 :
    ∃ symbolic target resolved, lowerSupported showcaseProgram = .ok symbolic ∧
      validateModule symbolic = .ok () ∧ FirTalos.adapt symbolic = .ok target ∧
      resolveHosts symbolic = .ok resolved ∧
      ConcreteExportTerminatesWith resolved.env target.wasmModule factorialName.toString
        (initialStore symbolic target.wasmModule unifiedProvider) [.i32 11]
        (fun final results => final.host.failure? = none ∧ results = [.i32 241]) := by
  obtain ⟨symbolic, target, resolved, lowered, valid, adapted, linked⟩ := showcaseCompilerAcceptance
  obtain ⟨rfl, rfl, rfl⟩ := compilerRows lowered adapted linked
  have state := initialState (bytes := factorialAllocationBytes 5) (by constructor <;> decide +kernel)
  obtain ⟨_, _, _, _, idx, found, threshold, runs⟩ := factorialUnifiedPreservation lowered adapted linked 5 state
    (.tobject (.tagged (.immediate 5 (by decide)))) (.tagged 5)
  obtain rfl := Option.some.inj (found.symm.trans factorialIndex)
  obtain ⟨last, word, next, _, post, _, exactRun, exactWord⟩ := factorialRun (reserve := 0) 5 state
    (.tobject (.tagged (.immediate 5 (by decide)))) (.tagged 5)
  obtain ⟨traceFuel, trace⟩ := exactRun
  refine ⟨_, _, _, lowered, valid, adapted, linked, 13, factorialIndex, max traceFuel threshold, ?_⟩
  intro fuel enough
  obtain ⟨words, final, run, _, _, _, clear, _, _⟩ := runs fuel ((Nat.le_max_right ..).trans enough)
  obtain ⟨_, _, observed, rfl, rfl⟩ := trace fuel ((Nat.le_max_left ..).trans enough)
  obtain ⟨rfl, rfl⟩ := Wasm.Result.Success.inj (run.symm.trans observed)
  exact ⟨_, _, observed, clear, congrArg (· :: []) (exactWord (by decide))⟩

/-- The unified theorem at the mixed export carries the source final runtime
and fixes every returned bit of the UInt64 input. -/
theorem crossFeatureShowcaseUnifiedPreservation (x : UInt64) {symbolic target resolved}
    (lowered : lowerSupported showcaseProgram = .ok symbolic)
    (adapted : FirTalos.adapt symbolic = .ok target) (resolvedEq : resolveHosts symbolic = .ok resolved) :
    ∃ final, UnifiedExecutionBudget showcaseProgram [] {} (mixedEnv x) (codeOf showcaseDecl) final
        (.returned (.scalar (.uint64 x))) (boxScalarAllocationBytes + constructorAllocationBytes someInfo) ∧
      ConcreteExportTerminatesWith resolved.env target.wasmModule showcaseName.toString
      (initialStore symbolic target.wasmModule unifiedProvider) [.i32 11, .i64 x]
      (fun store results => RefinedReturnPost final (.scalar (.uint64 x)) .uint64 [] store results ∧
        results = [.i64 x]) := by
  obtain ⟨rfl, rfl, rfl⟩ := compilerRows lowered adapted resolvedEq
  obtain ⟨decl, body, env, final, found, source, bind, run⟩ := crossFeatureShowcaseSourceExecution x
  have actual : showcaseProgram.findDecl? showcaseName = some showcaseDecl := rfl
  obtain rfl := Option.some.inj (found.symm.trans actual)
  have eq : body = codeOf showcaseDecl := by injection source.symm
  subst body
  have envEq : env = mixedEnv x := Except.ok.inj bind.symm
  subst env
  have state := initialState (bytes := boxScalarAllocationBytes + constructorAllocationBytes someInfo)
    (by constructor <;> decide +kernel)
  have args : ConstructorArgumentsRelated (initialWitness #[] #[]) [.uint64, .tobject] [.i64 x, .i32 11]
      [.scalar (.uint64 x), .object (.tagged 5)] := .cons (.word64 .uint64) (.cons (.word32 (.tobject (.tagged (.immediate 5 (by decide))))) .nil)
  obtain ⟨idx, exported, threshold, runs⟩ := unifiedCompilerPreservation (paramKinds := #[.uint64, .tobject])
    (resultKind := .uint64) showcaseAdmitted lowered adapted resolvedEq state.clear state.installed state.related state.objects state.tables
    state.budget found source bind (by cbv) args (by cbv) run
  refine ⟨final, run, idx, exported, threshold, fun fuel enough => ?_⟩
  obtain ⟨vs, st, ran, post⟩ := runs fuel enough
  exact ⟨vs, st, ran, post, RefinedReturnPost.uint64_values post⟩

theorem crossFeatureShowcaseUnified_word :
    ∃ symbolic target resolved final, lowerSupported showcaseProgram = .ok symbolic ∧
      validateModule symbolic = .ok () ∧ FirTalos.adapt symbolic = .ok target ∧
      resolveHosts symbolic = .ok resolved ∧
      ConcreteExportTerminatesWith resolved.env target.wasmModule showcaseName.toString
        (initialStore symbolic target.wasmModule unifiedProvider) [.i32 11, .i64 0xfedcba9876543210]
        (fun store results => RefinedReturnPost final (.scalar (.uint64 0xfedcba9876543210)) .uint64 [] store results ∧
          results = [.i64 0xfedcba9876543210]) := by
  obtain ⟨_, _, _, lowered, valid, adapted, linked⟩ := showcaseCompilerAcceptance
  obtain ⟨final, _, ran⟩ := crossFeatureShowcaseUnifiedPreservation 0xfedcba9876543210 lowered adapted linked
  exact ⟨_, _, _, final, lowered, valid, adapted, linked, ran⟩

end FirBlueprint.Targets.UnifiedFragment.Examples

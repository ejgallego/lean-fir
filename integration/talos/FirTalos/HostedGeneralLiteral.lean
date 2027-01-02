module

public import FirTalos.HostedGeneralSimulationHelpers
import all Fir.Compiler.HeapLiterals
import all FirTalos.HostedContinuation
import all FirTalos.HostedAllocation
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedSteps

/-!
# Runtime literal execution with arbitrary source and target frames

Both allocators report the exact aligned request on a shortage. Successful
execution extends the address map and preserves every caller frame.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private literal_compiled keeps_result from Fir.Compiler.HeapLiterals
open private split_program from FirTalos.HostedContinuation
open private classified from FirTalos.HostedAllocation
open FirTalos.HostedSteps (failedStore)
open private persistentPreserved_refl persistentPreserved_alloc from FirTalos.HostedBalancedRC
open FirTalos.HostedSteps (PersistentPreserved)
open private literal_return from FirTalos.HostedSteps

/-- Runtime literal imports take no operands and leave exactly the
accepted result kind, even inside nested label contexts. -/
theorem checkInstructions_runtime_literal_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {lit : LCNF.LitValue} {k : AbiKind} :
    ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some s)
        [.call (.runtime (.literal lit k))] = .ok f →
      ∃ kind, f.fallthrough = some (s ++ [kind]) ∧ kind = k := by
  intro s flow valid
  have sig := checkInstructions_runtimeCall_sig_labels valid
  have h := (checkInstructions_call_exact_result_labels sig (kRes := k) rfl valid).1
  exact ⟨k, by simpa [RuntimeOp.signature] using h, rfl⟩

theorem runtimeLiteral_matches {lit : LCNF.LitValue} {p : Payload} {k : AbiKind}
    {v : Spec.Value .bits32}
    (runtime : RuntimeLiteral lit p) (accepts : k.acceptsLiteral lit = true)
    (obj : ∃ o, v = .object o) : ValueMatchesKind k v := by
  cases runtime <;> cases k <;> first | exact Or.inl obj | contradiction

private theorem runtimeLiteral_object
    {lit : LCNF.LitValue} {p : Payload} {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} (runtime : RuntimeLiteral lit p)
    (value : Spec.literal h lit = .ok (h', v)) : ∃ obj, v = .object obj := by
  cases runtime with
  | nat n =>
      by_cases tagged : n ≤ WordSize.bits32.maxTaggedPayload
      · have tagged' : n ≤ Fir.Wasm.Bits32.maxImmediatePayload := by
          simpa [Fir.Wasm.Bits32.maxImmediatePayload] using tagged
        have value' := value
        simp only [Spec.literal] at value'
        rw [ite_eq_left tagged] at value'
        unfold Spec.tag at value'
        rw [dite_eq_left tagged] at value'
        simp only [pure, Except.pure] at value'
        have pairEq : (h, .object (.tagged n tagged)) = (h', v) := Except.ok.inj value'
        have valueEq : .object (.tagged n tagged) = v := by
          simpa using congrArg Prod.snd pairEq
        exact ⟨.tagged n tagged, valueEq.symm⟩
      · have notTagged' : ¬ n ≤ Fir.Wasm.Bits32.maxImmediatePayload := by
          simpa [Fir.Wasm.Bits32.maxImmediatePayload] using tagged
        have value' := value
        simp only [Spec.literal] at value'
        rw [ite_eq_right tagged] at value'
        simp [Spec.alloc] at value'
        have pairEq : Spec.alloc h (.natural n) = (h', v) := Except.ok.inj value'
        have valueEq : .object (.heap h.size) = v := by
          simpa [Spec.alloc] using congrArg Prod.snd pairEq
        exact ⟨.heap h.size, valueEq.symm⟩
  | str text =>
      have value' := value
      simp [Spec.literal, Spec.alloc] at value'
      have pairEq : Spec.alloc h (.string text) = (h', v) := Except.ok.inj value'
      have valueEq : .object (.heap h.size) = v := by
        simpa [Spec.alloc] using congrArg Prod.snd pairEq
      exact ⟨.heap h.size, valueEq.symm⟩

private theorem persistentPreserved_payload_literal
    {lit : LCNF.LitValue} {p : Payload} {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} (runtime : RuntimeLiteral lit p)
    (source : p.source h = .ok (h', v)) : PersistentPreserved h h' := by
  cases runtime with
  | nat n =>
      by_cases tagged : n ≤ WordSize.bits32.maxTaggedPayload
      · have source' := source
        have tagged' : n ≤ Fir.Wasm.Bits32.maxImmediatePayload := by
          simpa [Fir.Wasm.Bits32.maxImmediatePayload] using tagged
        change Spec.literal h (.nat n) = .ok (h', v) at source'
        simp only [Spec.literal] at source'
        rw [ite_eq_left tagged] at source'
        unfold Spec.tag at source'
        rw [dite_eq_left tagged] at source'
        simp only [pure, Except.pure] at source'
        have pairEq : (h, .object (.tagged n tagged)) = (h', v) := Except.ok.inj source'
        have heapEq : h = h' := by simpa using congrArg Prod.fst pairEq
        cases heapEq
        exact persistentPreserved_refl h
      · have source' := source
        have notTagged' : ¬ n ≤ Fir.Wasm.Bits32.maxImmediatePayload := by
          simpa [Fir.Wasm.Bits32.maxImmediatePayload] using tagged
        change Spec.literal h (.nat n) = .ok (h', v) at source'
        simp only [Spec.literal] at source'
        rw [ite_eq_right tagged] at source'
        simp [Spec.alloc] at source'
        have pairEq : Spec.alloc h (.natural n) = (h', v) := Except.ok.inj source'
        have heapEq : (Spec.alloc h (.natural n)).1 = h' := by
          simpa [Spec.alloc] using congrArg Prod.fst pairEq
        rw [← heapEq]
        exact persistentPreserved_alloc
  | str text =>
      have source' := source
      change Spec.literal h (.str text) = .ok (h', v) at source'
      simp [Spec.literal, Spec.alloc] at source'
      have pairEq : Spec.alloc h (.string text) = (h', v) := Except.ok.inj source'
      have heapEq : (Spec.alloc h (.string text)).1 = h' := by
        simpa [Spec.alloc] using congrArg Prod.fst pairEq
      rw [← heapEq]
      exact persistentPreserved_alloc

private theorem source_runtimeLiteral_step
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue} {p : Payload}
    {tail : Spec.Code} {tDecl : ImpureType} {ctx : Fir.Wasm.Context}
    {code : List Fir.Wasm.Instruction}
    (runtime : RuntimeLiteral lit p)
    (literal : d.value = .lit lit)
    (type : ImpureType.ofExpr? d.type = some tDecl)
    (ctrl : st.control = .code sc (.let d tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx d = .ok code) :
    ∃ v, p.source st.rt.heap = .ok (next.rt.heap, v) ∧
      v.matchesType tDecl = true ∧ (∃ obj, v = .object obj) ∧
      next = { st with
        rt.heap := next.rt.heap
        control := .code (Spec.boundScope sc d.fvarId v) tail } := by
  obtain ⟨kind, abi, accepts, _⟩ := literal_compiled literal compiled
  obtain ⟨_, sourceValue, _, _, sourceLiteral, stateEq⟩ :=
    step_literal literal ctrl step compiled
  have payload : p.source st.rt.heap = .ok (next.rt.heap, sourceValue) := by
    rw [runtime.source]
    exact sourceLiteral
  have eval := evalLet_of_step ctrl step
  unfold Spec.evalLet at eval
  obtain ⟨t, needT, eval⟩ := Spec.bind_ok eval
  have sameType : t = tDecl := Option.some.inj ((Spec.need_ok needT).symm.trans type)
  subst t
  have kept : (tDecl == .erased || tDecl == .void) = false :=
    keeps_result (Spec.need_ok needT) abi accepts
  dsimp only at eval
  rw [literal] at eval
  dsimp only at eval
  obtain ⟨⟨h', value⟩, valueRun, eval⟩ := Spec.bind_ok eval
  have evalLiteral : Spec.literal st.rt.heap lit = .ok (h', value) := valueRun
  have pairEq : (h', value) = (next.rt.heap, sourceValue) :=
    Except.ok.inj (evalLiteral.symm.trans sourceLiteral)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pairEq
  simp only [Spec.continueLet, Spec.checkedValue, kept, Bool.false_eq_true, ↓reduceIte] at eval
  obtain ⟨_, checked, eval⟩ := Spec.bind_ok eval
  obtain ⟨_, ensured, _⟩ := Spec.bind_ok checked
  have hMatches' : Spec.Value.matchesType value tDecl = true := Spec.ensure_ok ensured
  have object := runtimeLiteral_object runtime sourceLiteral
  have nextEq : next = Spec.State.mk
      (.code (Spec.boundScope sc d.fvarId value) tail) st.frames
      (Spec.Runtime.mk next.rt.heap st.rt.globals st.rt.world st.rt.trace) := by
    simpa [Spec.boundScope] using stateEq
  exact ⟨value, payload, hMatches', object, nextEq⟩

private theorem runtimeLiteral_trap
    {lit : LCNF.LitValue} {p : Payload} {kind : AbiKind}
    {store : Wasm.Store Host}
    (runtime : RuntimeLiteral lit p)
    (failure : p.run store.host.runtime.heap =
      .error (.target (.addressSpaceExhausted
        (store.host.runtime.heap.heapCursor + p.bytes)))) :
    ∃ hf message,
      FirTalos.Concrete.hostFn? (.literal lit kind) = some hf ∧
      hf.invoke store [] = .Trap (failedStore store p.bytes) message := by
  cases runtime with
  | nat n =>
      let failureValue : HostFailure := .runtime
        (.target (.memory (.addressSpaceExhausted
          (store.host.runtime.heap.heapCursor + (Payload.natural n).bytes))))
      let message := s!"FIR concrete host failure: {repr failureValue}"
      refine ⟨naturalLiteralFn n, message, rfl, ?_⟩
      have run : allocateNatural store.host.runtime.heap n =
          .error (.target (.addressSpaceExhausted
            (store.host.runtime.heap.heapCursor + (Payload.natural n).bytes))) := by
        simpa [Payload.run] using failure
      unfold naturalLiteralFn naturalLiteralStep
      simp only [clearFailure, run, trap, ConcreteError.toTrap, failedStore]
      rfl
  | str text =>
      let failureValue : HostFailure := .runtime
        (.target (.memory (.addressSpaceExhausted
          (store.host.runtime.heap.heapCursor + (Payload.string text).bytes))))
      let message := s!"FIR concrete host failure: {repr failureValue}"
      refine ⟨stringLiteralFn text, message, rfl, ?_⟩
      have run : allocateString store.host.runtime.heap text =
          .error (.target (.addressSpaceExhausted
            (store.host.runtime.heap.heapCursor + (Payload.string text).bytes))) := by
        simpa [Payload.run] using failure
      unfold stringLiteralFn stringLiteralStep
      simp only [clearFailure, run, trap, ConcreteError.toTrap, failedStore]
      rfl

/-- A source runtime literal step executes in two target steps at any caller
frame stack, or traps at the exact first call with a genuine exhaustion cut.
The failure branch uses the concrete allocation result. -/
theorem literal_step_exec_frames
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {time : Nat}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure}
    {lit : LCNF.LitValue} {p : Payload} {tail : Spec.Code} {tDecl : ImpureType}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (runtime : RuntimeLiteral lit p)
    (literal : d.value = .lit lit)
    (type : ImpureType.ofExpr? d.type = some tDecl)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    (∃ v out mem am',
      next = Spec.State.mk (.code (Spec.boundScope sc d.fvarId v) tail) sFrames
        (Spec.Runtime.mk next.rt.heap rt.globals rt.world rt.trace) ∧
      (∃ obj, v = .object obj) ∧ v.matchesType tDecl = true ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      am.Extends am' ∧ HeapRel tables next.rt.heap mem am' ∧
      (∀ reserve : Nat,
        store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + reserve) ∧
      Nonempty (LocalImage am' (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 2) =
        .inr ⟨replaceHeap store mem, .running out outer, wFrames⟩) ∨
    (∃ (failAt : Nat) (witness : ExhaustionWitness)
        (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
          initial failAt),
      (∀ reserve : Nat,
        store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        ¬ (heapBase + heapBytes next.rt.heap + reserve ≤ wordModulus)) ∧
      witness.stepIndex = failAt ∧
      classifyHeapTrap (viewEvents id) trap failAt cut.trapStore =
        .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
      (∃ s, atTime (returnMachine cache trap target.wasmModule hosts.env) initial failAt = .inr s) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (failAt + 1) =
        .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness)) := by
  obtain ⟨v, hPayload, hMatches, hObject, hNextEq⟩ :=
    source_runtimeLiteral_step runtime literal type rfl step compiled
  obtain ⟨kind, hAbi, hAccepts, hCode⟩ := literal_compiled literal compiled
  have hCodeEq : code = [.call (.runtime (.literal lit kind))] :=
    hCode.trans (runtime.emitted kind)
  have fullEmit : instructions source fn labels
      ([.call (.runtime (.literal lit kind)), .localSet d.fvarId]) = .ok program := by
    simpa [hCodeEq] using emitted
  obtain ⟨callIdx, destIdx, hCallIdx, hDestFound, hProgram⟩ := adapted_call_set fullEmit
  subst program
  let op : RuntimeOp := .literal lit kind
  have hParams : op.signature.params.size = 0 := by simp [op, RuntimeOp.signature]
  have hOutput : op.signature.results.size = 1 := by simp [op, RuntimeOp.signature]
  by_cases room : p.bytes ≤ wordModulus - store.host.runtime.heap.heapCursor
  · left
    obtain ⟨mem, addr, hRun⟩ := p.enough heap room
    obtain ⟨h', v', am', hSrc', hExt, hHeap', hValRel'⟩ := p.success heap hRun
    rw [hPayload] at hSrc'
    have pairEq : (next.rt.heap, v) = (h', v') := Except.ok.inj hSrc'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pairEq
    have hSpent := p.spent heap hRun
    have hCost := p.cost hPayload
    obtain ⟨hf, hSelected, hInvoke⟩ := literal_return runtime hRun kind
    obtain ⟨destIdx', out, hDestFound', hUpd, hPars, hLocals, hStack, _, hCallRun⟩ :=
      call_set (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
        (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
        adapted resolved fullEmit hSelected
        (by simpa [op] using hParams) (by simpa [op] using hOutput) hInvoke ls image.shape
        (fun _ => rfl) outer wFrames
    have hSameDest : destIdx' = destIdx := Option.some.inj (hDestFound'.symm.trans hDestFound)
    subst destIdx'
    have hDone := hCallRun initial time (by simpa using targetAt)
    let img' := image.assign hDestFound hExt hValRel' hUpd hPars hLocals
    refine ⟨v, out, mem, am', ?_, hObject, hMatches, ?_, hExt, hHeap', ?_,
      ⟨{ img' with reads := fun _ get => img'.reads (.inr trivial) get }⟩,
      hStack, by simpa using hDone⟩
    · rw [hNextEq]
    · rw [hNextEq] at hPayload
      exact persistentPreserved_payload_literal runtime hPayload
    · intro reserve hBudget
      change heapBytes rt.heap + p.bytes ≤ heapBytes next.rt.heap at hCost
      omega
  · right
    have lack : wordModulus - store.host.runtime.heap.heapCursor < p.bytes :=
      Nat.lt_of_not_ge room
    have hFail : p.run store.host.runtime.heap =
        .error (.target (.addressSpaceExhausted
          (store.host.runtime.heap.heapCursor + p.bytes))) := by
      cases runtime with
      | nat n => exact Payload.natural_insufficient n heap lack
      | str str => exact Payload.string_insufficient str heap lack
    obtain ⟨hf, message, hSelected, hInvoke⟩ := runtimeLiteral_trap (kind := kind) runtime hFail
    obtain ⟨row, hFoundImp, _⟩ := runtimeImport_at_of_callIndex hCallIdx
    obtain ⟨hExecTrap, hStepTrap⟩ :=
      trap_step (args := []) hostedAtomic (fun s => s.host.runtime.trace)
        (readReturn cache) (classifyHeapTrap (viewEvents id) trap) adapted resolved hCallIdx
        hSelected hParams hInvoke ls ls.values (.localSet destIdx :: outer) wFrames
    have hClass := classified (observe := viewEvents id) (fallback := trap)
      (initial := store) (n := time) lack
    let witness : ExhaustionWitness :=
      ⟨.heapMemory, "allocateObject", time, p.bytes,
        wordModulus - store.host.runtime.heap.heapCursor, lack⟩
    let cut : ValidCut (classifyHeapTrap (viewEvents id) trap)
        target.wasmModule hosts.env initial time := {
      state := ⟨store, .running ls (.call callIdx :: .localSet destIdx :: outer), wFrames⟩
      path := finitePath_of_atTime_returnMachine targetAt
      locals := ls
      id := callIdx
      rest := .localSet destIdx :: outer
      control := rfl
      imp := importDecl row
      imported := adaptedImport_at adapted hFoundImp
      trapStore := failedStore store p.bytes
      message := message
      failed := by simpa using hExecTrap }
    have hStop : atTime (returnMachine cache trap target.wasmModule hosts.env) initial
        (time + 1) = .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness) := by
      rw [atTime_succ, targetAt]
      exact (hStepTrap time).trans (congrArg Sum.inl hClass)
    refine ⟨time, witness, cut, ?_, rfl, hClass, ⟨_, targetAt⟩, hStop⟩
    intro reserve hBudget hFits
    have hCost := p.cost hPayload
    change heapBytes rt.heap + p.bytes ≤ heapBytes next.rt.heap at hCost
    omega

end FirTalos.HostedSteps

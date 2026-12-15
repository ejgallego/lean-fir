import FirBlueprint.Targets.PairCountAdapt
import FirBlueprint.Targets.PairCountSplit
import FirBlueprint.Targets.PairCallerTail
import FirBlueprint.Targets.PairCountSuffix
import FirBlueprint.Targets.PairCountGlobals
import FirBlueprint.Targets.PairCountInc
import FirBlueprint.Targets.PairCountDec
import FirBlueprint.Targets.PairAddressLocal
import FirBlueprint.Targets.PairHeader
import FirBlueprint.Targets.PairEnterProjection

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)
  {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}

/-- Structured state just before a suffix of the ownership schedule.
The checkpoint store and witness stay fixed throughout the prefix. -/
def Counting
    (spec : ConcreteSupportedExport q.source ctx (body q.steps) sym
      (entryRow q.steps) target hosts "main")
    (start : Wasm.Store Host) (w : RefinementWitness) (locals : Wasm.Locals)
    (n : Nat) (rest : List (Bool × Nat)) (st : Wasm.Store Host)
    (tape : Wasm.Program) (state : StructuredWasmState Host) : Prop :=
  ConcreteStructuredValidatedCodeOutcome q.source ctx (body q.steps) sym (entryRow q.steps)
    target hosts spec.toConcreteSupportedFunction rejectExternals [] (q.liveHeap 1) start
    w spec.sourceResultKind none [] 0 (q.liveHeap n) q.callerEnv
    (rcPrefix c rest (.let applyPair (.return r))) st locals tape w (q.counted n rest) state

variable {q} {spec : ConcreteSupportedExport q.source ctx (body q.steps) sym
    (entryRow q.steps) target hosts "main"}
  {start st : Wasm.Store Host} {w : RefinementWitness}
  {locals : Wasm.Locals} {tape : Wasm.Program} {state : StructuredWasmState Host}
  {n m : Nat} {pre rest : List (Bool × Nat)}

/-- Each balanced prefix uses exactly two structured steps per count
operation, preserving the caller's locals and the entry witness. -/
theorem Counting.advance
    (checkpoint : q.Counting spec start w locals n (pre ++ rest) st tape state)
    (balance : rcBalance n pre = some m) :
    ∃ next remaining after,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env)
        (2 * pre.length) state after ∧
      q.Counting spec start w locals m rest next remaining after ∧
      after.frames = state.frames := by
  induction pre generalizing n st tape state with
  | nil =>
    cases Option.some.inj balance
    exact ⟨st, tape, state, .refl _, checkpoint, rfl⟩
  | cons item pre ih =>
    obtain ⟨inc, amount⟩ := item
    obtain ⟨mid, store, code, count, first, next, frames, bal⟩ :
        ∃ mid store code count,
          FinitePath (StructuredWasmStep target.wasmModule hosts.env) 2 state mid ∧
          q.Counting spec start w locals count (pre ++ rest) store code mid ∧
          mid.frames = state.frames ∧ rcBalance count pre = some m := by
      cases inc
      · simp only [rcBalance] at balance
        split at balance <;> try contradiction
        rename_i lt
        have supported := q.dec_supported spec.localKindsExact lt
          (rcPrefix c (pre ++ rest) (.let applyPair (.return r)))
        have step := q.executeStep_counted_dec rejectExternals lt (pre ++ rest)
        unfold Counting at checkpoint
        obtain ⟨mid, store, code, path, next, _, frames⟩ :=
          checkpoint.advance_ordinaryDecrementWithFrames_of_step supported step
        exact ⟨mid, store, code, _, path, next, frames, balance⟩
      · simp only [rcBalance] at balance
        split at balance <;> try contradiction
        rename_i fits
        have supported := q.inc_supported (rcPrefix c (pre ++ rest) (.let applyPair (.return r)))
          spec.localKindsExact fits
        have step := q.executeStep_counted_inc rejectExternals n amount (pre ++ rest)
        unfold Counting at checkpoint
        obtain ⟨mid, store, code, path, next, _, frames⟩ :=
          checkpoint.advance_ordinaryIncrementWithFrames_of_step supported step
        exact ⟨mid, store, code, _, path, next, frames, balance⟩
    obtain ⟨final, remaining, after, tail, done, same⟩ := ih next bal
    refine ⟨final, remaining, after, ?_, done, same.trans frames⟩
    simpa only [List.length_cons, Nat.mul_succ, Nat.add_comm _ 2] using first.trans tail

/-- The state at any cut is poised to run exactly the remaining count
operations, then the dispatcher and the final store, load and return. -/
theorem Counting.remaining_code
    (checkpoint : q.Counting spec start w locals n rest st tape state)
    (all : ctx.closureCandidates? = none) :
    ∃ counts branch suffix,
      instructions sym (entryRow q.steps) [] (countCode rest) = .ok counts ∧
      instructions sym (entryRow q.steps) [] dispatch = .ok branch ∧
      counts.length = 2 * rest.length ∧
      state.control = .running locals
        (counts ++ branch ++ [.localSet 3, .localGet 3, .ret] ++ suffix) := by
  have focus := checkpoint.core.core.focus
  obtain ⟨counts, tail, front, last, whole⟩ :=
    codeAdaptedWithSuffix_rcPrefix_split (q.capture_result_local spec.localKindsExact) focus.adapted
  obtain ⟨branch, suffix, dispatchAdapted, tailEq⟩ :=
    q.caller_tail_tape_of_unfiltered spec.toConcreteSupportedFunction all last
  refine ⟨counts, branch, suffix, front, dispatchAdapted, q.countCode_adapt_length front, ?_⟩
  rw [focus.targetControlEq, whole, tailEq]
  simp only [List.append_assoc]

/-- The witness and the caller local name the same concrete cell.
Its header contains the *current* count and a single captured field. -/
theorem Counting.read_header
    (checkpoint : q.Counting spec start w locals n rest st tape state)
    (slot : locals.get 2 = some (.i32 (UInt32.ofNat heapBase))) :
    ∃ address header,
      w.locations.lookup? 0 = some address ∧ address.value = heapBase ∧
      state.store.host.runtime.heap.readLiveHeader address = .ok header ∧
      header.kind = .closure ∧ header.refCount.toNat = n ∧ header.aux2 = 1 := by
  have focus := checkpoint.core.core.focus
  obtain ⟨address, lookup, base, _⟩ := q.slot_address_at_heapBase focus.stateRelated slot
  obtain ⟨addr, header, _, mapped, read, kind, count, _, fixed, _⟩ :=
    q.liveHeap_header n focus.stateRelated.1.heap
  cases Option.some.inj (mapped.symm.trans lookup)
  rw [focus.targetStoreEq]
  exact ⟨_, header, mapped, base, read, kind, count, fixed⟩

/-- At every cut in the schedule the two machines agree on the live
closure. The Wasm count is visible in the header at the original address. -/
theorem Captured.prefix_path
    (checkpoint : q.Captured spec)
    (split : pre ++ rest = q.steps) :
    ∃ n start w locals st tape state address header,
      rcBalance 1 pre = some n ∧ rcBalance n rest = some q.owners ∧
      ExecSteps rejectExternals pre.length (q.counted 1 q.steps) (q.counted n rest) ∧
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) (3 + 2 * pre.length)
        (concreteStructuredFunctionEntry spec.targetFunction
          (initialStore sym target.wasmModule) q.inputs) state ∧
      q.Counting spec start w locals n rest st tape state ∧
      locals.get 2 = some (.i32 (UInt32.ofNat heapBase)) ∧
      w.locations.lookup? 0 = some address ∧ address.value = heapBase ∧
      state.store.host.runtime.heap.readLiveHeader address = .ok header ∧
      header.kind = .closure ∧ header.refCount.toNat = n ∧ header.aux2 = 1 := by
  obtain ⟨start, locals, code, w, captured, _, first, read, _, _, related⟩ := checkpoint
  have initial : q.Counting spec start w locals 1 (pre ++ rest) start code captured := by
    rw [split]
    exact related
  obtain ⟨n, _, _, prefixBalance, restBalance, steps⟩ := q.countTrace_split pre rest split
  obtain ⟨next, tape, state, path, after, _⟩ := initial.advance prefixBalance
  obtain ⟨address, header, measured⟩ := after.read_header read
  exact ⟨n, start, w, locals, next, tape, state, address, header, prefixBalance, restBalance,
    steps rejectExternals, first.trans path, after, read, measured⟩

/-- Use the validated transfer at the last cut, then return through the
saved caller. No execution of the target is assumed after capture. -/
theorem Captured.export
    (checkpoint : q.Captured spec)
    (all : ctx.closureCandidates? = none)
    (kind : spec.sourceResultKind = .tobject) :
    ConcreteExportTerminatesWith hosts.env target.wasmModule "main"
      (initialStore sym target.wasmModule) q.inputs
      (RefinedReturnPost q.consumed q.answer .tobject []) := by
  obtain ⟨n, start, w, locals, st, tape, state, _, _, balance, _, _, path, atCall, _⟩ :=
    checkpoint.prefix_path (List.append_nil q.steps)
  have last : n = q.owners := Option.some.inj (balance.symm.trans q.balanced)
  subst n
  obtain ⟨before, argc, entered, entryPath, inside, _⟩ :=
    q.enter_projection spec all kind atCall
  obtain ⟨steps, resumed, returnPath, _, related⟩ := q.resume_projection inside
  have params := (q.adapted_entryRow_shape
    (q.entryRow_body_adapted spec.toConcreteSupportedFunction).1).1
  have arity : q.inputs.length = spec.targetFunction.numParams := by
    rw [Wasm.Function.numParams, params]
    rfl
  exact q.finish_projection spec arity ((path.trans entryPath).trans returnPath) related

/-- Both the physical header at every schedule cut and the final postcondition
come from one validated execution prefix of the same compiled export. -/
theorem checked_count_path (q : Invocation) {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation q.source = .ok compiled)
    (bound : q.steps.length + 9 ≤ UInt32.size)
    (ha : q.a.toNat ≤ maxImmediatePayload) (hb : q.b.toNat ≤ maxImmediatePayload) :
    ∃ ctx, ∃ spec : ConcreteSupportedExport q.source ctx (body q.steps) compiled.symbolic
        (entryRow q.steps) compiled.target compiled.hosts "main",
      ctx.closureCandidates? = none ∧ q.Captured spec ∧
      ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule "main"
        (initialStore compiled.symbolic compiled.target.wasmModule) q.inputs
        (RefinedReturnPost q.consumed q.answer .tobject []) := by
  obtain ⟨ctx, spec, all, kind, path⟩ := q.checked_capture checked bound ha hb
  exact ⟨ctx, spec, all, path, path.export all kind⟩

/-- With the increment followed by the decrement, the header at the
fifth Wasm step reads two. Both projections finish with a single
result decoding to the requested input. -/
theorem projection_counted (first : Bool) :
    ∃ compiled, checkUnifiedCompilation (program first schedule) = .ok compiled ∧
      ∀ a b : UInt64, a.toNat ≤ maxImmediatePayload → b.toNat ≤ maxImmediatePayload →
      let request : Invocation := ⟨first, schedule, a, b, 1, rfl⟩
      let sym := compiled.symbolic
      let target := compiled.target
      let initial := initialStore sym target.wasmModule
      ∃ ctx, ∃ spec : ConcreteSupportedExport request.source ctx (body schedule) sym
          (entryRow schedule) target compiled.hosts "main",
        (∃ state, ∃ address : Word32, ∃ header,
          FinitePath (StructuredWasmStep target.wasmModule compiled.hosts.env) 5
            (concreteStructuredFunctionEntry spec.targetFunction initial request.inputs) state ∧
          address.value = heapBase ∧
          state.store.host.runtime.heap.readLiveHeader address = .ok header ∧
          header.kind = .closure ∧ header.refCount.toNat = 2 ∧ header.aux2 = 1) ∧
        ConcreteExportTerminatesWith compiled.hosts.env target.wasmModule "main"
          initial request.inputs (fun final results =>
            RefinedReturnPost request.consumed request.answer .tobject [] final results ∧
            ∃ word : Word32, results = [.i32 (UInt32.ofNat word.value)] ∧
              readTag final.host.runtime.heap word = .ok (if first then a else b)) := by
  obtain ⟨compiled, checked, _⟩ := projection_accepted first
  refine ⟨compiled, checked, ?_⟩
  intro a b ha hb
  let request : Invocation := ⟨first, schedule, a, b, 1, rfl⟩
  obtain ⟨ctx, spec, _, checkpoint, idx, entry, threshold, runs⟩ :=
    request.checked_count_path checked (by change 2 + 9 ≤ UInt32.size; decide) ha hb
  obtain ⟨n, _, _, _, _, _, state, address, header, bal, _, _, path, _, _, _, measured⟩ :=
    checkpoint.prefix_path (pre := [(true, 1)]) (rest := [(false, 1)]) rfl
  have two : n = 2 := Option.some.inj (bal.symm.trans rfl)
  subst n
  refine ⟨ctx, spec, ⟨state, address, header, path, measured⟩, idx, entry, threshold, ?_⟩
  intro fuel enough
  obtain ⟨results, final, run, post⟩ := runs fuel enough
  obtain ⟨_, word, stack, decoded, _⟩ := request.refinedReturnPost_answer post
  exact ⟨results, final, run, post, word, stack, decoded⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

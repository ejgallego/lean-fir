module

public import Batteries.Tactic.OpenPrivate
public import Fir.Compiler.HeapPartialApply
public import FirTalos.HostedClosureAllocation
public import FirTalos.HostedClosureCreate
public import FirTalos.HostedClosureTables
public import FirTalos.HostedMemSteps
import all FirTalos.HostedStoreAlloc
import all FirTalos.HostedMemSteps
import all FirTalos.HostedBalancedRC
import all Fir.Compiler.HeapPartialApply

/-!
# Partial applications from any state, with both kinds of hosts

The compiled let loads the captured arguments, calls the import and stores the
result. The import takes a released block or the frontier, or the run ends at
the call because the address space has no room. The statement is the one of the
other allocating lets (`LetEnds`). The trace may already have events, and the
frontier may lie anywhere.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedReuse
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open private grown_of_alloc from FirTalos.HostedStoreAlloc
open private Allocated.ends from FirTalos.HostedMemSteps
open private persistentPreserved_alloc from FirTalos.HostedBalancedRC
open FirTalos.HostedSteps (PersistentPreserved)
open private source_pap from Fir.Compiler.HeapPartialApply
open FirTalos.Concrete (representedKind)

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {m : AddrMap} {store : Wasm.Store Host} {guard : CallGuard}
  {f : Name} {arity fixed : Nat} {ks : Array AbiKind} {xs : Array (Spec.Value .bits32)} {lanes : Array LaneValue}

theorem closure_bytes_pos (ks : Array AbiKind) : 0 < (ClosureLayout.ofCaptures ks).allocationBytes :=
  Nat.lt_of_lt_of_le (by simp [headerBytes]) (align8_ge (headerBytes + captureSlotBytes * ks.size))

theorem pap_grown (rel : StoreRel tables h store m) (caps : Captures m ks xs lanes) (lt : xs.size < arity)
    (fits : arity < UInt32.size) (res : tables.resolves f ks = true) :
    let new := Spec.alloc h (.closure f arity xs)
    let ran := allocStep (allocateClosure · tables.dispatch tables.descriptors f arity ks lanes) store
    Grown tables h new.1 store m new.2 ran ∨ Full store (ClosureLayout.ofCaptures ks).allocationBytes ran := by
  rcases closure_step rel caps lt fits res with ok | ⟨e, error, ran⟩
  · exact .inl (grown_of_alloc ok)
  have lack : wordModulus - store.host.runtime.heap.heapCursor < (ClosureLayout.ofCaptures ks).allocationBytes := by
    apply Nat.lt_of_not_ge
    intro room
    have pos := closure_bytes_pos ks
    obtain ⟨t, a, ok⟩ := rel.heap.closure_room caps lt fits res (by omega)
    cases ok.symm.trans error
  cases error.symm.trans (closure_out_of_room rel.heap res caps lt fits lack)
  exact .inr ⟨lack, _, ran⟩

theorem pap_host (result : AbiKind) {args : List Wasm.Value} (rel : StoreRel tables h store m)
    (dispatch : store.host.closureDispatch = tables.dispatch)
    (descriptors : store.host.closureDescriptors = tables.descriptors) (count : args.length = fixed)
    (decoded : decodePhysicalLanes 0 ks.toList args = .ok lanes.toList) :
    ∃ g, FirTalos.Concrete.hostFnIn? (.lists guard) (.partialApply f arity fixed ks result) = some g ∧
      g.invoke store args =
        allocStep (allocateClosure · tables.dispatch tables.descriptors f arity ks lanes) store := by
  refine ⟨guard.wrap (.partialApply f arity fixed ks result)
    { partialApplyFn f arity fixed ks result with invoke := partialApplyReuse f arity fixed ks }, ?_, ?_⟩
  · simp [hostFnIn?, reusingFn?, hostFn?, reuseStep?, representedKind]
  · refine (Hosting.wrap_invoke (hosting := .lists guard) (tables := tables) (h := h) (am := m)
      (op := .partialApply f arity fixed ks result) ⟨rel.heap, rel.free⟩ trivial).trans ?_
    simp only [partialApplyReuse, count, ↓reduceIte, decoded, Array.toArray_toList]
    rw [allocStep_clear]
    simp only [clearFailure, dispatch, descriptors]

section Let
variable {spell : Name → String} {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {wFrames : List StructuredWasmFrame} {initial : StructuredWasmState Host} {ls : Wasm.Locals}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {sc : Spec.Scope .bits32} {program outer : Wasm.Program} {time : Nat}
  {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
  {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
  {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction} {raw : Array Spec.Arg}
  {reuse : FirTalos.Concrete.Hosting}

/-- The value of a successful partial application has the type of the binding. -/
theorem pap_matches (pap : d.value = .pap f raw) {v : Spec.Value .bits32} {h' : Spec.Heap .bits32}
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), sFrames, rt⟩ =
      .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, sFrames, { rt with heap := h' }⟩)
    {t : ImpureType} (type : ImpureType.ofExpr? d.type = some t) : v.matchesType t = true := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), sFrames, rt⟩ =
      .ok (.inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, sFrames, { rt with heap := h' }⟩) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, Spec.runCode] at run
  obtain ⟨_, eval, run⟩ := Spec.bind_ok run
  cases run
  unfold Spec.evalLet at eval
  obtain ⟨t', typed, eval⟩ := Spec.bind_ok eval
  cases (Spec.need_ok typed).symm.trans type
  dsimp only at eval
  rw [pap] at eval
  dsimp only at eval
  obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
  obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
  obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
  obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
  simp only [pure_bind, Spec.continueLet, Spec.alloc] at eval
  obtain ⟨w, checked, eval⟩ := Spec.bind_ok eval
  have same : w = v := by
    have := congrArg Spec.State.control (Except.ok.inj eval)
    simp only [Spec.Control.code.injEq, Spec.boundScope, Spec.Scope.mk.injEq, List.cons.injEq,
      Prod.mk.injEq] at this
    exact this.1.1.1.2
  subst w
  unfold Spec.checkedValue at checked
  split at checked
  next cond =>
    obtain ⟨_, erased, eq⟩ := Spec.bind_ok checked
    cases eq
    cases t <;> first | rfl | contradiction
  next =>
    obtain ⟨_, test, eq⟩ := Spec.bind_ok checked
    cases eq
    exact Spec.ensure_ok test

/-- A partial application is silent. -/
theorem pap_trace (pap : d.value = .pap f raw)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next) :
    next.rt.trace = rt.trace := by
  obtain ⟨_, _, _, _, _, _, _, _, state⟩ := source_pap pap rfl step
  rw [state]

/-- **The two ends of one emitted partial application**, for any captures on the stack. The source state
`next` binds the new closure. -/
theorem pap_call_ends {h : Spec.Heap .bits32} {kinds : Array AbiKind} {result : AbiKind} {arity fixed id_ : Nat}
    {xs : Array (Spec.Value .bits32)} {lanes : Array LaneValue} {args : List Wasm.Value}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts) (known : ClosuresResolve source)
    (dispatch : store.host.closureDispatch = source.closureDispatch)
    (descriptors : store.host.closureDescriptors = source.closureDescriptors)
    (heap : rt.heap = h) (rel : MemRel reuse (.ofModule source) h store.host.runtime.heap m)
    (called : callIndex? source (.runtime (.partialApply f arity fixed kinds result)) = some id_)
    (emittedCall : instructions source fn labels
      [.call (.runtime (.partialApply f arity fixed kinds result)), .localSet d.fvarId] = .ok program)
    (caps : Captures m kinds xs lanes) (lt : xs.size < arity) (fits : arity < UInt32.size)
    (count : kinds.size = fixed) (physical : args.length = fixed)
    (decoded : decodePhysicalLanes 0 kinds.toList args = .ok lanes.toList)
    (image : LocalImage m sc (fun _ => True) fn ls)
    (heapEq : next.rt.heap = (Spec.alloc h (.closure f arity xs)).1)
    (state : next = ⟨.code (Spec.boundScope sc d.fvarId (Spec.alloc h (.closure f arity xs)).2) tail,
      sFrames, { rt with heap := next.rt.heap }⟩)
    (matched : ∀ t, ImpureType.ofExpr? d.type = some t →
      ((Spec.alloc h (.closure f arity xs)).2).matchesType t = true)
    (atCall : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running { ls with values := args.reverse ++ ls.values } (program ++ outer), wFrames⟩) :
    LetEnds reuse (.ofModule source) target hosts fn cache trap initial store ls outer wFrames m d tail sFrames sc rt
      next (fun v => ∀ t, ImpureType.ofExpr? d.type = some t → v.matchesType t = true) (time + 2) := by
  subst h
  have shape := moduleClosures_of_callIndex (adapt_source_valid adapted) known called
  have res := (mem_moduleClosures.mp shape).2
  have persistent : PersistentPreserved rt.heap next.rt.heap := heapEq ▸ persistentPreserved_alloc
  have cost : heapBytes rt.heap + (ClosureLayout.ofCaptures kinds).allocationBytes = heapBytes next.rt.heap := by
    rw [heapEq, heapBytes_alloc, objectBytes_closure _ _ _ kinds caps.count]
  cases reuse with
  | lists guard =>
    obtain ⟨g, selected, ran⟩ := pap_host (guard := guard) (f := f) (arity := arity) result rel.toStore dispatch
      descriptors physical decoded
    have grown := pap_grown rel.toStore caps lt fits res
    dsimp only at grown
    rw [← heapEq, ← ran] at grown
    have ends := call_grown adapted resolved emittedCall selected
      (by simp [RuntimeOp.signature, count, physical]) (by simp [RuntimeOp.signature]) image (Nat.le_of_eq cost) grown
      (outer := outer) atCall
    exact Allocated.ends state ⟨_, rfl⟩ matched persistent ends
  | frontier =>
    have rel_ : HeapRel (.ofModule source) rt.heap store.host.runtime.heap m := rel
    by_cases room : store.host.runtime.heap.heapCursor + (ClosureLayout.ofCaptures kinds).allocationBytes ≤ wordModulus
    · obtain ⟨mem, a, alloc⟩ := rel_.closure_room caps lt fits res room
      obtain ⟨ext, post, val, cursor⟩ := rel_.alloc_closure caps lt fits res alloc
      obtain ⟨_, out, found, update, pars, locals, vals, _, times⟩ :=
        partialApply_call_set_segment (isAtomic := hostedAtomic) (observe := viewEvents id)
          (terminal := readReturn cache) (fallback := trap) (rest := outer) (frames := wFrames)
          adapted resolved emittedCall dispatch descriptors count.symm (physical.trans count.symm) decoded alloc
          image.shape (fun _ => rfl)
      let img := image.assign found ext val update pars locals
      rw [objectBytes_closure _ _ _ kinds caps.count] at cursor
      refine .inl ⟨_, out, mem, _, state, ⟨_, rfl⟩, matched, persistent, ext, ?_, fun reserve budget => by omega,
        ⟨{ img with reads := fun _ get => img.reads (.inr trivial) get }⟩, vals, times initial time atCall⟩
      rw [heapEq]; exact MemRel.plain post
    · have pos := closure_bytes_pos kinds
      have lack : wordModulus - store.host.runtime.heap.heapCursor <
          (ClosureLayout.ofCaptures kinds).allocationBytes := by omega
      obtain ⟨id', index, called', _, rfl⟩ := adapted_call_set emittedCall
      obtain ⟨witness, cut, idx, classified, live, stopped, _⟩ :=
        partialApply_exhaustion adapted resolved called' dispatch descriptors rel_ shape caps lt fits count.symm
          (physical.trans count.symm) decoded lack atCall
      exact .inr ⟨time, witness, cut, fun reserve budget bound => by omega, idx, classified, ⟨_, live⟩, stopped⟩

/-- What compilation emits for `let d := f raw`, and the two ends of its run. -/
theorem pap_ends (pap : d.value = .pap f raw) (program_ : ctx.program = mod.program)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileCode ctx (.let d tail) = .ok code)
    (emitted : instructions source fn labels code = .ok program)
    (image : LocalImage m sc (fun _ => True) fn ls) (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts) (known : ClosuresResolve source)
    (dispatch : store.host.closureDispatch = source.closureDispatch)
    (descriptors : store.host.closureDescriptors = source.closureDescriptors)
    (rel : MemRel reuse (.ofModule source) rt.heap store.host.runtime.heap m)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ (arity : Nat) (kinds : Array AbiKind) (result : AbiKind) (tailCode : List Fir.Wasm.Instruction)
        (tailProgram : Wasm.Program),
      letValueKind d = .ok result ∧ kinds.size = raw.size ∧
      code = ((raw.map operand).toList ++ [.call (.runtime (.partialApply f arity raw.size kinds result))]) ++
        [.localSet d.fvarId] ++ tailCode ∧
      compileCode ctx tail = .ok tailCode ∧ instructions source fn labels tailCode = .ok tailProgram ∧
      LetEnds reuse (.ofModule source) target hosts fn cache trap initial store ls (tailProgram ++ outer) wFrames m d
        tail sFrames sc rt next (fun v => ∀ t, ImpureType.ofExpr? d.type = some t → v.matchesType t = true)
        (time + (raw.size + 2)) := by
  obtain ⟨store', d', xs, args, kinds, result, id_, index, valueCode, tailCode, tailProgram, rest, _, same, _, found, boxed,
      lt, _, len, objects, nextEq, valueCompiled, codeShape, tailCompiled, tailEmitted, restEq, count, fields, _,
      values, decoded, called, _, emittedCall, _, atCall⟩ :=
    partialApply_reachedCall_noBudget (view := id) (seed := m) (isAtomic := hostedAtomic)
      (terminal := readReturn cache) (fallback := trap) (tables := .ofModule source) (hosts := hosts)
      (target := target) (before := ⟨store, .running ls (program ++ outer), wFrames⟩) (outer := outer)
      (st := ⟨.code sc (.let d tail), sFrames, rt⟩) rfl compiled ⟨program, emitted, rfl⟩ (.refl _) rel.heap image rfl
      pap step program_ (fun _ => rfl) (fun _ => rfl) initial targetAt
  subst store'
  subst rest
  dsimp only at nextEq
  have resultKind : letValueKind d = .ok result := by
    have value := valueCompiled
    unfold compileLetValue at value
    rw [pap] at value
    cases kind : letValueKind d with
    | error => simp [kind, bind, Except.bind] at value
    | ok k =>
      have decl : ctx.program.findDecl? f = some d' := by rw [program_]; exact found
      simp only [kind, bind, Except.bind, decl, ite_eq_right (Nat.not_le_of_lt lt)] at value
      cases loads : compilePartialArguments ctx d' raw with
      | error => simp [loads] at value
      | ok pair =>
        simp only [loads, pure, Except.pure, Except.ok.injEq] at value
        have last := congrArg List.getLast? (value.trans codeShape)
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.some.injEq, Instruction.call.injEq, CallTarget.runtime.injEq, RuntimeOp.partialApply.injEq] at last
        rw [last.2.2.2.2]
  have whole : code = valueCode ++ [.localSet d.fvarId] ++ tailCode := by
    obtain ⟨v', t', a, b, eq⟩ := compileCode_let_inv compiled
    cases a.symm.trans valueCompiled
    cases b.symm.trans tailCompiled
    exact eq
  have caps := Captures.of_fields (count.trans len.symm) fields objects values
  have fits : d'.params.size < UInt32.size := Nat.lt_trans
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp boxed).1).1).2)
    (by decide : 65536 < UInt32.size)
  have lt' : xs.size < d'.params.size := by rw [len]; exact lt
  have physical : (fieldValues (args.toList.map (fun arg => match arg with
      | .word32 word => word | _ => Word32.zero))).length = raw.size := by
    simp [fieldValues, values.1, len]
  have lanes_ : args.toList.map ConcreteValue.toLaneValue = (args.map ConcreteValue.toLaneValue).toList := by simp
  rw [lanes_] at decoded
  have heapEq : next.rt.heap = (Spec.alloc rt.heap (.closure f d'.params.size xs)).1 := by rw [nextEq]
  have state : next = ⟨.code (Spec.boundScope sc d.fvarId (Spec.alloc rt.heap (.closure f d'.params.size xs)).2) tail,
      sFrames, { rt with heap := next.rt.heap }⟩ := by rw [heapEq]; exact nextEq
  have matched : ∀ t, ImpureType.ofExpr? d.type = some t →
      ((Spec.alloc rt.heap (.closure f d'.params.size xs)).2).matchesType t = true :=
    fun t type => pap_matches pap (step.trans (congrArg _ state)) type
  refine ⟨d'.params.size, kinds, result, tailCode, tailProgram, resultKind, count, codeShape ▸ whole, tailCompiled,
    tailEmitted, ?_⟩
  rw [show time + (raw.size + 2) = time + raw.size + 2 by omega]
  exact pap_call_ends adapted resolved known dispatch descriptors rfl rel called emittedCall caps lt' fits count
    physical decoded image heapEq state matched atCall

end Let
end FirTalos.HostedReuse

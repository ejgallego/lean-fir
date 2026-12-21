import FirBlueprint.Targets.PapEntry
import FirBlueprint.Targets.ClosureHeader
import FirBlueprint.Targets.ClosureTakeFrame
import FirBlueprint.Targets.PapSuppliedOperands
import FirBlueprint.Targets.PapNamedPrefix
import FirBlueprint.Targets.PapCaptureCounts
import FirBlueprint.Targets.PapSnapshotLoads

/-!
# Executing a named transfer and the relocated dispatcher

The initial frame and the numeric shapes are inputs. The receiver store,
closure address lookup and local value at dispatch follow. The take
preserves the fresh box even when it consumes the closure.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}
  {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}

/-- Data at the boundary between reading the captures and the supplied
operands. Keep the exact witness, instruction suffix and surrounding stack
so that the next step must continue the same execution. -/
structure LoadedArm where
  /-- Function containing the dispatch instructions. -/
  sf : Fir.Wasm.Function
  /-- Store after matching the closure and loading its captures. -/
  after : Wasm.Store Host
  /-- Receiver locals used for the supplied operands. -/
  ls : Wasm.Locals
  /-- Extended witness relating the captured values to the loaded words. -/
  w : RefinementWitness
  /-- Resolved callback function index in this module. -/
  fi : Nat
  /-- Receiver slot for the callback result. -/
  ri : Nat
  /-- Remaining argument instructions, before the callback call. -/
  supplied : Wasm.Program
  /-- Physical captures in parameter order, reversed when pushed. -/
  vs : List Wasm.Value
  /-- Dispatch labels and saved calls at the selected arm. -/
  stack : List StructuredWasmFrame
  /-- State before the caller creates the closure. -/
  start : StructuredWasmState Host
  /-- Steps from the start through the last capture load. -/
  paid : Nat

/-- A successful dispatch reads all captures. A consumer may also request
a property of that very endpoint. -/
def NumericHop.Dispatch {h : NamedHop a} {n : UInt64} (p : NumericHop h n)
    (site : SaturatedClosureCallSite ctx decl env) (filter : Option (Array Name))
    (post : LoadedArm → Prop := fun _ => True) : Prop :=
  ∀ {sf : Fir.Wasm.Function} {front code suffix : Wasm.Program} {ri : Nat},
    lowerWithClosureTargetFilter ctx.program filter = .ok p.sm →
    sf.params.toList.map Prod.fst = h.receiver.params.toList.map (·.fvarId) →
    instructions p.sm sf [] (compileClosureDispatch ctx decl.fvarId site.closureId
      site.resultKind site.argumentCode site.argumentKinds) = .ok code →
    p.receiverPrefix front → p.receiver.body = front ++ (code ++ suffix) →
    findFVar? (functionBindings sf) decl.fvarId = some ri →
    ∀ (rest : Wasm.Program) (frames : List StructuredWasmFrame),
    ∃ (after : Wasm.Store Host) (ls saved : Wasm.Locals) (fi : Nat) (args : Wasm.Program)
        (misses : Nat),
      findFunctionTarget? p.sm d.name = some fi ∧
      instructions p.sm sf [] (compileFixedClosureFields site.closureId d ks.size caps.size ks ++
        site.argumentCode) = .ok args ∧
      ls.get h.index = some (.i32 (UInt32.ofNat p.addr.value)) ∧
      ls.values = [] ∧ p.framesAtDispatch ls saved ∧
      let start : StructuredWasmState Host :=
        ⟨p.initial, .running p.ls (p.code ++ rest), frames⟩
      let stack := List.replicate misses (StructuredWasmFrame.label 0 ls.values []) ++
        .label 0 ls.values (.localGet ri :: suffix) ::
          .call p.receiver.results.length p.ls.values saved rest :: frames
      let cost := p.code.length + front.length + 3 * (misses + 1)
      FinitePath (StructuredWasmStep p.m.wasmModule p.hosts.env) cost start
        ⟨after, .running ls (args ++ [.call fi, .localSet ri]), stack⟩ ∧
      ∃ w consumed loads supplied vs,
        p.w.Extends w ∧
        Fir.LeanIR.Impure.takeClosureApplication (replayBoxes h.before.runtime (receiverBox n))
          s.runtime.nextLocation = .ok (consumed, d.name, ks.size, caps) ∧
        ConcreteRuntimeRel after.host.runtime w consumed ∧ clearFailure after = after ∧
        instructions p.sm sf [] (compileFixedClosureFields site.closureId d ks.size caps.size ks) =
          .ok loads ∧
        instructions p.sm sf [] site.argumentCode = .ok supplied ∧
        args = loads ++ supplied ∧
        ConstructorArgumentsRelated w (ks.extract 0 caps.size).toList vs caps.toList ∧
        FinitePath (StructuredWasmStep p.m.wasmModule p.hosts.env) (cost + loads.length) start
          ⟨after, .running {ls with values := vs.reverse} (supplied ++ [.call fi, .localSet ri]),
            stack⟩ ∧
        post ⟨sf, after, ls, w, fi, ri, supplied, vs, stack, start, cost + loads.length⟩

/-- The prefix result for every module and every caller meeting the input conditions. -/
def PrefixDispatch (h : NamedHop a) (n : UInt64) (site : SaturatedClosureCallSite ctx decl env)
    (filter : Option (Array Name))
    (post : NumericHop h n → LoadedArm → Prop := fun _ _ => True) : Prop :=
  ∀ p : NumericHop h n, p.Dispatch site filter (post p)

variable {h : NamedHop a} {n : UInt64} {site : SaturatedClosureCallSite ctx decl env}
  {filter : Option (Array Name)}

/-- The witness keeps the original address, even if the last owner
has already been consumed. This records no liveness claim. -/
def NumericHop.mapped (p : NumericHop h n) (w : RefinementWitness) : Prop :=
  w.locations.lookup? s.runtime.nextLocation = some p.addr

/-- Carry facts about the witness and heap at this callback entry. -/
def withState (post : NumericHop h n → LoadedArm → Prop)
    (keep : NumericHop h n → RefinementWitness → MemoryState → Prop) (p : NumericHop h n)
    (q : LoadedArm) : Prop :=
  post p q ∧ keep p q.w q.after.host.runtime.heap

/-- The caller keeps its address mapping and all unspent address space. -/
def NumericHop.callerFrame (p : NumericHop h n) (w : RefinementWitness) (heap : MemoryState) : Prop :=
  p.mapped w ∧ p.reserve heap

/-- A dispatcher can start with the pre-box witness or its extension.
Choose once at the receiver boundary, before invoking the matcher. -/
private theorem prependWith
    {stores : ConcreteRuntimeState → RefinementWitness → Prop}
    {post : LoadedArm → Prop}
    (p : NumericHop h n)
    (call : lowerWithClosureTargetFilter ctx.program filter = .ok p.sm → p.ReceiverCall)
    (path : DispatchFrom site filter stores
      (replayBoxes h.before.runtime (receiverBox n)) s.runtime.nextLocation d ks caps)
    (parameter : site.closureId = h.parameter) (room : RetainRoom a)
    (prepare : ∀ {last w ls},
      lowerWithClosureTargetFilter ctx.program filter = .ok p.sm →
      ReceiverStores h.before.runtime (receiverBox n) last w →
      BoxedLocal h.before.runtime n p.dst last w ls →
      ∃ next, w.Extends next ∧ stores last next ∧
        ∀ q : LoadedArm, next.Extends q.w → q.ls = ls →
          findFunctionTarget? p.sm d.name = some q.fi →
          ConstructorArgumentsRelated q.w (ks.extract 0 caps.size).toList q.vs caps.toList →
          instructions p.sm q.sf [] site.argumentCode = .ok q.supplied →
          FinitePath (StructuredWasmStep p.m.wasmModule p.hosts.env) q.paid q.start
            ⟨q.after, .running {q.ls with values := q.vs.reverse ++ q.ls.values}
              (q.supplied ++ [.call q.fi, .localSet q.ri]), q.stack⟩ →
          ∀ consumed,
            takeClosureApplication (replayBoxes h.before.runtime (receiverBox n))
              s.runtime.nextLocation = .ok (consumed, d.name, ks.size, caps) →
            ConcreteRuntimeRel q.after.host.runtime q.w consumed → q.after.host.failure? = none →
            p.mapped q.w → p.reserve q.after.host.runtime.heap → post q) :
    p.Dispatch site filter post := by
  intro sf front code suffix ri lowered names numeric shape entry result rest frames
  obtain ⟨st,w₀,ls,saved,related,box,ext,dispatch,descriptors,installed,layouts,mapped,
      hit,empty,clear,framesAt,spare,pre⟩ := p.reach room (call lowered) shape entry rest frames
  obtain ⟨next,step,ready,finish⟩ := prepare lowered related box
  have index : findFVar? (functionBindings sf) h.parameter = some h.index :=
    parameterIndex h.distinct names h.valid
  rw [← parameter] at index
  obtain ⟨_,_,fi,args,after,m,_,_,_,_,_,_,target,adapt,_,cursor,
      ⟨w, consumed, app, kinds, growth, take, found, snapshot, runtime, clean⟩,run⟩ :=
    path lowered p.adapted p.resolved numeric ready (step.closureDispatch.trans dispatch)
      (step.closureDescriptors.trans descriptors) installed layouts
      (step.locations _ _ mapped) index result hit clear
  have arm := pre.trans (run ls.values suffix _)
  obtain ⟨loads, supplied, fields, arguments, split⟩ := instructions_append_eq_ok adapt
  obtain ⟨vs, assembly, flat, values⟩ :=
    assembleCaptures p.adapted p.resolved index hit found snapshot clean a.allocate.2.2 fields
  have loaded := assembly.structuredFinitePath flat (tail := ls.values)
    (rest := supplied ++ [.call fi, .localSet ri]) (frames :=
      List.replicate m (.label 0 ls.values []) ++ .label 0 ls.values (.localGet ri :: suffix) ::
        .call p.receiver.results.length p.ls.values saved rest :: frames)
  rw [← List.append_assoc, ← split] at loaded
  have full := arm.trans loaded
  refine ⟨after, ls, saved, fi, args, m, target, adapt, hit, empty, framesAt, arm,
    w, consumed, loads, supplied, vs, (ext.trans step).trans growth, take, runtime, clean, fields,
    arguments, split, values, ?_, finish _ growth rfl target values arguments full
      consumed take runtime (congrArg (fun st => st.host.failure?) clean.symm)
      (growth.locations _ _ (step.locations _ _ mapped))
      (fun tail room => (spare tail room).of_heapCursor_eq cursor)⟩
  simpa only [empty, List.append_nil] using full

/-- Dispatchers parameterized by the original receiver store still reach
the load boundary without requiring a witness for the new operand.
This variant has no program equality or name uniqueness assumption.
It takes the two receiver-call facts directly. -/
theorem DispatchFrom.prepend
    (path : DispatchFrom site filter (ReceiverStores h.before.runtime (receiverBox n))
      (replayBoxes h.before.runtime (receiverBox n)) s.runtime.nextLocation d ks caps)
    (parameter : site.closureId = h.parameter) (room : RetainRoom a) :
    ∀ p : NumericHop h n, p.ReceiverCall → p.Dispatch site filter :=
  fun p call => prependWith p (fun _ => call) path parameter room fun {_ _ _} _ stores _ =>
    ⟨_, .refl _, stores, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

/-- The newly allocated local remains related under the post-match witness.
When the supplied instructions read this box or erased slots, the callback
runs up to the first instruction of its body. -/
def CallbackReady (extra : LocalKinds) (args : Array (LCNF.Arg .impure))
    (actual : Array Value) (result : AbiKind)
    (post : LoadedArm → Fir.Wasm.Function → Wasm.Locals → Prop)
    (p : NumericHop h n) (q : LoadedArm) : Prop :=
  (∃ v, q.ls.get p.dst = some v ∧
    PhysicalValueRel q.w .tobject v (.object (.heap h.before.runtime.nextLocation))) ∧
  (readsBoxInputs extra q.sf p.dst args = true →
    BoxOperands p.dst h.before.runtime.nextLocation q.supplied actual.toList ∧
    ∃ args, ConstructorArgsReady q.ls q.supplied args ∧
      CallbackEntry p.m p.hosts.env p.sm q.after q.w q.ls d ks result caps actual
        q.vs args q.fi q.supplied [.localSet q.ri] q.stack q.start q.paid (post q))

/-- Use the witness for the actual box operation before dispatch. Its
extension through the matcher supplies the physical argument read. -/
theorem EntersDirectBody.prepend {result : AbiKind}
    {ready : MachineState} {extra : LocalKinds}
    {site : SaturatedClosureCallSite ctx decl ready.env}
    (path : EntersDirectBody site filter (replayBoxes h.before.runtime (receiverBox n))
      s.runtime.nextLocation d ks caps)
    (parameter : site.closureId = h.parameter) (room : RetainRoom a)
    (program : s.program = ctx.program) (unique : ctx.program.NamesUnique)
    (distinct : (d.params.map (·.fvarId)).toList.Nodup)
    (output : effectiveDeclarationResultKind? d = some result)
    (steps : OperandSteps h.entry ready extra)
    (count : ready.runtime.nextLocation = h.before.runtime.nextLocation + 1)
    (typed : SemanticValuesAtAbi ks.toList (caps ++ site.semanticArgs).toList)
    (post : LoadedArm → Fir.Wasm.Function → Wasm.Locals → Prop)
    (finish : ∀ q sf ls, (∀ rt callee,
        takeClosureApplication (replayBoxes h.before.runtime (receiverBox n))
          s.runtime.nextLocation = .ok (rt, d.name, ks.size, caps) →
        bindParams d.params (caps ++ site.semanticArgs) = .ok callee →
        FirTalos.Concrete.StateRelated sf rt callee q.after ls q.w) → post q sf ls) :
    PrefixDispatch h n site filter
      (withState (CallbackReady extra site.args site.semanticArgs result post) NumericHop.callerFrame) := by
  intro p
  apply prependWith (stores := fun c w => ConcreteRuntimeRel c w
    (replayBoxes h.before.runtime (receiverBox n)))
    p (fun lowered => p.receiverCall (program.symm ▸ unique) (by rw [program]; exact lowered))
    path parameter room
  intro last w ls lowered _ box
  obtain ⟨next,v,ext,rel,read,val⟩ := box
  refine ⟨next, ext, rel, ?_⟩
  intro q growth localEq target captured adapted loaded consumed take runtime clean mapped spare
  refine ⟨?_, mapped, spare⟩
  have localRead : q.ls.get p.dst = some v := localEq.symm ▸ read
  have value := val.witnessExtension growth
  refine ⟨⟨v, localRead, value⟩, ?_⟩
  intro inputs
  have supplied := readsBoxInputs.operands site steps count adapted inputs
  obtain ⟨args, _, ready, suffix⟩ := supplied.reads localRead value
  refine ⟨supplied, args, ready, enterCallback unique (program ▸ a.found) distinct (program ▸ a.params)
    output lowered p.adapted target typed captured ready suffix loaded (post q) ?_⟩
  intro sf ls locals
  apply finish q sf ls
  intro rt callee taken bind
  cases Except.ok.inj (take.symm.trans taken)
  exact ⟨runtime, clean, locals _ bind⟩

/-- Source runtime and bindings at the actual callback entry, for the
specific store and witness reached by this module's dispatcher. -/
def CallbackState (t : MachineState) (q : LoadedArm) (sf : Fir.Wasm.Function)
    (ls : Wasm.Locals) : Prop :=
  FirTalos.Concrete.StateRelated sf t.runtime t.env q.after ls q.w

/-- A successful closure take preserves every ordinary live scalar box.
The parent cannot be this box. Even if the captures alias it, its
reference count can only increase. -/
theorem boxAfterTake {rt after : RuntimeState} {addr loc : Location}
    {payload : BoxedScalar} {count : Nat}
    {fn : Name} {arity : Nat} {fixed : Array Value}
    (found : findCell? rt.heap addr = some {semanticBoxCell payload with rc := count})
    (taken : takeClosureApplication rt loc = .ok (after, fn, arity, fixed)) :
    ∃ rc, count ≤ rc ∧ findCell? after.heap addr =
      some {semanticBoxCell payload with rc} := by
  have different : addr ≠ loc := by
    obtain ⟨cell, hit, _, obj, _⟩ := takeClosure_cases taken
    rintro rfl
    cases Option.some.inj (found.symm.trans hit)
    contradiction
  obtain ⟨⟨object, rc, persistent, live⟩, hit, alive, same, pers, le⟩ :=
    (closureTake_frame taken).2 _ _ different found rfl
  dsimp only at alive same pers
  subst live object persistent
  exact ⟨rc, le, hit⟩

/-- Consumption cannot clear the freshly allocated receiver box. Even if
a capture aliases this location, retaining it can only raise the count. -/
theorem receiverBoxLive {rt after : RuntimeState} {n : UInt64} {loc : Location}
    {fn : Name} {arity : Nat} {fixed : Array Value}
    (taken : takeClosureApplication (replayBoxes rt (receiverBox n)) loc =
        .ok (after, fn, arity, fixed)) :
    ∃ rc, 1 ≤ rc ∧ findCell? after.heap rt.nextLocation =
      some {semanticBoxCell (.uint64 n) with rc} := by
  have fresh : findCell? (replayBoxes rt (receiverBox n)).heap rt.nextLocation =
      some (semanticBoxCell (.uint64 n)) := by
    simp [replayBoxes, receiverBox, alloc, findCell?]
    rfl
  exact boxAfterTake (payload := .uint64 n) (count := 1) fresh taken

/-- Neither allocation nor the optional retain changes any older cell. -/
theorem NamedHop.olderCell (h : NamedHop a) (n : UInt64)
    {l : Location} (older : l < s.runtime.nextLocation) :
    findCell? (replayBoxes h.before.runtime (receiverBox n)).heap l =
      findCell? s.runtime.heap l := by
  have different := (Nat.ne_of_lt older).symm
  have later : s.runtime.nextLocation + 1 ≠ l := (Nat.ne_of_lt (Nat.lt_succ_of_lt older)).symm
  obtain ⟨_, next, heap, _⟩ := h.pass.heap
  simp [replayBoxes, receiverBox, alloc, findCell?, next, heap, different, later]

/-- On return from a projection the caller recovers exactly the number
of extra references held before the named call. The receiver only boxes
its input before the take. A receiver-side retain would change the count.
The earlier captures cannot refer to the fresh parent. -/
theorem NumericHop.headerAfterTake (p : NumericHop h n)
    {rt : RuntimeState} {actual : ConcreteRuntimeState} {w : RefinementWitness}
    (taken : Fir.LeanIR.Impure.takeClosureApplication (replayBoxes h.before.runtime (receiverBox n))
        s.runtime.nextLocation = .ok (rt, d.name, ks.size, caps))
    (related : ConcreteRuntimeRel actual w rt) (mapped : p.mapped w) :
    ∃ count,
      findCell? h.before.runtime.heap s.runtime.nextLocation =
        some { object := .closure fn d.params.size caps, rc := 1 + count } ∧
      findCell? rt.heap s.runtime.nextLocation =
        some { object := .closure fn d.params.size caps, rc := count, live := count != 0 } ∧
      if count = 0 then
        actual.heap.readLiveHeader p.addr = .error (.deadObject p.addr)
      else
        LivePap rt s.runtime.nextLocation fn d.params.size caps ∧
        ∃ header, actual.heap.readLiveHeader p.addr = .ok header ∧
          header.kind = .closure ∧ header.refCount.toNat = count ∧ header.persistent = false := by
  obtain ⟨count, next, heap, _⟩ := h.pass.heap
  have before : findCell? h.before.runtime.heap s.runtime.nextLocation =
      some { object := .closure fn d.params.size caps, rc := 1 + count } := by
    simp [heap, findCell?]
  have present : findCell? (replayBoxes h.before.runtime (receiverBox n)).heap
      s.runtime.nextLocation = some { object := .closure fn d.params.size caps, rc := 1 + count } := by
    simp [replayBoxes, receiverBox, alloc, findCell?, next, heap]
  have absent : caps.toList.countP (retainsLocation s.runtime.nextLocation) = 0 := by
    apply retainCount_eq_zero.mpr
    intro mem
    exact (Nat.lt_irrefl _) (heapArgumentsBeforeNext p.state.1.heap p.state.2.2 a.read _ mem)
  obtain ⟨_, _, hit, _, _, changed⟩ := closureTake_effect taken
  cases Option.some.inj (hit.symm.trans present)
  have stored : findCell? rt.heap s.runtime.nextLocation =
      some { object := .closure fn d.params.size caps, rc := count, live := count != 0 } := by
    rw [changed, present]
    cases count <;> simp [absent]
  refine ⟨count, before, stored, ?_⟩
  split
  · rename_i zero
    exact (related.heap.deadCellRel (.mapped mapped) stored (by simp [zero])).readLiveHeader_eq
  · rename_i positive
    obtain ⟨_, header, _, found, read, kind, rc, fixed, _⟩ :=
      liveClosureHeader_of_liveHeapRel related.heap stored (by simp [positive]) rfl
    cases Option.some.inj (found.symm.trans mapped)
    exact ⟨⟨related.heap.locationsBeforeNext _ _ stored, _, stored, by simp [positive], rfl⟩,
      header, read, kind, rc, fixed⟩

theorem NumericHop.captureRoom (p : NumericHop h n)
    (space : InitialCaptureRoom a.start.runtime (inheritedOperands a.start.env a.extra a.args)) :
    CaptureRoom (replayBoxes h.before.runtime (receiverBox n)) s.runtime.nextLocation caps := by
  intro l cell mem found live
  have older := heapArgumentsBeforeNext p.state.1.heap p.state.2.2 a.read l mem
  rw [h.olderCell n older] at found
  rw [ite_eq_right (Nat.ne_of_lt older)]
  have short : caps.size < d.params.size := (evalArgs_size_of_ok a.read).symm ▸ a.short
  have width : caps.size + 1 < UInt32.size := Nat.lt_of_le_of_lt short p.resources.width
  rw [← InitialCaptureRoom.inherited_iff a.preparation a.read,
    ← InitialCaptureRoom.prepare_iff a.preparation width] at space
  exact space l cell mem older found live

open private push_runtime from FirBlueprint.Targets.PapReceiverStores

/-- Any covering lowering of the source reaches the selected arm
and pushes its captures. A supplied row reading the fresh UInt64 box
or erased slots then enters the actual adapted callback.
Its initial locals and post-match store relate to the source state `t`.
Keep the actual take for clients that need to track older caller cells. -/
theorem compiled_dispatch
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
    (unique : ctx.program.NamesUnique)
    (caller : SemanticEnvAtLocalKinds ctx.localKinds ready.env)
    (output : effectiveDeclarationResultKind? d = some result)
    (produces : result.isObjectLike = true)
    (expects : site.resultKind.isObjectLike = true)
    (space : InitialCaptureRoom a.start.runtime (inheritedOperands a.start.env a.extra a.args))
    (n : UInt64) (room : RetainRoom a)
    (effect : pending.runtime = replayBoxes h.before.runtime (receiverBox n)) :
    (∃ n, NamedEntry.CoreSteps n a.start t) ∧
    CallbackSource ready t decl k d (caps ++ site.semanticArgs) body ∧
    takeClosureApplication (replayBoxes h.before.runtime (receiverBox n)) s.runtime.nextLocation =
      .ok (t.runtime, d.name, ks.size, caps) ∧
    (∃ rc, 1 ≤ rc ∧ findCell? t.runtime.heap h.before.runtime.nextLocation =
      some {semanticBoxCell (.uint64 n) with rc}) ∧
    ∀ filter, PapCoverage ctx.program filter →
      PrefixDispatch h n (selectSite filter site) filter
        (withState (CallbackReady extra site.args site.semanticArgs result (CallbackState t))
          NumericHop.callerFrame) := by
  obtain ⟨path, typed, callState, take, paths⟩ := source_dispatch h site program steps clear control
    parameter classified fits push invoke entered same distinct unique caller output
    produces expects
  have count : ready.runtime.nextLocation = h.before.runtime.nextLocation + 1 := by
    rw [← push_runtime site control push, effect]
    rfl
  rw [effect] at paths take
  refine ⟨path, callState, take, receiverBoxLive take, ?_⟩
  intro filter coverage p
  exact EntersDirectBody.prepend (paths (p.captureRoom space) filter coverage) parameter room
    program unique distinct output steps count typed (CallbackState t)
    (fun _ _ _ state => state _ _ take callState.bound) p

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

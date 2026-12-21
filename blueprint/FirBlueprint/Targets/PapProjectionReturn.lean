import FirBlueprint.Targets.BindingIndex
import FirBlueprint.Targets.PapCallerCode
import FirBlueprint.Targets.PapProjectionValidation
import FirBlueprint.Targets.ReturnProjectionSafety
import FirBlueprint.Targets.PapValidatedRead
import FirBlueprint.Targets.PapCompiledPrefix
import FirBlueprint.Targets.PapResumeRead
import FirBlueprint.Targets.PapResumeTest
import FirBlueprint.Targets.PapResumeExit
import FirBlueprint.Targets.SourceFuel
import Fir.LeanIR.Passes.AlphaEqvCode

/-!
# Returning a projected parameter through a named receiver

Invert the actual lowered body and read its adapted local. Follow the saved
call frame and leave the failed match labels. Both sides stop before the
receiver continuation. If the receiver then returns a local, reconstruct
the caller bind frame using its value. The caller may continue with any
adapted code.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- The parameter row at this callback entry suffices to recover a returned
name. A bare return cannot introduce any body locals. -/
theorem projected_parameter {program : Fir.LeanIR.ImpureProgram} {name : Name}
    {filter : Option (Array Name)} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {d : LCNF.Decl .impure} {ks : Array AbiKind} {id : FVarId}
    {st : Wasm.Store Host} {ls : Wasm.Locals} {w : RefinementWitness}
    {rt : RuntimeState} {env : Env}
    {m : AdaptedModule} {result : AbiKind}
    (adapted : FirTalos.adapt sm = .ok m) (out : sf.results = #[result])
    (related : FirTalos.Concrete.StateRelated sf rt env st ls w)
    (unique : program.NamesUnique) (source : program.findDecl? name = some d)
    (lowered : lowerWithClosureTargetFilter program filter = .ok sm)
    (mem : sf ∈ sm.functions) (same : sf.name = d.name)
    (row : sf.params.toList = (d.params.toList.zip ks.toList).map (fun p => (p.1.fvarId, p.2)))
    (body : d.value = .code (.return id)) :
    (∃ p ∈ d.params.toList, p.fvarId.name = id.name) ∧
    ∃ kind, findLocalKind? ((d.params.toList.zip ks.toList).map
      (fun p => (p.1.fvarId, p.2))) id = some kind ∧
      kind.leanCompatible result = true ∧ SemanticBindingAtAbi env id kind := by
  obtain ⟨⟨ps, add, params⟩, origin, _⟩ := lowered_member unique source lowered mem same
  obtain ⟨compiled, locals⟩ := origin _ body
  obtain ⟨kind, found, code⟩ := projection_local_read compiled
  have empty := locals id rfl
  change findLocalKind? (functionBindings sf) id = some kind at found
  have compatible := checked_projection (kind := kind) adapted mem out code
    (by simpa [empty, params] using addDeclarationParams_names_nodup add)
    (by simpa [functionBindings] using found)
  obtain ⟨_, slot, entry⟩ := bindingIndex found
  have typed : SemanticBindingAtAbi env id kind := by
    intro value hit
    exact (related.resolve hit slot (kind := kind) (by rw [entry]; rfl)).choose_spec.2.semanticValueAtAbi
  have mem := List.mem_of_getElem? entry
  simp only [functionBindings, empty, Array.toList_empty, List.append_nil] at found mem
  refine ⟨?_, kind, row ▸ found, compatible, typed⟩
  rw [row] at mem
  obtain ⟨⟨p, _⟩, zip, pair⟩ := List.mem_map.mp mem
  exact ⟨p, (List.of_mem_zip zip).1, congrArg (fun u => u.1.name) pair⟩

/-- A source lookup in a projection body determines the numeric read and
the returned word. Its representation at any requested kind is equivalent
to the source value satisfying that kind. -/
theorem lowered_projection
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {filter : Option (Array Name)} {sm : Fir.Wasm.Module} {name : Name}
    {sf : Fir.Wasm.Function} {fn : Wasm.Function} {id : FVarId}
    {ls : Wasm.Locals} {w : RefinementWitness} {env : Env} {v : Value}
    (unique : program.NamesUnique) (source : program.findDecl? name = some d)
    (lowered : lowerWithClosureTargetFilter program filter = .ok sm)
    (mem : sf ∈ sm.functions) (same : sf.name = d.name)
    (adapt : FirTalos.function sm sf = .ok fn)
    (related : FirTalos.Concrete.EnvLocalsRelated w (functionBindings sf) env ls)
    (body : d.value = .code (.return id)) (hit : lookup env id = some v) :
    ∃ i rest physical,
      fn.body = .localGet i :: .ret :: rest ∧ ls.get i = some physical ∧
      ∀ k, SemanticValueAtAbi k v ↔ PhysicalValueRel w k physical v := by
  obtain ⟨compiled, _⟩ := (lowered_member unique source lowered mem same).2.1 _ body
  obtain ⟨_, code, target⟩ := function_preserves_body adapt
  obtain ⟨i, slot, rfl⟩ := projection_instructions compiled code
  obtain ⟨j, _, val, atId, _, read, typed⟩ := related hit
  cases Option.some.inj (slot.symm.trans atId)
  exact ⟨_, _, val, target, read, fun _ =>
    ⟨typed.ofSemanticValueAtAbi, PhysicalValueRel.semanticValueAtAbi⟩⟩

/-- Return into the exact receiver frame saved by an adapted callback.
The result slot need only be in bounds. -/
theorem CallbackEntry.project
    {prog : Fir.LeanIR.ImpureProgram} {name : Name}
    {d : LCNF.Decl .impure} {ks : Array AbiKind} {result : AbiKind}
    {sm : Fir.Wasm.Module} {m : AdaptedModule} {filter : Option (Array Name)}
    {idx ri : Nat} {w : RefinementWitness} {caps actual : Array Value}
    {env : Wasm.HostEnv Host} {st : Wasm.Store Host}
    {captured args : List Wasm.Value} {ls : Wasm.Locals} {supplied rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {start : StructuredWasmState Host} {paid : Nat}
    {post : Fir.Wasm.Function → Wasm.Locals → Prop}
    {id : FVarId} {locals : Env} {runtime : RuntimeState} {v : Value}
    (entry : CallbackEntry m env sm st w ls d ks result caps actual captured args
      idx supplied (.localSet ri :: rest) frames start paid post)
    (unique : prog.NamesUnique) (source : prog.findDecl? name = some d)
    (lowered : lowerWithClosureTargetFilter prog filter = .ok sm)
    (state : ∀ sf ls, post sf ls →
      FirTalos.Concrete.StateRelated sf runtime locals st ls w)
    (body : d.value = .code (.return id)) (hit : lookup locals id = some v)
    (room : ri < ls.params.length + ls.locals.length) :
    ConcreteRuntimeRel st.host.runtime w runtime ∧ st.host.failure? = none ∧
    ∃ physical updated, (∀ k, SemanticValueAtAbi k v ↔ PhysicalValueRel w k physical v) ∧
      ls.set? ri physical = some updated ∧ updated.get ri = some physical ∧
      ∃ sf fn callee saved,
        sf ∈ sm.functions ∧ sf.name = d.name ∧ FirTalos.function sm sf = .ok fn ∧
        FirTalos.Concrete.StateRelated sf runtime locals st callee w ∧
        FinitePath (StructuredWasmStep m.wasmModule env) (paid + supplied.length + 1) start
          ⟨st, .running callee fn.body, saved :: frames⟩ ∧
        FinitePath (StructuredWasmStep m.wasmModule env) 4
          ⟨st, .running callee fn.body, saved :: frames⟩
        ⟨st, .running {updated with values := ls.values} rest, frames⟩ := by
  obtain ⟨sf, mem, same, _, _, fn, adapt, _, _, _, _, _, ready, path⟩ := entry
  obtain ⟨runtimeRel, clear, related⟩ := state _ _ ready
  obtain ⟨i, _, physical, shape, read, value⟩ :=
    lowered_projection unique source lowered mem same adapt related body hit
  obtain ⟨next, set⟩ := locals_set?_exists (value := physical) room
  refine ⟨runtimeRel, clear, _, _, value, set, (localUpdate_of_set? set).1,
    sf, fn, _, _, mem, same, adapt, state _ _ ready, path, ?_⟩
  rw [shape]
  exact (projection_returning read).trans (papResume_returnCall_localSet_saved_path set)

section

variable {s t : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}
  {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
  {h : NamedHop a} {n : UInt64} {site : SaturatedClosureCallSite ctx decl env}
  {filter : Option (Array Name)} {p : NumericHop h n}

/-- Execute the projecting callback and unwind precisely the labels saved
at the match. The value relation uses the post-take witness. The same witness
relates the fresh box in the receiver just before the result write. -/
theorem NumericHop.Dispatch.project
    {extra : LocalKinds} {result : AbiKind} {id : FVarId}
    {ready : MachineState} {k : LCNF.Code .impure}
    {keep : NumericHop h n → RefinementWitness → MemoryState → Prop}
    (run : p.Dispatch site filter
      (withState (CallbackReady extra site.args site.semanticArgs result (CallbackState t)) keep p))
    (program : s.program = ctx.program) (unique : ctx.program.NamesUnique)
    (source : CallbackSource ready t decl k d (caps ++ site.semanticArgs) (.return id))
    {sf : Fir.Wasm.Function} {front code suffix : Wasm.Program} {ri : Nat}
    (lowered : lowerWithClosureTargetFilter ctx.program filter = .ok p.sm)
    (params : sf.params.toList.map Prod.fst = h.receiver.params.toList.map (·.fvarId))
    (numeric : instructions p.sm sf [] (compileClosureDispatch ctx decl.fvarId site.closureId
      site.resultKind site.argumentCode site.argumentKinds) = .ok code)
    (shape : p.receiverPrefix front) (entry : p.receiver.body = front ++ (code ++ suffix))
    (idx : findFVar? (functionBindings sf) decl.fvarId = some ri)
    (reads : readsBoxInputs extra sf p.dst site.args = true)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    ∃ value, lookup t.env id = some value ∧
      (∃ kind, findLocalKind? ((d.params.toList.zip ks.toList).map
        (fun p => (p.1.fvarId, p.2))) id = some kind ∧
        kind.leanCompatible result = true ∧ SemanticValueAtAbi kind value) ∧
      NamedEntry.CoreSteps 2 t (resumeReceiver ready t decl k value) ∧
    ∃ after ls saved w physical updated misses, ∃ loads supplied : Wasm.Program,
      instructions p.sm sf [] (compileFixedClosureFields site.closureId d ks.size caps.size ks)
        = .ok loads ∧
      instructions p.sm sf [] site.argumentCode = .ok supplied ∧
      ConcreteRuntimeRel after.host.runtime w t.runtime ∧ after.host.failure? = none ∧
      p.w.Extends w ∧ keep p w after.host.runtime.heap ∧ p.framesAtDispatch ls saved ∧
      (∀ k, SemanticValueAtAbi k value ↔ PhysicalValueRel w k physical value) ∧
      (result.isObjectLike = true → PhysicalValueRel w .tobject physical value) ∧
      (∃ word, ls.get p.dst = some word ∧
        PhysicalValueRel w .tobject word (.object (.heap h.before.runtime.nextLocation))) ∧
      ls.set? ri physical = some updated ∧ updated.get ri = some physical ∧
      let cost := p.code.length + front.length + 3 * (misses + 1)
      ∃ target callback callee inner,
        target ∈ p.sm.functions ∧ target.name = d.name ∧
        FirTalos.function p.sm target = .ok callback ∧
        FirTalos.Concrete.StateRelated target t.runtime t.env after callee w ∧
        let mid := StructuredWasmState.mk after (.running callee callback.body) (inner ++ frames)
        FinitePath (StructuredWasmStep p.m.wasmModule p.hosts.env)
          (cost + loads.length + supplied.length + 1)
          ⟨p.initial, .running p.ls (p.code ++ rest), frames⟩ mid ∧
        FinitePath (StructuredWasmStep p.m.wasmModule p.hosts.env) (4 + (misses + 1)) mid
        ⟨after, .running {updated with values := []} (.localGet ri :: suffix),
          .call p.receiver.results.length p.ls.values saved rest :: frames⟩ := by
  obtain ⟨after,ls,saved,fi,_,misses,_,_,_,empty,frame,_,w,_,loads,supplied,vs,
    ext,_,_,_,capCode,argCode,_,_,_,finish,kept⟩ :=
      run lowered params numeric shape entry idx rest frames
  obtain ⟨_,_,_,called⟩ := finish.2 reads
  have origin := called
  obtain ⟨sf, mem, same, row, out, _, _, _, _, _, _, _, state, _⟩ := origin
  obtain ⟨member, kind, found, compatible, typed⟩ :=
    projected_parameter p.adapted out state unique (program ▸ a.found) lowered mem same row
      source.internal
  obtain ⟨value, hit, advance⟩ := source.project member
  refine ⟨value, hit, ⟨_, found, compatible, typed hit⟩, advance, ?_⟩
  unfold compileClosureDispatch at numeric
  have room := adapted_read_in_bounds p.adapted p.found entry numeric idx
  have fit : ri < ls.params.length + ls.locals.length := frame.1.symm ▸ room
  obtain ⟨rel,clear,physical,next,rep,write,get,target,callback,callee,call,
    mem,same,adapt,state,path,returned⟩ :=
    called.project unique (program ▸ a.found) lowered (fun _ _ proof => proof) source.internal hit fit
  have broad (obj : result.isObjectLike = true) : PhysicalValueRel w .tobject physical value := by
    have outer : result.refines .tobject = true := by
      cases result <;> first | rfl | contradiction
    exact (rep _).mp ((typed hit).ofRefines
      (projection_result_refines compatible outer (.inr (fun _ => rfl))))
  let inner := call :: List.replicate misses (.label 0 ls.values []) ++
    [.label 0 ls.values (.localGet ri :: suffix),
     .call p.receiver.results.length p.ls.values saved rest]
  refine ⟨after,ls,saved,w,physical,next,misses,loads,supplied,capCode,argCode,rel,clear,ext,kept,
    frame,rep,broad,finish.1,write,get,target,callback,callee,inner,mem,same,adapt,state,?_⟩
  simp only [inner, List.cons_append, List.append_assoc, List.nil_append]
  refine ⟨path, ?_⟩
  have exit := returned.trans (structuredWasmLeaveReplicatedClosureLabelsFinitePath misses)
  rw [empty] at exit ⊢
  exact exit

end

/-- Writing the callback result cannot change another named slot. Only
the input slot and its value relation matter here. -/
theorem survivingLocal
    {bindings : LocalKinds} {env : Env} {w : RefinementWitness}
    {id dst : FVarId} {i j : Nat} {ls next : Wasm.Locals}
    {result : Wasm.Value} {value : Value} {kind : AbiKind}
    (different : id.name ≠ dst.name)
    (left : findFVar? bindings id = some i)
    (right : findFVar? bindings dst = some j)
    (write : ls.set? j result = some next)
    (read : ∃ word, ls.get i = some word ∧ PhysicalValueRel w kind word value)
    (hit : lookup env id = some value)
    (callback : Value) :
    lookup (bind env dst callback) id = some value ∧
      ∃ word, next.get i = some word ∧
        PhysicalValueRel w kind word value := by
  obtain ⟨word, before, rel⟩ := read
  have ne := findFVar?_ne_of_name_ne bindings different left right
  exact ⟨by simp [Fir.LeanIR.Impure.bind, Fir.LeanIR.Impure.lookup, Ne.symm different, hit],
    word, ((localUpdate_of_set? write).2 ne).trans before, rel⟩

/-- Mapped heap objects at different source locations have different words.
This identifies a returned object even when both payloads coincide. -/
theorem differentHeapWords
    {w : RefinementWitness} {k l : AbiKind} {x y : Location} {a b : Wasm.Value}
    (wf : w.WellFormed) (different : x ≠ y)
    (left : PhysicalValueRel w k a (.object (.heap x)))
    (right : PhysicalValueRel w l b (.object (.heap y))) :
    a ≠ b := by
  obtain ⟨addr, rfl, first⟩ := left.heapAddress
  obtain ⟨other, rfl, second⟩ := right.heapAddress
  intro eq
  have same := congrArg Word32.ofUInt32 (Wasm.Value.i32.inj eq)
  rw [Word32.ofUInt32_ofNat_value, Word32.ofUInt32_ofNat_value] at same
  exact different (wf.locationInjective x y addr first (same ▸ second))

/-- Reload and store the projected word, then read the selected local.
The two slots can coincide.
The rule leaves any outer call frames untouched. -/
theorem tail_yield {m : Wasm.Module} {env : Wasm.HostEnv Host} {after : Wasm.Store Host}
    {receiver : Wasm.Locals} {i j : Nat} {value result : Wasm.Value}
    {frames : List StructuredWasmFrame} (get : receiver.get i = some value)
    (read : receiver.get j = some result) :
    FinitePath (StructuredWasmStep m env) 4
      ⟨after, .running {receiver with values := []}
        [.localGet i, .localSet i, .localGet j, .ret], frames⟩
      ⟨after, .returning [result], frames⟩ := by
  have reload := structuredWasmReloadRestoredLocalFinitePath (m := m) (env := env) (after := after)
    (locals := {receiver with values := []}) (k := [.localGet j,.ret]) (frames := frames) get
  exact reload.trans (projection_returning (ls := {receiver with values := []}) read)

/-- The receiver saves the reloaded result and returns it. The enclosing
caller stores and returns it in turn. Their slots can be different. -/
theorem tail_returns {m : Wasm.Module} {env : Wasm.HostEnv Host} {after : Wasm.Store Host}
    {receiver caller : Wasm.Locals} {i j : Nat} {value : Wasm.Value}
    {frames : List StructuredWasmFrame} {stack : List Wasm.Value}
    (get : receiver.get i = some value)
    (fits : j < caller.params.length + caller.locals.length) :
    FinitePath (StructuredWasmStep m env) 8
      ⟨after, .running {receiver with values := []} [.localGet i, .localSet i, .localGet i, .ret],
        .call 1 stack caller [.localSet j, .localGet j, .ret] :: frames⟩
      ⟨after, .returning (value :: stack), frames⟩ := by
  let saved := {caller with values := stack}
  obtain ⟨next, set⟩ := locals_set?_exists (locals := saved) (value := value) (index := j) fits
  have yielded := tail_yield (m := m) (env := env) (after := after)
    (frames := .call 1 stack caller [.localSet j, .localGet j, .ret] :: frames) get get
  have written := yielded.trans (papResume_returnCall_localSet_saved_path
    (savedValues := caller.values) set)
  exact written.trans (projection_returning (ls := {next with values := stack})
    (localUpdate_of_set? set).1)

/-- After the receiver runs its producer lets, the saved frame still
contains the caller's continuation. The allocation and optional retain
do not change the original stack. -/
theorem NamedHop.savedCaller
    {s ready : MachineState} {fn : Name} {d : LCNF.Decl .impure} {ks : Array AbiKind}
    {caps : Array Value} {a : Capture s fn d ks caps} {extra : LocalKinds}
    (h : NamedHop a) (steps : OperandSteps h.entry ready extra) :
    ready.frames = .bind h.decl.fvarId h.cont h.before.env h.before.joins :: a.start.frames := by
  have frames : h.before.frames = s.frames := by
    generalize hb : h.before = first
    have pass := hb ▸ h.pass
    cases pass <;> rfl
  rw [steps.preserved.2, ← a.preparation.preserved.2, ← frames]
  rfl

section

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}
  {h : NamedHop a} {n : UInt64} {p : NumericHop h n}

private theorem core_program {first last : MachineState} {count : Nat}
    (steps : NamedEntry.CoreSteps count first last) : last.program = first.program := by
  induction steps with
  | refl => rfl
  | @step count first second last head _ ih =>
    have eq := Fir.LeanIR.Passes.AlphaEqv.coreStep_preserves_program first
    rw [head] at eq
    exact ih.trans eq

/-- The original continuation and lexical state, with the returned value
inserted and the runtime from the callback. -/
def NamedHop.restored (h : NamedHop a) (t : MachineState) (v : Value) : MachineState :=
  {t with
    control := .code h.cont
    env := bind h.before.env h.decl.fvarId v
    joins := h.before.joins, frames := a.start.frames}

/-- Cross the receiver's return and bind the result in the original
caller. The callback supplies the value stored by the receiver. Its
return may select another local preserved across this write. A distinct
closure binder still names the same address. Reading the address is
independent of whether the closure is still live. -/
theorem NumericHop.tailFocus
    {ready t : MachineState} {decl : LCNF.LetDecl .impure} {extra : LocalKinds}
    {after : Wasm.Store Host} {w : RefinementWitness}
    {ls saved receiver : Wasm.Locals} {i j : Nat} {physical : Wasm.Value} {value : Value}
    {returned : FVarId} {callback : Value} {selected : Nat} {projected : Wasm.Value}
    {kind ck : AbiKind} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (path : ∃ m, NamedEntry.CoreSteps m a.start t)
    (steps : OperandSteps h.entry ready extra)
    (rel : ConcreteRuntimeRel after.host.runtime w t.runtime) (clear : after.host.failure? = none)
    (growth : p.w.Extends w) (layout : p.framesAtDispatch ls saved)
    (mapped : p.mapped w)
    (ckAt : (functionBindings p.caller)[p.slot]?.map Prod.snd = some ck)
    (closureKind : ck = .object ∨ ck = .tobject)
    (lane : (functionBindings p.caller)[j]?.map Prod.snd = some kind)
    (slot : findFVar? (functionBindings p.caller) h.decl.fvarId = some j)
    (repr : PhysicalValueRel w kind physical value)
    (get : receiver.get i = some projected)
    (read : receiver.get selected = some physical)
    (hit : lookup (bind ready.env decl.fvarId callback) returned = some value)
    (size : ConcreteLocalFrameAligned p.caller s.runtime s.env p.initial p.ls p.w)
    (continuation : CodeAdaptedWithSuffix p.ctx p.sm p.caller p.labels h.cont rest) :
    NamedEntry.CoreSteps 2 (resumeReceiver ready t decl (.return returned) callback)
      (h.restored t value) ∧
    ∃ next : Wasm.Locals, next.values = p.ls.values ∧
      FinitePath (StructuredWasmStep p.m.wasmModule p.hosts.env) 6
        ⟨after, .running {receiver with values := []} [.localGet i, .localSet i, .localGet selected, .ret],
          .call 1 p.ls.values saved (.localSet j :: rest) :: frames⟩
        ⟨after, .running next rest, frames⟩ ∧
      ConcreteStructuredCodeFocus p.ctx p.sm p.caller p.labels t.runtime
        (bind h.before.env h.decl.fvarId value) h.cont after next rest w (h.restored t value)
        ⟨after, .running next rest, frames⟩ ∧
      (h.decl.fvarId.name ≠ a.decl.fvarId.name →
        lookup (h.restored t value).env a.decl.fvarId = some (.object (.heap s.runtime.nextLocation)) ∧
        next.get p.slot = some (.i32 (UInt32.ofNat p.addr.value))) := by
  let source := resumeReceiver ready t decl (.return returned) callback
  let yielding := {source with control := Control.yielded value}
  have stack := h.savedCaller (ready := ready) steps
  have pre : ConcreteStructuredBindFrameFocus p.ctx p.sm p.caller p.labels t.runtime
      h.before.env value h.decl.fvarId h.cont h.before.joins a.start.frames after saved
      p.ls.values rest frames [] w kind physical j yielding
      ⟨after, .returning [physical], .call 1 p.ls.values saved (.localSet j :: rest) :: frames⟩ := by
    refine ⟨?_, rfl, rfl, stack, rfl, rfl, rfl, continuation, ?_, ?_, slot, lane, repr⟩
    · exact (core_program path.choose_spec).trans
        (a.preparation.preserved.1.symm.trans p.program.symm)
    · obtain ⟨_, bound, _, store, _, rfl⟩ := layout
      have pointer : PhysicalValueRel w ck (.i32 (UInt32.ofNat p.addr.value))
          (.object (.heap s.runtime.nextLocation)) := by
        rcases closureKind with rfl | rfl
        · exact .word32 (.object (.mapped mapped))
        · exact .word32 (.tobject (.heap (.mapped mapped)))
      rw [h.pass.envEq]
      exact ⟨rel, clear, FirTalos.Concrete.EnvLocalsRelated.bind p.state.2.2 p.binder ckAt
        (localUpdate_of_set? store) growth pointer⟩
    · obtain ⟨_, _, _, store, _, rfl⟩ := layout
      obtain ⟨hp, hl⟩ := locals_lengths_of_set? store
      exact ⟨hp.trans size.1, hl.trans size.2⟩
  obtain ⟨last, stop, updated, next, step, write, _, suffix, focus, _, _, framesEq⟩ :=
    pre.advance (module := p.m.wasmModule) (hostEnv := p.hosts.env) (externals := rejectExternals)
  have pop : coreStep yielding = .next (h.restored t value) := by
    simp [yielding, source, resumeReceiver, coreStep, stack, NamedHop.restored]
  cases ExecResult.next.inj ((NamedEntry.executeStep_of_coreStep_next rejectExternals pop).symm.trans step)
  have done : stop = ⟨after, .running next rest, frames⟩ := by
    change stop.frames = frames at framesEq
    rw [← framesEq, ← focus.targetControlEq, ← focus.targetStoreEq]
  subst stop
  refine ⟨return_to_bind (id := returned) rfl hit stack,
    next, by rw [suffix], (tail_yield get read).trans write, focus, ?_⟩
  intro fresh
  have still : lookup (bind h.before.env h.decl.fvarId value) a.decl.fvarId =
      some (.object (.heap s.runtime.nextLocation)) := by
    rw [h.pass.envEq]
    simp [Fir.LeanIR.Impure.bind, lookup, fresh, Capture.bound, MachineState.continueWith, alloc]
  obtain ⟨_, readBack, related⟩ := focus.stateRelated.resolve still p.binder ckAt
  obtain ⟨_, rfl, address⟩ := related.heapAddress
  cases Option.some.inj (address.symm.trans mapped)
  exact ⟨still, readBack⟩

end

/-- An internal prefix runs identically with every external implementation. -/
private theorem corePrefix {first last : MachineState} {n : Nat} (impl : ExternalImpl)
    (steps : NamedEntry.CoreSteps n first last) : ExecSteps impl n first last := by
  induction steps with
  | refl => exact .refl _
  | step head _ ih => exact .step (NamedEntry.executeStep_of_coreStep_next impl head) ih

/-- Complete the two direct returns from the actual callback and
receiver steps. The caller has no further pending frame. -/
theorem finish_caller {first ready t : MachineState} {decl : LCNF.LetDecl .impure}
    {v callback : Value} {returned : FVarId} {env : Env} {joins : JoinEnv} {id : FVarId} {n fuel : Nat}
    (impl : ExternalImpl) (path : NamedEntry.CoreSteps n first t)
    (resume : NamedEntry.CoreSteps 2 t (resumeReceiver ready t decl (.return returned) callback))
    (caller : NamedEntry.CoreSteps 2 (resumeReceiver ready t decl (.return returned) callback)
      {t with control := .code (.return id), env := bind env id v, joins, frames := []})
    (enough : n + (2 + 4) ≤ fuel) :
    run fuel impl first = .done (observe t (.returned v)) := by
  apply FirBlueprint.Targets.SourceFuel.done_mono _ enough
  rw [FirBlueprint.Targets.SourceFuel.run_after_steps (corePrefix impl path),
      FirBlueprint.Targets.SourceFuel.run_after_steps (corePrefix impl resume)]
  change run (2 + 2) _ _ = _
  rw [FirBlueprint.Targets.SourceFuel.run_after_steps (corePrefix impl caller)]
  simp [run, executeStep, coreStep, lookupValue, observe]

/-- After execution reaches a projecting callback, the only
remaining source work is two steps into its receiver and four to finish. -/
theorem returning_projection {first ready t : MachineState} {decl : LCNF.LetDecl .impure}
    {v : Value} {env : Env} {joins : JoinEnv} {id : FVarId} {n fuel : Nat}
    (impl : ExternalImpl) (path : NamedEntry.CoreSteps n first t)
    (resume : NamedEntry.CoreSteps 2 t (resumeReceiver ready t decl (.return decl.fvarId) v))
    (stack : ready.frames = [.bind id (.return id) env joins])
    (enough : n + (2 + 4) ≤ fuel) :
    run fuel impl first = .done (observe t (.returned v)) := by
  exact finish_caller (id := id) (env := env) (joins := joins) impl path resume
    (return_to_bind (id := decl.fvarId) rfl (by simp [resumeReceiver]) stack) enough

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

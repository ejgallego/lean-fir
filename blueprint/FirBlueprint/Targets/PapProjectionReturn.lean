import FirBlueprint.Targets.PapProjectionValidation
import FirBlueprint.Targets.ReturnProjectionSafety
import FirTalos.ConcreteResidualLocalAlignment
import FirBlueprint.Targets.PapValidatedRead
import FirBlueprint.Targets.PapCompiledPrefix
import FirBlueprint.Targets.PapResumeRead
import FirBlueprint.Targets.PapResumeTest
import FirBlueprint.Targets.PapResumeExit
import FirBlueprint.Targets.SourceFuel

/-!
# Returning a projected parameter through a named receiver

Invert the actual lowered body and read its adapted local. Follow the saved
call frame and leave the failed match labels. Both sides stop before the
receiver continuation. Separate tail lemmas cover the case where receiver
and caller simply return their bindings.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open private findFVar?_kind_of_findLocalKind? from FirTalos.ConcreteReuseCapacityCacheCorrectness
open private findLocalKind?_eq_some_mem from FirTalos.ConcreteResidualLocalAlignment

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
  obtain ⟨_, compiled, locals⟩ := origin _ body
  obtain ⟨kind, found, code⟩ := projection_local_read compiled
  obtain ⟨layout, empty⟩ := locals id rfl
  rw [layout] at found
  have compatible := checked_projection (kind := kind) adapted mem out code
    (by simpa [empty, params] using addDeclarationParams_names_nodup add)
    (by simpa [empty] using found)
  have typed : SemanticBindingAtAbi env id kind := by
    intro value hit
    obtain ⟨_, slot, lane⟩ := findFVar?_kind_of_findLocalKind?
      (findLocalKind?_append_eq_some (right := sf.locals.toList) found)
    exact (related.resolve hit slot lane).choose_spec.2.semanticValueAtAbi
  refine ⟨?_, kind, row ▸ found, compatible, typed⟩
  obtain ⟨bound, mem, eq⟩ := findLocalKind?_eq_some_mem found
  rw [row] at mem
  obtain ⟨⟨p, _⟩, zip, pair⟩ := List.mem_map.mp mem
  exact ⟨p, (List.of_mem_zip zip).1, (congrArg (fun u => u.1.name) pair).trans eq⟩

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
  obtain ⟨_, compiled, _⟩ := (lowered_member unique source lowered mem same).2.1 _ body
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
at the match. The value relation uses the post-take witness. No claim about
other locals after the result write is needed. -/
theorem NumericHop.Dispatch.project
    {extra : LocalKinds} {result : AbiKind} {id : FVarId}
    {ready : MachineState} {k : LCNF.Code .impure}
    (run : p.Dispatch site filter
      (CallbackReady extra site.args site.semanticArgs result (CallbackState t) p))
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
      p.w.Extends w ∧ p.framesAtDispatch ls saved ∧
      (∀ k, SemanticValueAtAbi k value ↔ PhysicalValueRel w k physical value) ∧
      (result.isObjectLike = true → PhysicalValueRel w .tobject physical value) ∧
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
    ext,_,_,_,capCode,argCode,_,_,_,finish⟩ := run lowered params numeric shape entry idx rest frames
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
  refine ⟨after,ls,saved,w,physical,next,misses,loads,supplied,capCode,argCode,rel,clear,ext,
    frame,rep,broad,write,get,target,callback,callee,inner,mem,same,adapt,state,?_⟩
  simp only [inner, List.cons_append, List.append_assoc, List.nil_append]
  refine ⟨path, ?_⟩
  have exit := returned.trans (structuredWasmLeaveReplicatedClosureLabelsFinitePath misses)
  rw [empty] at exit ⊢
  exact exit

end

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
  have reload := structuredWasmReloadRestoredLocalFinitePath (m := m) (env := env) (after := after)
    (locals := {receiver with values := []}) (k := [.localGet i,.ret])
    (frames := .call 1 stack caller [.localSet j,.localGet j,.ret] :: frames) get
  have returned := reload.trans (projection_returning (ls := {receiver with values := []}) get)
  have written := returned.trans (papResume_returnCall_localSet_saved_path
    (savedValues := caller.values) set)
  exact written.trans (projection_returning (ls := {next with values := stack})
    (localUpdate_of_set? set).1)

private theorem OperandSteps.frames {first last : MachineState} {extra : LocalKinds}
    (steps : OperandSteps first last extra) : last.frames = first.frames := by
  induction steps with
  | nil => rfl
  | step _ _ _ _ ih => exact ih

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
  rw [steps.frames, ← a.preparation.frames, ← frames]
  rfl

/-- An internal prefix runs identically with every external implementation. -/
private theorem corePrefix {first last : MachineState} {n : Nat} (impl : ExternalImpl)
    (steps : NamedEntry.CoreSteps n first last) : ExecSteps impl n first last := by
  induction steps with
  | refl => exact .refl _
  | step head _ ih => exact .step (NamedEntry.executeStep_of_coreStep_next impl head) ih

/-- The receiver returns its binding and the outer caller does the same.
The two saved environments, join points and names need not coincide. -/
private theorem source_returns {ready t : MachineState} {decl : LCNF.LetDecl .impure}
    {v : Value} {env : Env} {joins : JoinEnv} {id : FVarId}
    (impl : ExternalImpl)
    (stack : ready.frames = [.bind id (.return id) env joins]) :
    run 4 impl (resumeReceiver ready t decl (.return decl.fvarId) v) =
      .done (observe t (.returned v)) := by
  simp [run, executeStep, coreStep, resumeReceiver, lookupValue, stack, observe]

/-- After execution reaches a projecting callback, the only
remaining source work is two steps into its receiver and four to finish. -/
theorem returning_projection {first ready t : MachineState} {decl : LCNF.LetDecl .impure}
    {v : Value} {env : Env} {joins : JoinEnv} {id : FVarId} {n fuel : Nat}
    (impl : ExternalImpl) (path : NamedEntry.CoreSteps n first t)
    (resume : NamedEntry.CoreSteps 2 t (resumeReceiver ready t decl (.return decl.fvarId) v))
    (stack : ready.frames = [.bind id (.return id) env joins])
    (enough : n + (2 + 4) ≤ fuel) :
    run fuel impl first = .done (observe t (.returned v)) := by
  apply FirBlueprint.Targets.SourceFuel.done_mono _ enough
  rw [FirBlueprint.Targets.SourceFuel.run_after_steps (corePrefix impl path),
      FirBlueprint.Targets.SourceFuel.run_after_steps (corePrefix impl resume)]
  exact source_returns impl stack

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

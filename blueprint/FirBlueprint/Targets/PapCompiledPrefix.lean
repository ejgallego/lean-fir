import FirBlueprint.Targets.PapSuppliedOperands
import FirBlueprint.Targets.PapNamedPrefix
import FirBlueprint.Targets.PapSnapshotLoads

/-!
# Executing a named transfer and both relocated dispatchers

The initial frame and the numeric shapes are inputs. The receiver store,
closure address lookup and local value at dispatch are consequences.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}
  {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}

open private findFVar?_append_eq_some_of_getElem? from FirTalos.ConcreteReuseCapacityCacheCorrectness

private theorem parameterIndex (h : NamedHop a) (sf : Fir.Wasm.Function)
    (names : sf.params.toList.map Prod.fst = h.receiver.params.toList.map (·.fvarId)) :
    findFVar? (functionBindings sf) h.parameter = some h.index := by
  have distinct : (sf.params.toList.map Prod.fst).Nodup := by
    rw [names]
    simpa using h.distinct
  have ids : (sf.params.toList.map (·.fst.name)).Nodup := by
    simpa only [List.map_map, Function.comp_def] using
      distinct.map (f := FVarId.name) (fun _ _ eq => congrArg FVarId.mk eq)
  have indexed : (sf.params.toList.map Prod.fst)[h.index]? = some h.parameter := by
    rw [names, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem h.valid]
    rfl
  rw [List.getElem?_map] at indexed
  cases hit : sf.params.toList[h.index]? with
  | none => simp [hit] at indexed
  | some pair =>
    obtain ⟨id,k⟩ := pair
    simp [hit] at indexed
    exact findFVar?_append_eq_some_of_getElem? ids hit (congrArg FVarId.name indexed)

/-- Data at the boundary between reading the captures and the supplied
operands. Keep the exact witness, instruction suffix and surrounding stack
so that the next step must continue the same execution. -/
structure LoadedArm where
  sf : Fir.Wasm.Function
  after : Wasm.Store Host
  ls : Wasm.Locals
  w : RefinementWitness
  fi : Nat
  ri : Nat
  supplied : Wasm.Program
  vs : List Wasm.Value
  stack : List StructuredWasmFrame
  start : StructuredWasmState Host
  paid : Nat

/-- A successful dispatch reads all captures. A consumer may also request
a property of that very endpoint. -/
def PrefixDispatch (h : NamedHop a) (n : UInt64) (site : SaturatedClosureCallSite ctx decl env)
    (filter : Option (Array Name))
    (post : NumericHop h n → LoadedArm → Prop := fun _ _ => True) : Prop :=
  ∀ (p : NumericHop h n) {sf : Fir.Wasm.Function} {front code suffix : Wasm.Program} {ri : Nat},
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
        post p ⟨sf, after, ls, w, fi, ri, supplied, vs, stack, start, cost + loads.length⟩

variable {h : NamedHop a} {n : UInt64} {site : SaturatedClosureCallSite ctx decl env}
  {filter : Option (Array Name)}

/-- A dispatcher can start with the pre-box witness or its extension.
Choose once at the receiver boundary, before invoking the matcher. -/
private theorem prependWith
    {stores : ConcreteRuntimeState → RefinementWitness → Prop}
    {post : NumericHop h n → LoadedArm → Prop}
    (path : DispatchFrom site filter stores
      (replayBoxes h.before.runtime (receiverBox n)) s.runtime.nextLocation d ks caps)
    (parameter : site.closureId = h.parameter) (room : RetainRoom a)
    (prepare : ∀ (p : NumericHop h n) {last w ls},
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
          post p q) :
    PrefixDispatch h n site filter post := by
  intro p sf front code suffix ri lowered names numeric shape entry result rest frames
  obtain ⟨st,w₀,ls,saved,related,box,ext,dispatch,descriptors,installed,layouts,mapped,
      hit,empty,clear,framesAt,pre⟩ := p.reach room shape entry rest frames
  obtain ⟨next,step,ready,finish⟩ := prepare p lowered related box
  have index := parameterIndex h sf names
  rw [← parameter] at index
  obtain ⟨_,_,fi,args,after,m,_,_,_,_,_,_,target,adapt,_,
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
    arguments, split, values, ?_, finish _ growth rfl target values arguments full⟩
  simpa only [empty, List.append_nil] using full

/-- Dispatchers parameterized by the original receiver store still reach
the load boundary without requiring a witness for the new operand. -/
theorem DispatchFrom.prepend
    (path : DispatchFrom site filter (ReceiverStores h.before.runtime (receiverBox n))
      (replayBoxes h.before.runtime (receiverBox n)) s.runtime.nextLocation d ks caps)
    (parameter : site.closureId = h.parameter) (room : RetainRoom a) :
    PrefixDispatch h n site filter :=
  prependWith path parameter room fun _ {_ _ _} _ stores _ =>
    ⟨_, .refl _, stores, fun _ _ _ _ _ _ _ => trivial⟩

/-- The newly allocated local remains related under the post-match witness.
When the supplied instructions read this box or erased slots, the callback
runs up to the first instruction of its body. -/
def CallbackReady (extra : LocalKinds) (args : Array (LCNF.Arg .impure))
    (actual : Array Value) (result : AbiKind)
    (p : NumericHop h n) (q : LoadedArm) : Prop :=
  (∃ v, q.ls.get p.dst = some v ∧
    PhysicalValueRel q.w .tobject v (.object (.heap h.before.runtime.nextLocation))) ∧
  (readsBoxInputs extra q.sf p.dst args = true →
    BoxOperands p.dst h.before.runtime.nextLocation q.supplied actual.toList ∧
    ∃ args, ConstructorArgsReady q.ls q.supplied args ∧
      CallbackEntry p.m p.hosts.env p.sm q.after q.w q.ls d ks result caps actual
        q.vs args q.fi q.supplied [.localSet q.ri] q.stack q.start q.paid)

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
    (typed : SemanticValuesAtAbi ks.toList (caps ++ site.semanticArgs).toList) :
    PrefixDispatch h n site filter (CallbackReady extra site.args site.semanticArgs result) := by
  apply prependWith (stores := fun c w => ConcreteRuntimeRel c w
    (replayBoxes h.before.runtime (receiverBox n))) path parameter room
  intro p last w ls lowered _ box
  obtain ⟨next,v,ext,rel,read,val⟩ := box
  refine ⟨next, ext, rel, ?_⟩
  intro q growth localEq target captured adapted loaded
  have localRead : q.ls.get p.dst = some v := localEq.symm ▸ read
  have value := val.witnessExtension growth
  refine ⟨⟨v, localRead, value⟩, ?_⟩
  intro inputs
  have supplied := readsBoxInputs.operands site steps count adapted inputs
  obtain ⟨args, _, ready, suffix⟩ := supplied.reads localRead value
  exact ⟨supplied, args, ready, enterCallback unique (program ▸ a.found) distinct (program ▸ a.params)
    output lowered p.adapted target typed captured ready suffix loaded⟩

open private push_runtime from FirBlueprint.Targets.PapReceiverStores

/-- The source enters the callback. Both modules reach the selected arm
and push its captures. A supplied row reading the fresh UInt64 box
or erased slots then enters the actual adapted callback. -/
theorem compiled_dispatch_both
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
        | .object (.heap x) => x == l | _ => false) < UInt32.size)
    (n : UInt64) (room : RetainRoom a)
    (effect : pending.runtime = replayBoxes h.before.runtime (receiverBox n)) :
    (∃ n, NamedEntry.CoreSteps n a.start t) ∧
    PrefixDispatch h n site none (CallbackReady extra site.args site.semanticArgs result) ∧
    PrefixDispatch h n (selectSite (targets ctx.program) site) (some (targets ctx.program))
      (CallbackReady extra site.args site.semanticArgs result) := by
  obtain ⟨path,typed,left,right⟩ := source_dispatch_both h site program steps clear control
    parameter classified fits push invoke entered same distinct ordinary unique caller output
    produces expects space
  have count : ready.runtime.nextLocation = h.before.runtime.nextLocation + 1 := by
    rw [← push_runtime site control push, effect]
    rfl
  rw [effect] at left right
  exact ⟨path, left.prepend parameter room program unique distinct output steps count typed,
    right.prepend parameter room program unique distinct output steps count typed⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

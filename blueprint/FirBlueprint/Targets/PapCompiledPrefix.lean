import FirBlueprint.Targets.PapNamedPrefix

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

/-- Reach the selected direct arm, with its numeric arguments still to run.
The result records the saved caller and each enclosing dispatch label. -/
def PrefixDispatch (h : NamedHop a) (n : UInt64) (site : SaturatedClosureCallSite ctx decl env)
    (filter : Option (Array Name)) : Prop :=
  ∀ (p : NumericHop h n) {sf : Fir.Wasm.Function} {code suffix : Wasm.Program} {ri : Nat},
    lowerWithClosureTargetFilter ctx.program filter = .ok p.sm →
    sf.params.toList.map Prod.fst = h.receiver.params.toList.map (·.fvarId) →
    instructions p.sm sf [] (compileClosureDispatch ctx decl.fvarId site.closureId
      site.resultKind site.argumentCode site.argumentKinds) = .ok code →
    p.receiver.body = .localGet p.input :: .call p.boxId :: .localSet p.dst :: (code ++ suffix) →
    findFVar? (functionBindings sf) decl.fvarId = some ri →
    ∀ (rest : Wasm.Program) (frames : List StructuredWasmFrame),
    ∃ (after : Wasm.Store Host) (ls saved : Wasm.Locals) (fi : Nat) (args : Wasm.Program)
        (misses : Nat),
      findFunctionTarget? p.sm d.name = some fi ∧
      instructions p.sm sf [] (compileFixedClosureFields site.closureId d ks.size caps.size ks ++
        site.argumentCode) = .ok args ∧
      ls.get h.index = some (.i32 (UInt32.ofNat p.addr.value)) ∧
      ls.values = [] ∧
      FinitePath (StructuredWasmStep p.m.wasmModule p.hosts.env)
        (p.code.length + 3 + 3 * (misses + 1))
        ⟨p.initial, .running p.ls (p.code ++ rest), frames⟩
        ⟨after, .running ls (args ++ [.call fi, .localSet ri]),
          List.replicate misses (.label 0 ls.values []) ++
            .label 0 ls.values (.localGet ri :: suffix) ::
              .call p.receiver.results.length p.ls.values saved rest :: frames⟩

/-- Discharge the store, mapping, local lookup and failure premises at the
actual boundary between the box and the first matcher. -/
theorem DispatchFrom.prepend {h : NamedHop a} {n : UInt64}
    {site : SaturatedClosureCallSite ctx decl env} {filter : Option (Array Name)}
    (path : DispatchFrom site filter (ReceiverStores h.before.runtime (receiverBox n))
      s.runtime.nextLocation d ks caps.size)
    (parameter : site.closureId = h.parameter) (room : RetainRoom a) :
    PrefixDispatch h n site filter := by
  intro p sf code suffix ri lowered names numeric entry result rest frames
  obtain ⟨post,next,ls,saved,related,dispatch,descriptors,installed,layouts,mapped,hit,empty,clear,pre⟩ :=
    p.reach room entry rest frames
  have index := parameterIndex h sf names
  rw [← parameter] at index
  obtain ⟨_,_,fi,args,after,m,_,_,_,_,_,_,target,adapt,_,run⟩ :=
    path lowered p.adapted p.resolved numeric related dispatch descriptors installed layouts
      mapped index result hit clear
  exact ⟨after, ls, saved, fi, args, m, target, adapt, hit, empty, pre.trans (run ls.values suffix _)⟩

private theorem oneBox {rt : RuntimeState} {xs : List (Expr × Value)} {n : UInt64}
    (eq : replayBoxes rt xs = replayBoxes rt (receiverBox n)) : xs = receiverBox n := by
  have count (ys) : (replayBoxes rt ys).nextLocation = rt.nextLocation + ys.length := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      rcases a with ⟨ty,v⟩
      simp [replayBoxes, alloc, ih, Nat.add_assoc]
  have len := congrArg RuntimeState.nextLocation eq
  rw [count, count] at len
  obtain ⟨⟨ty,v⟩,rfl⟩ := List.length_eq_one_iff.mp (Nat.add_left_cancel len)
  have heap := congrArg RuntimeState.heap eq
  simp [replayBoxes, receiverBox, alloc] at heap
  simp [receiverBox, heap]

/-- The same source run reaches a direct arm in each module, from before
the capture reads. Only the source heap effect is specialized to one UInt64 box. -/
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
    PrefixDispatch h n site none ∧
    PrefixDispatch h n (selectSite (targets ctx.program) site) (some (targets ctx.program)) := by
  obtain ⟨path,xs,eq,left,right⟩ := receiver_dispatch_both h site program steps clear control
    parameter classified fits push invoke entered same distinct ordinary unique caller output
    produces expects space
  have shape := oneBox (eq.symm.trans effect)
  rw [shape] at left right
  exact ⟨path, left.prepend parameter room, right.prepend parameter room⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

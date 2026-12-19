import FirBlueprint.Targets.PapSourceDispatch
import FirTalos.ConcreteSourceValidation

/-!
# Receiver allocations and the two dispatch paths

Read the source allocations once, newest first. Each module can realize
them at its own addresses. Only the store before the named call (after
any retain) needs to be related. We do not execute the numeric prefix.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Replay just the heap changes of the source operands, oldest first. -/
def replayBoxes (start : RuntimeState) : List (Expr × Value) → RuntimeState
  | [] => start
  | (ty, arg) :: prior => (alloc (replayBoxes start prior) (.boxed ty arg)).1

/-- Storage-free constructors contribute no allocation. No assumption about
the concrete representation of arbitrary source values is needed here. -/
theorem OperandSteps.boxes {start ready : MachineState} {extra : LocalKinds}
    (steps : OperandSteps start ready extra) :
    ∃ xs, ready.runtime = replayBoxes start.runtime xs := by
  induction steps with
  | nil => exact ⟨[], rfl⟩
  | @step s _ _ _ _ rt v _ _ producer ok ih =>
    obtain ⟨xs, prev⟩ := ih
    change ∃ ys, rt = replayBoxes start.runtime ys
    rcases (producer.effect ok).2 with ⟨rfl,_⟩ | ⟨ty, arg, rfl,_⟩
    · exact ⟨xs, prev⟩
    · exact ⟨(ty, arg) :: xs, by rw [prev]; rfl⟩

/-- Physical execution of the scalar allocations. Each input must have
the indicated semantic type and value. No final refinement is assumed. -/
inductive PhysicalBoxes (first : ConcreteRuntimeState) :
    List (Expr × Value) → ConcreteRuntimeState → Prop where
  /-- No allocations. -/
  | nil : PhysicalBoxes first [] first
  /-- Run the actual heap operation on a non-tagging scalar. -/
  | push {prior : List (Expr × Value)} {c : ConcreteRuntimeState}
      {heap : MemoryState} {addr : Word32} (scalar : BoxedScalar)
      (prev : PhysicalBoxes first prior c)
      (kind : scalar.kind.allowsTaggedRepresentation = false)
      (boxed : boxScalar c.heap scalar = .ok (heap, addr)) :
      PhysicalBoxes first ((scalar.kind.semanticType, scalar.semanticValue) :: prior)
        { c with heap := heap }

/-- W6 extends the witness at each box, so an older closure remains at
its original address, with both module-specific tables preserved. -/
theorem PhysicalBoxes.refines {first last : ConcreteRuntimeState} {w : RefinementWitness}
    {start : RuntimeState} {xs : List (Expr × Value)}
    (run : PhysicalBoxes first xs last) (rel : ConcreteRuntimeRel first w start) :
    ∃ w', w.Extends w' ∧ ConcreteRuntimeRel last w' (replayBoxes start xs) := by
  induction run with
  | nil => exact ⟨w, .refl w, rel⟩
  | push scalar _ kind boxed ih =>
    obtain ⟨mid, ext, related⟩ := ih
    obtain ⟨rt, v, next, step, _, post, _, source⟩ :=
      FirTalos.Concrete.ConcreteRuntimeRel.boxScalar related boxed
    rw [semanticBox_heap_eq_of_tagged_disallowed _ scalar kind] at source
    cases Except.ok.inj source
    exact ⟨next, ext.trans step, post⟩

/-- The source type and value must agree on a physical non-tagging scalar.
The source interpreter alone permits more inputs to a box. -/
def RepresentableBoxes (xs : List (Expr × Value)) : Prop :=
  ∀ x ∈ xs, ∃ scalar : BoxedScalar, scalar.kind.allowsTaggedRepresentation = false ∧
    x = (scalar.kind.semanticType, scalar.semanticValue)

/-- Construct the concrete receiver allocations with a uniform reservation
per box. Earlier allocations supply the frontier for the next step. -/
theorem PhysicalBoxes.of_budget {first : ConcreteRuntimeState} {w : RefinementWitness}
    {rt : RuntimeState} {xs : List (Expr × Value)} (rel : ConcreteRuntimeRel first w rt)
    (valid : RepresentableBoxes xs) {reserve : Nat}
    (budget : first.heap.AddressSpaceBudget (reserve + xs.length * boxScalarAllocationBytes)) :
    ∃ last, PhysicalBoxes first xs last ∧ last.heap.AddressSpaceBudget reserve := by
  induction xs generalizing reserve with
  | nil => exact ⟨first, .nil, by simpa using budget⟩
  | cons x xs ih =>
    obtain ⟨scalar, kind, rfl⟩ := valid x (by simp)
    obtain ⟨mid, run, room⟩ := ih (reserve := reserve + boxScalarAllocationBytes)
      (fun y mem => valid y (List.mem_cons_of_mem _ mem)) (by
        simpa only [List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using budget)
    obtain ⟨_, _, related⟩ := run.refines rel
    obtain ⟨heap, addr, step, remaining⟩ :=
      related.heap.frontier.boxScalar_eq_ok_of_budget scalar room (by omega)
    exact ⟨_, .push scalar run kind step, by simpa using remaining⟩

/-- A store before the named call and the physical operations in its receiver.
The source log is common to both modules. The heaps are independent. -/
def ReceiverStores (start : RuntimeState) (xs : List (Expr × Value))
    (last : ConcreteRuntimeState) (w : RefinementWitness) : Prop :=
  ∃ first, ConcreteRuntimeRel first w start ∧ PhysicalBoxes first xs last

/-- Supply the post-store required by the numeric path, including the
closure pointer from the pre-store. The local read remains a premise. -/
theorem EntersDirectBody.after_boxes
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {site : SaturatedClosureCallSite ctx decl env} {filter : Option (Array Name)}
    {start rt : RuntimeState} {xs : List (Expr × Value)} {loc : Location}
    {d : LCNF.Decl .impure} {ks : Array AbiKind} {caps : Array Value}
    (path : EntersDirectBody site filter rt loc d ks caps)
    (effect : rt = replayBoxes start xs) :
    DispatchFrom site filter (ReceiverStores start xs) (replayBoxes start xs) loc d ks caps := by
  intro sm sf labels m hosts code st w locals addr ci ri lowered adapted resolved numeric
    stores dispatch descriptors installed layouts mapped closure result read clear
  obtain ⟨first, rel, run⟩ := stores
  obtain ⟨next, ext, post⟩ := run.refines rel
  rw [← effect] at post
  obtain ⟨header, mi, fi, args, after, n, live, name, arity, count, matcher, contract, callee,
      fields, paid, ⟨final, consumed, app, kinds, growth, take, saved, snapshot, runtime, clean⟩,
      reached⟩ := path lowered adapted resolved numeric post (ext.closureDispatch.trans dispatch)
    (ext.closureDescriptors.trans descriptors) installed layouts (ext.locations _ _ mapped)
    closure result read clear
  rw [effect] at take
  exact ⟨header, mi, fi, args, after, n, live, name, arity, count, matcher, contract, callee,
    fields, paid, ⟨final, consumed, app, kinds, ext.trans growth, take, saved, snapshot, runtime,
      clean⟩, reached⟩

private theorem internal_origin {p : ImpureProgram} {x y : MachineState} {n : Nat}
    (program : ProgramOrigin p (targets p))
    (steps : NamedEntry.CoreSteps n x y) (start : StateOrigin p (targets p) x) :
    StateOrigin p (targets p) y := by
  induction steps with
  | refl => exact start
  | step head _ ih =>
    have post := coreStep_origin program start
    rw [head] at post
    exact ih post

/-- The ordinary validator supplies the declaration checks. Any incoming
live closures must already have origin. No global closure flow test is needed. -/
theorem NamedHop.pending_origin {s ready pending : MachineState} {fn : Name}
    {d : LCNF.Decl .impure} {ks : Array AbiKind} {caps : Array Value}
    {a : Capture s fn d ks caps} (h : NamedHop a) {extra : LocalKinds}
    (steps : OperandSteps h.entry ready extra)
    (clear : findLocalKind? extra h.parameter = none)
    (push : coreStep ready = .next pending)
    (accepted : validateSupported a.start.program = .ok ())
    (heap : ClosureHeap (ClosureOrigin a.start.program (targets a.start.program))
      a.start.runtime.heap)
    (joins : a.start.joins = []) (frames : a.start.frames = []) :
    ClosureHeap (ClosureOrigin s.program (targets s.program)) pending.runtime.heap := by
  have orig := programOrigin_of_supportedDecls (validateSupported_facts accepted).1
    (papCoverage_targets a.start.program)
  have initial : StateOrigin a.start.program (targets a.start.program) a.start := by
    refine ⟨rfl, heap, ?_, ?_, ?_⟩
    · rw [a.entry.control]
      exact orig _ _ _ a.entry.found a.entry.internal
    · simp [JoinOrigins, joins]
    · simp [frames]
  obtain ⟨⟨_, path⟩, prog, _⟩ := h.transfer steps clear
  have before := internal_origin orig path initial
  have post := coreStep_origin orig before
  rw [push] at post
  have state : StateOrigin a.start.program (targets a.start.program) pending := post
  rw [← prog, before.program]
  exact state.heap

private theorem push_runtime {ready pending : MachineState}
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    (site : SaturatedClosureCallSite ctx decl ready.env)
    (control : ready.control = .code (.let decl k)) (push : coreStep ready = .next pending) :
    pending.runtime = ready.runtime := by
  have ne : site.semanticArgs.isEmpty = false := by
    simpa only [Array.isEmpty, evalArgs_size_of_ok site.argumentsEvaluated] using site.nonempty
  simp [coreStep, control, evalLetValue, site.valueEq, lookupValue, site.sourceLookup,
    site.argumentsEvaluated, ne, Bind.bind, Except.bind, Pure.pure, Except.pure] at push
  rw [← push]
  rfl

/-- One allocation log from the source suffices for both dispatch paths.
Start with the related concrete runtime at the named call, after any retain.
The numeric call prefix, successful physical allocations and the read of
the closure local are not established by this result. -/
theorem receiver_dispatch_both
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
        | .object (.heap x) => x == l | _ => false) < UInt32.size) :
    (∃ n, NamedEntry.CoreSteps n a.start t) ∧
    ∃ xs, pending.runtime = replayBoxes h.before.runtime xs ∧
      DispatchFrom site none (ReceiverStores h.before.runtime xs)
        (replayBoxes h.before.runtime xs) s.runtime.nextLocation d ks caps ∧
      DispatchFrom (selectSite (targets ctx.program) site) (some (targets ctx.program))
        (ReceiverStores h.before.runtime xs)
        (replayBoxes h.before.runtime xs) s.runtime.nextLocation d ks caps := by
  obtain ⟨path, _, _, _, full, filtered⟩ :=
    source_dispatch_both h site program steps clear control parameter classified fits
      push invoke entered same distinct ordinary unique caller output produces expects space
  obtain ⟨xs, boxes⟩ := steps.boxes
  have effect : pending.runtime = replayBoxes h.before.runtime xs :=
    (push_runtime site control push).trans boxes
  exact ⟨path, xs, effect, full.after_boxes effect, filtered.after_boxes effect⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

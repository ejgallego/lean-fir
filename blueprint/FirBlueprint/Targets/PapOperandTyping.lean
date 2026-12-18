import FirTalos.ConcreteFinalLcnfTyping

/-!
# Source operands for a higher-order call

The compiler can assign a coarse local kind to a value that it just
boxed. Recover the stronger kind from the source operation. The extra
bindings below start empty and are independent of the eventual callee.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Value-producing lets admitted between entry and the call. A non-tagging
box includes UInt64 regardless of its payload. A nullary constructor with
no storage includes the Unit argument. -/
inductive OperandProducer : LCNF.LetValue .impure → AbiKind → Prop where
  /-- The scalar type forces allocation independently of the payload. -/
  | heapBox {ty : Expr} {x : FVarId}
      (heap : ∀ n, boxUsesTaggedRepresentation ty n = false) :
      OperandProducer (.box ty x) .object
  /-- A storage-free constructor returns its tag directly. -/
  | immediate {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)}
      (empty : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0) :
      OperandProducer (.ctor info args) .tagged

/-- The very same evaluation that types the new binding either leaves
the runtime unchanged or allocates at its next location. -/
theorem OperandProducer.effect
    {s : MachineState} {d : LCNF.LetDecl .impure} {kind : AbiKind}
    {rt : RuntimeState} {v : Value}
    (producer : OperandProducer d.value kind)
    (ok : evalLetValue s d = .ok (rt, .value v)) :
    SemanticValueAtAbi kind v ∧
      (rt = s.runtime ∨ ∃ ty arg, rt = (alloc s.runtime (.boxed ty arg)).1) := by
  generalize hv : d.value = rhs at producer
  unfold evalLetValue at ok
  rw [hv] at ok
  cases producer with
  | @heapBox ty x heap =>
    cases read : lookupValue s.env x with
    | error => simp [read, Bind.bind, Except.bind] at ok
    | ok arg =>
      cases arg <;> simp [read, box, heap, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
      all_goals
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨.object, .inr ⟨ty, _, rfl⟩⟩
  | @immediate info args empty =>
    cases read : evalArgs s.env args with
    | error => simp [read, Bind.bind, Except.bind] at ok
    | ok fields =>
      by_cases n : fields.size = info.size
      · simp [read, allocCtor, n, empty.1, empty.2.1, empty.2.2, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨.tagged, .inl rfl⟩
      · simp [read, allocCtor, n, Bind.bind, Except.bind, throw, MonadExcept.throw,
          throwThe, MonadExceptOf.throw] at ok

/-- A straight-line source prefix. Each binder is computed by the
interpreter at the current control, including its actual input lookup. -/
inductive OperandSteps (start : MachineState) : MachineState → LocalKinds → Prop where
  /-- At entry no producer has executed. -/
  | nil : OperandSteps start start []
  /-- Run a producer let and record its result ahead of any older binding. -/
  | step {s : MachineState} {kinds : LocalKinds} {d : LCNF.LetDecl .impure}
      {k : LCNF.Code .impure} {kind : AbiKind} {rt : RuntimeState} {v : Value}
      (prior : OperandSteps start s kinds)
      (control : s.control = .code (.let d k))
      (producer : OperandProducer d.value kind)
      (ok : evalLetValue s d = .ok (rt, .value v)) :
      OperandSteps start (s.continueWith rt (bind s.env d.fvarId v) k)
        ((d.fvarId, kind) :: kinds)

variable {start s : MachineState} {extra : LocalKinds}

/-- The initial row is typed before the first producer runs. Newer
bindings appear first, just as in the interpreter's environment. -/
theorem OperandSteps.extend (steps : OperandSteps start s extra) {locals : LocalKinds}
    (caller : SemanticEnvAtLocalKinds locals start.env) :
    SemanticEnvAtLocalKinds (extra ++ locals) s.env := by
  induction steps with
  | nil => exact caller
  | @step s kinds d _ _ _ _ _ _ producer ok ih =>
    intro x k found v get
    apply ih.bind_insertLocal (fvarId := d.fvarId) (producer.effect ok).1 x k _ get
    simpa [Fir.Wasm.findLocalKind?_insertLocal, findLocalKind?] using found

/-- Prefer the established producer kind and otherwise use the ordinary
local row. In particular, successful evaluation is required even for a
binding whose semantic typing would be vacuous in the absence of a lookup. -/
theorem OperandSteps.values (steps : OperandSteps start s extra)
    {locals : LocalKinds} {args : Array (LCNF.Arg .impure)}
    {actual expected : Array AbiKind} {vs : Array Value}
    (caller : SemanticEnvAtLocalKinds locals start.env)
    (classified : args.mapM (supportedArgKind? (extra ++ locals)) = some actual)
    (fits : kindsRefine actual expected = true)
    (read : evalArgs s.env args = .ok vs) :
    SemanticValuesAtAbi expected.toList vs.toList := by
  exact (SemanticArgumentsAtAbi.ofKindsRefine (steps.extend caller) classified fits).of_evalArgs read

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

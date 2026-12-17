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
  | heapBox {ty : Expr} {x : FVarId}
      (heap : ∀ n, boxUsesTaggedRepresentation ty n = false) :
      OperandProducer (.box ty x) .object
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
      (rt = s.runtime ∨ ∃ obj, rt = (alloc s.runtime obj).1) := by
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
        exact ⟨.object, .inr ⟨.boxed ty _, rfl⟩⟩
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
  | nil : OperandSteps start start []
  | step {s : MachineState} {kinds : LocalKinds} {d : LCNF.LetDecl .impure}
      {k : LCNF.Code .impure} {kind : AbiKind} {rt : RuntimeState} {v : Value}
      (prior : OperandSteps start s kinds)
      (control : s.control = .code (.let d k))
      (producer : OperandProducer d.value kind)
      (ok : evalLetValue s d = .ok (rt, .value v)) :
      OperandSteps start (s.continueWith rt (bind s.env d.fvarId v) k)
        (insertLocal kinds d.fvarId kind)

variable {start s : MachineState} {extra : LocalKinds}

/-- No additional kind is an assumption on the caller or the callee. -/
theorem OperandSteps.typed (steps : OperandSteps start s extra) :
    SemanticEnvAtLocalKinds extra s.env := by
  induction steps with
  | nil => intro x k h; cases h
  | step _ _ producer ok ih => exact ih.bind_insertLocal (producer.effect ok).1

/-- Prefer the established producer kind and otherwise use the ordinary
local row. In particular, successful evaluation is required even for a
binding whose semantic typing would be vacuous in the absence of a lookup. -/
theorem OperandSteps.values (steps : OperandSteps start s extra)
    {locals : LocalKinds} {args : Array (LCNF.Arg .impure)}
    {actual expected : Array AbiKind} {vs : Array Value}
    (caller : SemanticEnvAtLocalKinds locals s.env)
    (classified : args.mapM (supportedArgKind? (extra ++ locals)) = some actual)
    (fits : kindsRefine actual expected = true)
    (read : evalArgs s.env args = .ok vs) :
    SemanticValuesAtAbi expected.toList vs.toList := by
  have typed : SemanticEnvAtLocalKinds (extra ++ locals) s.env := by
    intro x kind found v get
    have lookupAppend (row : LocalKinds) :
        findLocalKind? (row ++ locals) x =
          (findLocalKind? row x).orElse (fun _ => findLocalKind? locals x) := by
      induction row with
      | nil => rfl
      | cons h t ih =>
        simp only [List.cons_append, findLocalKind?]
        split <;> simp [ih]
    rw [lookupAppend] at found
    cases precise : findLocalKind? extra x with
    | none => exact caller x kind (by simpa [precise] using found) get
    | some value =>
      have eq : value = kind := by simpa [precise] using found
      exact steps.typed x kind (eq ▸ precise) get
  exact (SemanticArgumentsAtAbi.ofKindsRefine typed classified fits).of_evalArgs read

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

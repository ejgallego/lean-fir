import FirBlueprint.Targets.ExceptBind
import Fir.Wasm.Concrete.ConstructorHeapCorrectness
import FirTalos.ConcreteFinalLcnfTyping

/-!
# Source operands for a higher-order call

The compiler can assign a coarse local kind to a value that it just
boxed. Recover the stronger kind from the source operation. The extra
bindings below start empty and are independent of the eventual callee.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- What the physical proof needs to replay. A caller may construct data
before it makes a closure. A receiver that uses the scalar replay theorem
can only allocate boxes. Neither choice restricts immediate values. -/
inductive OperandHeap where
  /-- All fresh heap cells contain scalar boxes. -/
  | boxes
  /-- Also permit constructors with storage. -/
  | data

/-- Read the result kind of a box from the actual representation chosen by
the interpreter. The same source type can produce either representation. -/
inductive OperandProducer : LCNF.LetValue .impure → Value → AbiKind →
    (heap : OperandHeap := .boxes) → Prop where
  /-- An allocating box produces a fresh heap reference. -/
  | heapBox {ty : Expr} {x : FVarId} {l : Location} {heap} :
      OperandProducer (.box ty x) (.object (.heap l)) .object heap
  /-- A small payload can be returned inline. -/
  | taggedBox {ty : Expr} {x : FVarId} {n : UInt64} {heap} :
      OperandProducer (.box ty x) (.object (.tagged n)) .tagged heap
  /-- A storage-free constructor returns its tag directly. -/
  | immediate {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)} {v heap}
      (empty : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0) :
      OperandProducer (.ctor info args) v .tagged heap
  /-- Includes natural literals in Lean-generated closure applications. -/
  | smallNat {n : Nat} {v heap} (small : n ≤ maxTaggedPayload) :
      OperandProducer (.lit (.nat n)) v .tagged heap
  /-- Machine literals use the compiler's existing immediate classification. -/
  | scalar {lit : LCNF.LitValue} {kind : AbiKind} {v heap} (shape : ImmediateLiteralKind lit kind) :
      OperandProducer (.lit lit) v kind heap
  /-- A constructor with storage allocates fresh data before capture. -/
  | constructor {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)} {v}
      (storage : constructorKind info = .object) :
      OperandProducer (.ctor info args) v .object .data

/-- Invert one interpreter step, including the payload-dependent choice of
immediate or allocated storage. -/
private theorem boxStorage
    {s : MachineState} {d : LCNF.LetDecl .impure} {ty : Expr} {x : FVarId}
    {rt : RuntimeState} {v : Value} (shape : d.value = .box ty x)
    (ok : evalLetValue s d = .ok (rt, .value v)) :
    (rt = s.runtime ∧ ∃ n, v = .object (.tagged n)) ∨
    (∃ arg, rt = (alloc s.runtime (.boxed ty arg)).1 ∧ v = .object (.heap s.runtime.nextLocation)) := by
  unfold evalLetValue at ok
  rw [shape] at ok
  obtain ⟨arg, _, ok⟩ := exceptBindOk ok
  obtain ⟨⟨_, _⟩, allocated, ok⟩ := exceptBindOk ok
  cases Except.ok.inj ok
  refine Or.imp_right (fun h => ⟨arg, h⟩) ?_
  cases arg <;> simp [box, Bind.bind, Except.bind, Pure.pure, Except.pure] at allocated
  all_goals
    split at allocated <;> cases Except.ok.inj allocated
    · exact .inl ⟨rfl, _, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

/-- Recover the actual object fields and the storage arity checked by the
interpreter. This does not certify ownership of the field values. -/
theorem evaluatedConstructor {s : MachineState} {d : LCNF.LetDecl .impure}
    {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)} {rt : RuntimeState} {v : Value}
    (value : d.value = .ctor info args)
    (ok : evalLetValue s d = .ok (rt, .value v)) :
    ∃ fields, evalArgs s.env args = .ok fields ∧ fields.size = info.size ∧
      allocCtor s.runtime info fields = .ok (rt, v) := by
  unfold evalLetValue at ok
  rw [value] at ok
  obtain ⟨fields, read, ok⟩ := exceptBindOk ok
  obtain ⟨⟨rt', v'⟩, allocates, ok⟩ := exceptBindOk ok
  cases Except.ok.inj ok
  refine ⟨fields, read, ?_, allocates⟩
  by_cases eq : fields.size = info.size
  · exact eq
  change allocCtor s.runtime info fields = .ok (rt, v) at allocates
  rw [allocCtor, ite_eq_left (bne_iff_ne.mpr eq)] at allocates
  cases allocates

/-- Either a producer returns an immediate, or the same evaluation that
types its result allocates one fresh cell. Record what scalar replay
may use without imposing a box layout on a caller's constructor. -/
theorem OperandProducer.allocation
    {s : MachineState} {d : LCNF.LetDecl .impure} {kind : AbiKind} {heap : OperandHeap}
    {rt : RuntimeState} {v : Value}
    (producer : OperandProducer d.value v kind heap)
    (ok : evalLetValue s d = .ok (rt, .value v)) :
    SemanticValueAtAbi kind v ∧
      ((rt = s.runtime ∧ ∀ l, v ≠ .object (.heap l)) ∨
        ∃ obj, rt = (alloc s.runtime obj).1 ∧ v = .object (.heap s.runtime.nextLocation) ∧
          (heap = .boxes → ∃ ty arg, obj = .boxed ty arg)) := by
  generalize hv : d.value = rhs at producer
  cases producer with
  | heapBox =>
    obtain ⟨_, _, eq⟩ | ⟨arg, rfl, dest⟩ := boxStorage hv ok
    · cases eq
    exact ⟨.object, .inr ⟨_, rfl, dest, fun _ => ⟨_, _, rfl⟩⟩⟩
  | taggedBox =>
    obtain ⟨rfl, _⟩ | ⟨_, _, eq⟩ := boxStorage hv ok
    · exact ⟨.tagged, .inl ⟨rfl, by simp⟩⟩
    cases eq
  | scalar shape =>
    cases shape <;> simp [evalLetValue, hv, literal, Pure.pure, Except.pure] at ok
    all_goals
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨by constructor, .inl ⟨rfl, by simp⟩⟩
  | smallNat small =>
    simp [evalLetValue, hv, literal, small, Pure.pure, Except.pure] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨.tagged, .inl ⟨rfl, by simp⟩⟩
  | immediate empty =>
    obtain ⟨fields, _, arity, allocated⟩ := evaluatedConstructor hv ok
    rw [Concrete.allocCtor_empty_eq _ _ _ arity ⟨⟨empty.1, empty.2.1⟩, empty.2.2⟩] at allocated
    cases Except.ok.inj allocated
    exact ⟨.tagged, .inl ⟨rfl, by simp⟩⟩
  | constructor storage =>
    rename_i info args
    obtain ⟨fields, _, arity, allocated⟩ := evaluatedConstructor hv ok
    have nonempty : ¬ ((info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0) := by
      simpa [constructorKind] using storage
    rw [Concrete.allocCtor_nonempty_eq _ _ _ arity nonempty] at allocated
    cases Except.ok.inj allocated
    exact ⟨.object, .inr ⟨.ctor (Concrete.semanticConstructorObject info fields), rfl, rfl, by simp⟩⟩

/-- Specialize to the scalar trace used by the receiver-store proof. -/
theorem OperandProducer.effect
    {s : MachineState} {d : LCNF.LetDecl .impure} {kind : AbiKind}
    {rt : RuntimeState} {v : Value}
    (producer : OperandProducer d.value v kind)
    (ok : evalLetValue s d = .ok (rt, .value v)) :
    SemanticValueAtAbi kind v ∧
      ((rt = s.runtime ∧ ∀ l, v ≠ .object (.heap l)) ∨
        ∃ ty arg, rt = (alloc s.runtime (.boxed ty arg)).1 ∧
          v = .object (.heap s.runtime.nextLocation)) := by
  obtain ⟨typed, step⟩ := producer.allocation ok
  refine ⟨typed, step.imp_right ?_⟩
  rintro ⟨obj, allocates, ref, boxes⟩
  obtain ⟨ty, arg, rfl⟩ := boxes rfl
  exact ⟨ty, arg, allocates, ref⟩

/-- A straight-line source prefix. Each binder is computed by the
interpreter at the current control, including its actual input lookup. -/
inductive OperandSequence (heap : OperandHeap) (start : MachineState) : MachineState → LocalKinds → Prop where
  /-- At entry no producer has executed. -/
  | nil : OperandSequence heap start start []
  /-- Run a producer let and record its result ahead of any older binding. -/
  | step {s : MachineState} {kinds : LocalKinds} {d : LCNF.LetDecl .impure}
      {k : LCNF.Code .impure} {kind : AbiKind} {rt : RuntimeState} {v : Value}
      (prior : OperandSequence heap start s kinds)
      (control : s.control = .code (.let d k))
      (producer : OperandProducer d.value v kind heap)
      (ok : evalLetValue s d = .ok (rt, .value v)) :
      OperandSequence heap start (s.continueWith rt (bind s.env d.fvarId v) k)
        ((d.fvarId, kind) :: kinds)

/-- Operand steps default to scalar replay. The preparation before a PAP
can also allocate data, since its physical premise starts at the PAP. -/
abbrev OperandSteps (start finish : MachineState) (extra : LocalKinds)
    (heap : OperandHeap := .boxes) := OperandSequence heap start finish extra

variable {start s : MachineState} {extra : LocalKinds}

/-- Every scalar replay is a valid caller preparation. This keeps
existing box-only callers admissible without any extra hypotheses. -/
theorem OperandSteps.asPreparation (steps : OperandSteps start s extra) :
    OperandSteps start s extra .data := by
  induction steps with
  | nil => exact .nil
  | step _ control producer ok ih =>
    refine .step ih control ?_ ok
    have promote {v : LCNF.LetValue .impure} {value k} (p : OperandProducer v value k) :
        OperandProducer v value k .data := by
      cases p with
      | heapBox => exact .heapBox
      | taggedBox => exact .taggedBox
      | scalar p => exact .scalar p
      | immediate p => exact .immediate p
      | smallNat p => exact .smallNat p
    exact promote producer

variable {heap : OperandHeap}

/-- Every object introduced by the prefix lies in its allocation
interval. Look up the newest binding, even when a name was reused. -/
theorem OperandSteps.object_range (steps : OperandSteps start s extra heap) :
    start.runtime.nextLocation ≤ s.runtime.nextLocation ∧
    ∀ x, findLocalKind? extra x = some .object →
      ∃ l, start.runtime.nextLocation ≤ l ∧ l < s.runtime.nextLocation ∧
        lookup s.env x = some (.object (.heap l)) := by
  induction steps with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | @step prior kinds d _ kind rt v _ _ producer ok ih =>
    obtain ⟨typed, effect⟩ := producer.allocation ok
    have mono : prior.runtime.nextLocation ≤ rt.nextLocation := by
      rcases effect with ⟨rfl,_⟩ | ⟨_, rfl, _⟩
      · exact le_rfl
      · exact Nat.le_succ _
    refine ⟨ih.1.trans mono, ?_⟩
    intro x found
    simp only [findLocalKind?, beq_iff_eq] at found
    split at found
    · rename_i eq
      rcases effect with ⟨_,notRef⟩ | ⟨_, rfl, rfl, _⟩
      · cases Option.some.inj found
        cases typed
        exact False.elim (notRef _ rfl)
      · exact ⟨_, ih.1, Nat.lt_succ_self _, by
          simp [MachineState.continueWith, Fir.LeanIR.Impure.bind, lookup, eq]⟩
    · rename_i ne
      obtain ⟨l, lo, hi, hit⟩ := ih.2 x found
      exact ⟨l, lo, hi.trans_le mono, by
        simp [MachineState.continueWith, Fir.LeanIR.Impure.bind, lookup, ne, hit]⟩

/-- The initial row is typed before the first producer runs. Newer
bindings appear first, just as in the interpreter's environment. -/
theorem OperandSteps.extend (steps : OperandSteps start s extra heap) {locals : LocalKinds}
    (caller : SemanticEnvAtLocalKinds locals start.env) :
    SemanticEnvAtLocalKinds (extra ++ locals) s.env := by
  induction steps with
  | nil => exact caller
  | @step s kinds d _ _ _ _ _ _ producer ok ih =>
    intro x k found v get
    apply ih.bind_insertLocal (fvarId := d.fvarId) (producer.allocation ok).1 x k _ get
    simpa [Fir.Wasm.findLocalKind?_insertLocal, findLocalKind?] using found

/-- Prefer the established producer kind and otherwise use the ordinary
local row. In particular, successful evaluation is required even for a
binding whose semantic typing would be vacuous in the absence of a lookup. -/
theorem OperandSteps.values (steps : OperandSteps start s extra heap)
    {locals : LocalKinds} {args : Array (LCNF.Arg .impure)}
    {actual expected : Array AbiKind} {vs : Array Value}
    (caller : SemanticEnvAtLocalKinds locals start.env)
    (classified : args.mapM (supportedArgKind? (extra ++ locals)) = some actual)
    (fits : kindsRefine actual expected = true)
    (read : evalArgs s.env args = .ok vs) :
    SemanticValuesAtAbi expected.toList vs.toList := by
  exact (SemanticArgumentsAtAbi.ofKindsRefine (steps.extend caller) classified fits).of_evalArgs read

/-- Every newly allocated location holds a fresh, singly owned cell.
All other first-match lookups are unchanged, including above the frontier. -/
theorem OperandSteps.lookupCell
    (steps : OperandSteps start s extra heap) (l : Location) :
    if start.runtime.nextLocation ≤ l ∧ l < s.runtime.nextLocation then
      ∃ obj, findCell? s.runtime.heap l = some { object := obj, rc := 1 }
    else findCell? s.runtime.heap l = findCell? start.runtime.heap l := by
  induction steps with
  | nil => simp
  | @step mid _ _ _ _ rt _ prior _ producer ok ih =>
    rcases (producer.allocation ok).2 with ⟨rfl, _⟩ | ⟨obj, rfl, _⟩
    · exact ih
    · by_cases same : mid.runtime.nextLocation = l
      · subst l
        rw [ite_eq_left ⟨(OperandSteps.object_range prior).1, Nat.lt_succ_self _⟩]
        exact ⟨obj, by simp [MachineState.continueWith, alloc, findCell?]⟩
      · have before : l < mid.runtime.nextLocation + 1 ↔ l < mid.runtime.nextLocation := by
          rw [Nat.lt_succ_iff]
          exact ⟨fun le => Nat.lt_of_le_of_ne le (Ne.symm same), Nat.le_of_lt⟩
        simpa only [MachineState.continueWith, alloc, findCell?, beq_iff_eq, same,
          ↓reduceIte, before] using ih

/-- Producer lets preserve liveness even if an unrepresented heap had
a live cell at or above the entry frontier. -/
theorem OperandSteps.preserveLive
    {start ready : MachineState} {extra : LocalKinds} {l : Location}
    (steps : OperandSteps start ready extra heap)
    (alive : ∃ c, findCell? start.runtime.heap l = some c ∧ c.live = true) :
    ∃ c, findCell? ready.runtime.heap l = some c ∧ c.live = true := by
  have lookup := steps.lookupCell l
  split at lookup
  · obtain ⟨obj, hit⟩ := lookup
    exact ⟨_, hit, rfl⟩
  · rwa [lookup]

/-- A heap reference either names a fresh allocation or was read from
an unshadowed entry binder. No validity assumption on the initial heap. -/
theorem OperandSteps.referenceOrigin {start finish : MachineState} {locals : LocalKinds}
    {x : FVarId} {l : Location} (steps : OperandSteps start finish locals heap)
    (hit : lookup finish.env x = some (.object (.heap l))) :
    (findLocalKind? locals x = none ∧ lookup start.env x = some (.object (.heap l))) ∨
      start.runtime.nextLocation ≤ l ∧ l < finish.runtime.nextLocation := by
  induction steps with
  | nil => exact .inl ⟨rfl, hit⟩
  | @step mid kinds decl k kind rt v prior pc producer ok ih =>
    by_cases same : decl.fvarId.name = x.name
    · have eq : v = .object (.heap l) := by
        simpa [MachineState.continueWith, Fir.LeanIR.Impure.bind, lookup, same] using hit
      subst v
      rcases (producer.allocation ok).2 with ⟨_, notRef⟩ | ⟨_, rfl, dest, _⟩
      · exact False.elim (notRef _ rfl)
      · cases ObjectRef.heap.inj (Value.object.inj dest)
        exact .inr ⟨(OperandSteps.object_range prior).1, Nat.lt_succ_self _⟩
    · have old : lookup mid.env x = some (.object (.heap l)) := by
        simpa [MachineState.continueWith, Fir.LeanIR.Impure.bind, lookup,
          beq_eq_false_iff_ne.mpr same] using hit
      rcases ih old with ⟨clear, inherited⟩ | ⟨lo, hi⟩
      · exact .inl ⟨by simp [findLocalKind?, beq_eq_false_iff_ne.mpr same, clear], inherited⟩
      · exact .inr ⟨lo, hi.trans_le (OperandSteps.object_range (.step .nil pc producer ok)).1⟩

/-- A heap value produced during the prefix is live at its end.
Only a binding inherited from the entry needs evidence from the caller. -/
theorem OperandSteps.liveLookup {start finish : MachineState} {locals : LocalKinds}
    {x : FVarId} {l : Location} (steps : OperandSteps start finish locals heap)
    (hit : lookup finish.env x = some (.object (.heap l)))
    (input : findLocalKind? locals x = none → lookup start.env x = some (.object (.heap l)) →
      ∃ c, findCell? start.runtime.heap l = some c ∧ c.live = true) :
    ∃ c, findCell? finish.runtime.heap l = some c ∧ c.live = true := by
  rcases steps.referenceOrigin hit with ⟨clear, read⟩ | fresh
  · exact steps.preserveLive (input clear read)
  · have cells := steps.lookupCell l
    rw [ite_eq_left fresh] at cells
    obtain ⟨_, found⟩ := cells
    exact ⟨_, found, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

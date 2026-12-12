import FirBlueprint.Targets.BoxFrame

/-! Recover the charged execution of an arbitrary straight-line sequence of
supported boxes from the ordinary source return, with no supplied derivation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.AddressSpace

open UnifiedFragment.UnboxFrame.Entry (bytes)

def prices (env : Env) : Bound := fun id =>
  match lookup env id with
  | some (.scalar (.uint8 x)) => bytes (.uint8 x)
  | some (.scalar (.uint16 x)) => bytes (.uint16 x)
  | some (.scalar (.uint32 x)) => bytes (.uint32 x)
  | some (.scalar (.uint64 x)) => bytes (.uint64 x)
  | some (.usize x) => bytes (.usize x)
  | some (.scalar (.float32Bits x)) => bytes (.float32 x)
  | some (.scalar (.float64Bits x)) => bytes (.float x)
  | _ => 0

theorem prices_exact {env id} {x : BoxedScalar}
    (found : lookup env id = some x.semanticValue) :
    prices env id = bytes x := by
  rw [prices, found]
  cases x <;> rfl

theorem covered (env : Env) : Covers (prices env) env :=
  fun found => Nat.le_of_eq (prices_exact found).symm

def total (bound : Bound) : LCNF.Code .impure → Nat
  | .let decl tail => charge bound decl + total bound tail
  | _ => 0

inductive Boxes (ctx : Fir.Wasm.Context) : LCNF.Code .impure → Prop where
  | ret {id} : Boxes ctx (.return id)
  | cons {decl tail} : BoxSupported ctx decl → Boxes ctx tail → Boxes ctx (.let decl tail)

abbrev Spine (ctx : Fir.Wasm.Context) (impl : ExternalImpl) (bound : Bound) :=
  BudgetedSpineEvaluates ctx impl (BoxSupported ctx) (fun _ _ _ _ _ _ _ => False) (charge bound)

variable {ctx : Fir.Wasm.Context} {impl : ExternalImpl} {bound : Bound}
  {rt : RuntimeState} {locals : Env} {code : LCNF.Code .impure} {obs : Observation} {v : Value}

/-- Only boxing and return are allowed. The observation can come from
the interpreter with any amount of excess fuel. -/
theorem recover (shape : Boxes ctx code) (bound : Bound)
    (evaluation : ExecEvaluates impl (sourceCodeState ctx rt locals code) obs)
    (returned : obs.outcome = .returned v) :
    ∃ final, obs = ReturnedObservation final v ∧
      Spine ctx impl bound rt locals code final v (total bound code) := by
  induction shape generalizing rt locals with
  | @ret id =>
    obtain ⟨threshold, all⟩ := SourceFuel.evaluates_iff_eventually_done.mp evaluation
    have ran := all (threshold + 2) (by omega)
    cases found : lookup locals id with
    | none =>
      simp [run, executeStep, coreStep, lookupValue, sourceCodeState, found, fail] at ran
      subst obs
      contradiction
    | some value =>
      simp [run, executeStep, coreStep, lookupValue, sourceCodeState, found] at ran
      subst obs
      have eq : value = v := Outcome.returned.inj returned
      subst value
      exact ⟨rt, rfl, .ret found⟩
  | @cons decl tail boxSupported _ ih =>
    obtain ⟨threshold, all⟩ := SourceFuel.evaluates_iff_eventually_done.mp evaluation
    have ran := all (threshold + 1) (by omega)
    have copy := boxSupported
    obtain ⟨id, kind, _, source, _⟩ := copy
    cases found : lookupValue locals id with
    | error err =>
      simp [run, executeStep, coreStep, evalLetValue, sourceCodeState, source, found, fail,
        Bind.bind, Except.bind] at ran
      subst obs
      contradiction
    | ok operand =>
      cases boxed : box rt kind.semanticType operand with
      | error err =>
        simp [run, executeStep, coreStep, evalLetValue, sourceCodeState, source, found, boxed,
          fail, Bind.bind, Except.bind] at ran
        subst obs
        contradiction
      | ok pair =>
        obtain ⟨middle, value⟩ := pair
        have step : SourceLetResult ctx rt locals decl middle value := by
          simp [SourceLetResult, evalLetValue, source, found, boxed, Bind.bind, Except.bind,
            Pure.pure, Except.pure]
        have later : ExecEvaluates impl
            (sourceCodeState ctx middle (bind locals decl.fvarId value) tail) obs := by
          apply run_done_sound _ _ threshold
          simpa [run, executeStep, coreStep, evalLetValue, sourceCodeState, source, found, boxed,
            Bind.bind, Except.bind, Pure.pure, Except.pure] using ran
        obtain ⟨final, eq, spine⟩ := ih later
        rw [total]
        exact ⟨final, eq, .letValue boxSupported step spine⟩


/-- Track object-valued variables through the sequence. A name bound
by a box remains object-valued even when a later box reuses that name. -/
def returnsObject (known : FVarId → Prop) : LCNF.Code .impure → Prop
  | .return id => known id
  | .let decl tail => returnsObject (fun id => id = decl.fvarId ∨ known id) tail
  | _ => False

theorem objectOfBox {ty operand next}
    (made : box rt ty operand = .ok (next, v)) : SemanticValueAtAbi .tobject v := by
  cases operand <;> simp [box, Bind.bind, Except.bind, Pure.pure, Except.pure] at made
  all_goals
    split at made <;> simp at made <;> rw [← made.2] <;> exact .tobject _

theorem resultType {final cost} {known : FVarId → Prop}
    (run : Spine ctx impl bound rt locals code final v cost)
    (last : returnsObject known code)
    (typed : ∀ {id value}, known id → lookup locals id = some value →
      SemanticValueAtAbi .tobject value) : SemanticValueAtAbi .tobject v := by
  induction run generalizing known with
  | ret found => exact typed last found
  | externalLet impossible => contradiction
  | @letValue decl start env middle value tail final result cost support step rest ih =>
    obtain ⟨_, _, _, eq, _⟩ := support
    obtain ⟨_, _, made⟩ := sourceLetResult_box_eq eq step
    rw [returnsObject] at last
    apply ih last
    intro id actual mark found
    simp only [Fir.LeanIR.Impure.bind, lookup] at found
    split at found
    · cases found
      exact objectOfBox made
    · rename_i different
      rcases mark with rfl | marked
      · simp at different
      · exact typed marked found

end FirBlueprint.Targets.AddressSpace

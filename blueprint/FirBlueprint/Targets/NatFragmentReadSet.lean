import FirBlueprint.Targets.NatFragmentExact

/-! A borrowed parameter is constrained by a returning call precisely
when it is read. Current heap references below the cursor cannot start
denoting new allocations made while processing earlier instructions. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}

/-- All syntactic reads in a canonical body, including both operands of
an addition whose result is never used. -/
def reads : LCNF.Code .impure → List Name
  | .return id => [id.name]
  | .let decl tail =>
    match decl.value with
    | .fap _ args => match args.toList with
      | [.fvar x, .fvar y] => x.name :: y.name :: reads tail
      | _ => reads tail
    | _ => reads tail
  | _ => []

def Earlier (rt : RuntimeState) (v : Value) : Prop :=
  ∀ l, v = .object (.heap l) → l < rt.nextLocation

variable {u v : Value} {x y : FVarId} {n : Nat}

theorem earlier_of_related {w st lane}
    (heap : LiveHeapRel st w rt) (repr : ValueRel w .tobject lane v) : Earlier rt v := by
  rintro l rfl
  cases repr with
  | tobject obj =>
    cases obj with
    | heap mapped =>
      cases mapped with
      | mapped lookup =>
        obtain ⟨_, found, _⟩ := heap.concreteToSemantic _ _ lookup
        exact heap.locationsBeforeNext _ _ found

theorem Earlier.after (old : Earlier rt v) {next : RuntimeState}
    (cursor : next.nextLocation = (literal rt (.nat n)).1.nextLocation) : Earlier next v := by
  intro l eq
  have lt := old l eq
  rw [cursor, literal]
  split
  · exact lt
  · exact Nat.lt_succ_of_lt lt

theorem Earlier.pull (old : Earlier rt v) {next : RuntimeState} {k : Nat}
    (heap : next.heap = (literal rt (.nat n)).1.heap)
    (arg : NatArgument next v k) : NatArgument rt v k := by
  cases arg with
  | tagged => exact .tagged _
  | heap l cell k live natural =>
    apply NatArgument.heap l cell _ _ natural
    have ne := Nat.ne_of_gt (old l rfl)
    by_cases small : n ≤ maxTaggedPayload <;>
      simpa [getLiveCell, heap, literal, small, alloc, findCell?, ne] using live

theorem pair_lookup (args : evalArgs env #[.fvar x, .fvar y] = .ok #[u, v]) :
    lookup env x = some u ∧ lookup env y = some v := by
  cases l : lookup env x <;> cases r : lookup env y <;>
    simp [evalArgs, evalArg, l, r, Bind.bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map] at args
  simpa using args

private theorem requiredInput (p : EntryProfile program entryName)
    (valid : SourceCode borrowed produced code)
    (ok : Returns obs (bodyState program rt env code))
    (id : FVarId) (param : id.name ∈ borrowed) (absent : id.name ∉ produced)
    (used : id.name ∈ reads code) (found : lookup env id = some v)
    (old : Earlier rt v) :
    ∃ n, NatArgument rt v n := by
  induction valid generalizing env rt with
  | ret owned =>
    simp [reads] at used
    exact False.elim (absent (used.symm ▸ owned))
  | @literal produced decl tail n op fresh next ih =>
    have diff : decl.fvarId.name ≠ id.name :=
      fun h => fresh (List.mem_append_left _ (h.symm ▸ param))
    have step := literalBodyStep (program := program) (runtime := rt) (env := env) (tail := tail) op
    obtain ⟨k, arg⟩ := ih (ok.next step) (by simp [Ne.symm diff, absent])
      (by simpa [reads, op] using used) (by simp [Fir.LeanIR.Impure.bind, lookup, diff, found])
      (old.after (n := n) rfl)
    exact ⟨k, old.pull (n := n) rfl arg⟩
  | @add produced decl tail x y op _ _ fresh next ih =>
    have diff : decl.fvarId.name ≠ id.name :=
      fun h => fresh (List.mem_append_left _ (h.symm ▸ param))
    obtain ⟨l, r, a, b, _, _, args, left, right, stage, _, call, _, restore⟩ := p.replayAdd op ok
    simp [reads, op] at used
    rcases used with h | h | later
    · have eq : id = x := by cases id; cases x; cases h; rfl
      subst x
      cases Option.some.inj (found.symm.trans (pair_lookup args).1)
      exact ⟨a, left⟩
    · have eq : id = y := by cases id; cases y; cases h; rfl
      subst y
      cases Option.some.inj (found.symm.trans (pair_lookup args).2)
      exact ⟨b, right⟩
    · obtain ⟨k, arg⟩ := ih (((ok.next stage).next call).next restore)
        (by simp [Ne.symm diff, absent]) later (by simp [Fir.LeanIR.Impure.bind, lookup, diff, found])
        (old.after (n := a + b) rfl)
      exact ⟨k, old.pull (n := a + b) (next := additionRuntime rt l r (a + b)) rfl arg⟩


def EntryProfile.Accepts (p : EntryProfile program entryName)
    (rt : RuntimeState) (u v : Value) : Prop :=
  (p.left.fvarId.name ∈ reads p.code → ∃ n, NatArgument rt u n) ∧
  (p.right.fvarId.name ∈ reads p.code → ∃ n, NatArgument rt v n)

theorem EntryProfile.needs (p : EntryProfile program entryName)
    (ok : Returns obs (initialState program entryName #[u, v] rt))
    (l : p.left.fvarId.name ∈ reads p.code → Earlier rt u)
    (r : p.right.fvarId.name ∈ reads p.code → Earlier rt v) : p.Accepts rt u v := by
  have running := ok.next (enteredBody p rt u v)
  constructor
  · intro used
    exact requiredInput p p.sourceCode running p.left.fvarId (by simp) (by simp)
      used (by simp [Fir.LeanIR.Impure.bind, lookup, p.different]) (l used)
  · intro used
    exact requiredInput p p.sourceCode running p.right.fvarId (by simp) (by simp)
      used (by simp [Fir.LeanIR.Impure.bind, lookup]) (r used)

end FirBlueprint.Targets.NatFragment

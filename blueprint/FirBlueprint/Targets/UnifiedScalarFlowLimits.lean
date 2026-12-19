import FirBlueprint.Targets.UnifiedLiveCount
import FirBlueprint.Targets.UnifiedScalarFlowSource

/-! A tagged source value has no count to overflow. For an ordinary box,
each round starts at one, and its own increment total must fit. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

open private type_injective from FirBlueprint.Targets.UnifiedScalarFlow
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

open UnboxFrame.Entry (boxed prepare bytes)

def Tagged (x : BoxedScalar) : Prop :=
  x.kind.allowsTaggedRepresentation = true ∧ x.payload.toNat ≤ maxTaggedPayload

def Safe (x : BoxedScalar) (rounds : List (List Nat)) := Tagged x ∨ Fits rounds

variable {rt : RuntimeState} {x : BoxedScalar} {env : Env} {rounds : List (List Nat)}

private theorem charges (p : ImpureProgram) (id : FVarId) (ns : List Nat)
    (tail : LCNF.Code .impure) (prior : Nat) {final : RuntimeState} {cost : Nat}
    (arg : lookup env id = some (boxed rt x).2)
    (room : Tagged x ∨ 1 + prior + ns.sum < UInt32.size)
    (rest : UnifiedExecutionBudget p [] (held rt x (prior + ns.sum)) env tail final
      (.returned x.semanticValue) cost) :
    UnifiedExecutionBudget p [] (held rt x prior) env (increments id ns tail) final
      (.returned x.semanticValue) cost := by
  induction ns generalizing prior with
  | nil => exact rest
  | cons n ns ih =>
    rw [List.sum_cons, ← Nat.add_assoc] at rest
    rw [List.sum_cons] at room
    have later : Tagged x ∨ 1 + (prior + n) + ns.sum < UInt32.size :=
      room.imp_right (by omega)
    refine .inc arg (inc_held rt x prior n) ?_ (ih (prior + n) later rest)
    intro l cell eq read
    unfold boxed at eq
    split at eq
    · cases eq
    rename_i heap
    cases eq
    rw [held, ite_eq_right heap] at read
    simp [findCell?] at read
    subst cell
    change 1 + prior + n < UInt32.size
    have limit := room.resolve_left heap
    omega

theorem budget (p : ImpureProgram) (rt : RuntimeState)
    (input : lookup env (scalarId rounds.length) = some x.semanticValue)
    (safe : Safe x rounds) :
    UnifiedExecutionBudget p [] rt env (body x.kind rounds) (after x rt rounds)
      (.returned x.semanticValue) (rounds.length * bytes x) := by
  induction rounds generalizing rt env with
  | nil =>
    simp only [body, after, List.length_nil, Nat.zero_mul]
    exact .ret input
  | cons ns more ih =>
    obtain ⟨room, rest⟩ : (Tagged x ∨ 1 + ns.sum < UInt32.size) ∧ Safe x more := by
      rcases safe with h | h
      · exact ⟨.inl h, .inl h⟩
      · exact ⟨.inr (h ns (by simp)), .inr (fun q mem => h q (by simp [mem]))⟩
    let envB := bind env (boxId more.length) (boxed rt x).2
    let envU := bind envB (scalarId more.length) x.semanticValue
    have unboxed : UnifiedLetExecution p (held rt x ns.sum) envB (unpack x.kind more.length)
        (held rt x ns.sum) x.semanticValue 0 := by
      refine .unbox (id := boxId more.length) rfl (lookup_bind_self ..)
        (unbox_held rt x ns.sum) ?_
      intro k type
      have eq : x.kind = k := type_injective type
      subst k
      exact (unboxCompatible_iff (unbox_held rt x ns.sum)).mpr ⟨x, rfl, rfl⟩
    have moreSteps := ih (held rt x ns.sum) (env := envU) (lookup_bind_self ..) rest
    have inc := charges (env := envB) (rt := rt) (x := x) p (boxId more.length) ns
      (.let (unpack x.kind more.length) (body x.kind more)) 0
      (lookup_bind_self ..) room (by rw [Nat.zero_add]; exact .letBind unboxed moreSteps :
        UnifiedExecutionBudget p [] _ _ _ (after x (held rt x ns.sum) more) _
          (0 + more.length * bytes x))
    rw [fresh_held, Nat.zero_add] at inc
    have packed : UnifiedLetExecution p rt env (pack x.kind more.length)
        (boxed rt x).1 (boxed rt x).2 (bytes x) := by
      rw [← (Payload.fresh rt x).2]
      exact .box (id := scalarId (more.length + 1)) (type := x.kind.semanticType) rfl
        input (prepare rt x).1
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact .letBind packed inc

private theorem unchanged (x : BoxedScalar) (rounds : List (List Nat)) {l : Nat}
    (lt : l < rt.nextLocation) :
    findCell? (after x rt rounds).heap l = findCell? rt.heap l := by
  induction rounds generalizing rt with
  | nil => rfl
  | cons ns more ih =>
    rw [after]
    have before : l < (held rt x ns.sum).nextLocation := by
      unfold held
      split
      · exact lt
      · exact Nat.lt_succ_of_lt lt
    rw [ih before]
    unfold held
    split
    · rfl
    · simp [findCell?, (Nat.ne_of_lt lt).symm]

theorem safe_of_related {heap w} (rel : LiveHeapRel heap w (after x rt rounds)) : Safe x rounds := by
  by_cases tagged : Tagged x
  · exact .inl tagged
  unfold Tagged at tagged
  right
  induction rounds generalizing rt with
  | nil => simp [Fits]
  | cons ns more ih =>
    rw [after] at rel
    have present : findCell? (after x (held rt x ns.sum) more).heap rt.nextLocation =
        some {semanticBoxCell x with rc := 1 + ns.sum} := by
      have prior : rt.nextLocation < (held rt x ns.sum).nextLocation := by
        rw [held, ite_eq_right tagged]
        exact Nat.lt_succ_self _
      rw [unchanged x more prior, held, ite_eq_right tagged]
      simp [findCell?]
    have count := liveCount_fits rel present rfl
    intro q mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact count
    · exact ih rel q old

theorem safe_iff (allowed : Allowed x.kind) :
    Safe x rounds ↔ x.kind ≠ .uint64 ∨ Fits rounds := by
  have tagged : Tagged x ↔ x.kind ≠ .uint64 := by
    cases x <;> simp [Allowed, Tagged, BoxedScalar.kind, BoxedScalar.payload,
      BoxedScalarKind.allowsTaggedRepresentation, maxTaggedPayload] at allowed ⊢
    case uint8 v => have b : v.toNat < 256 := v.toBitVec.isLt; omega
    case uint32 v => have b : v.toNat < 4294967296 := v.toBitVec.isLt; omega
  exact or_congr tagged Iff.rfl

theorem compiled_iff {k : BoxedScalarKind} (allowed : Allowed k) (rounds : List (List Nat)) :
    ∃ c, checkUnifiedCompilation (program k rounds) = .ok c ∧
      validateModule c.symbolic = .ok () ∧
      ∀ x : BoxedScalar, x.kind = k → heapBase + rounds.length * bytes x ≤ wordModulus →
        ((∃ idx, c.target.wasmModule.findExport entry.toString = some idx ∧
          ∃ limit, ∀ gas ≥ limit, ∃ last w,
            Wasm.run gas c.target.wasmModule idx
              (initialStore c.symbolic c.target.wasmModule unifiedProvider)
              [physicalOfLane x.lane] c.hosts.env = .Success [physicalOfLane x.lane] last ∧
            last.host.failure? = none ∧ ConcreteRuntimeRel last.host.runtime w (after x {} rounds)) ↔
          k ≠ .uint64 ∨ Fits rounds) := by
  obtain ⟨input, output, _⟩ := signature allowed rounds
  obtain ⟨sym, target, hosts, lowered, valid, adapted, resolved, executions⟩ :=
    unifiedNamedExecution (decl := declaration k rounds) (body := body k rounds)
      (admitted allowed rounds) rfl rfl (by simp [declaration]) input output
  have checked : checkUnifiedCompilation (program k rounds) = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
    rfl
  refine ⟨_, checked, valid, ?_⟩
  rintro x rfl room
  rw [← safe_iff allowed]
  constructor
  · rintro ⟨idx, _, limit, runs⟩
    obtain ⟨_, _, _, _, rel⟩ := runs limit (Nat.le_refl _)
    exact safe_of_related rel.heap
  · intro safe
    let env := bind [] (scalarId rounds.length) x.semanticValue
    have bound : bindParams (declaration x.kind rounds).params #[x.semanticValue] = .ok env := rfl
    have args (w) : ConstructorArgumentsRelated w #[x.kind.abiKind].toList
        [physicalOfLane x.lane].reverse #[x.semanticValue].toList :=
      .cons (physicalOfLane_related (x.valueRel _)) .nil
    obtain ⟨_, idx, exported, needed, invoke⟩ :=
      executions (physical := [physicalOfLane x.lane]) (fresh sym target.wasmModule room)
        bound (args _) (budget _ _ (lookup_bind_self ..) safe)
    refine ⟨idx, exported, needed, ?_⟩
    intro gas enough
    obtain ⟨values, last, ran, w, word, related, clean, repr, rfl⟩ := invoke gas enough
    rw [(UnboxFrame.Entry.precise repr).2] at ran
    exact ⟨last, w, ran, clean, related⟩

private theorem meter {fuel : Nat} (allowed : Allowed x.kind)
    (safe : Safe x rounds) (enough : steps rounds + 3 ≤ fuel) (rt : RuntimeState) :
    measuredProgram fuel (program x.kind rounds) entry #[x.semanticValue] rt =
      some (.done (ReturnedObservation (after x rt rounds) x.semanticValue),
        rounds.length * bytes x) := by
  let env := bind [] (scalarId rounds.length) x.semanticValue
  have bound : bindParams (declaration x.kind rounds).params #[x.semanticValue] = .ok env := rfl
  apply (unifiedMeasured_atFuel_iff (decl := declaration x.kind rounds)
    (body := body x.kind rounds) (value := x.semanticValue)
    (admitted allowed rounds) rfl rfl (by simp [declaration]) bound rfl).mpr
  exact ⟨(source_iff ..).mpr ⟨enough, rfl⟩, _, budget _ _ (lookup_bind_self ..) safe, rfl⟩

theorem guard_iff (allowed : Allowed x.kind) (rounds : List (List Nat)) (rt : RuntimeState) :
    GuardsHold (initialState (program x.kind rounds) entry #[x.semanticValue] rt) ↔
      x.kind ≠ .uint64 ∨ Fits rounds := by
  constructor
  · intro ok
    by_cases large : x.kind = .uint64
    · right
      cases x <;> try contradiction
      exact fits_of_guard _ _ _ ok
    · exact .inl large
  · intro safe
    exact GuardsHold.of_measured (meter allowed ((safe_iff allowed).mpr safe)
      (Nat.le_refl _) rt) (value := x.semanticValue) rfl

theorem meter_iff (allowed : Allowed x.kind) (rounds : List (List Nat))
    (rt : RuntimeState) (fuel cost : Nat) (obs : Observation) :
    measuredProgram fuel (program x.kind rounds) entry #[x.semanticValue] rt =
      some (.done obs, cost) ↔
      steps rounds + 3 ≤ fuel ∧ (x.kind ≠ .uint64 ∨ Fits rounds) ∧
        cost = rounds.length * bytes x ∧
        obs = ReturnedObservation (after x rt rounds) x.semanticValue := by
  constructor
  · intro ran
    have raw := (measuredProgram_iff.mp ⟨cost, Nat.le_refl _, ran⟩).1
    obtain ⟨enough, rfl⟩ := (source_iff ..).mp raw
    have ok := (guard_iff allowed rounds rt).mp (GuardsHold.of_measured ran
      (value := x.semanticValue) rfl)
    rw [meter allowed ((safe_iff allowed).mpr ok) enough] at ran
    cases ran
    exact ⟨enough, ok, rfl, rfl⟩
  · rintro ⟨enough, safe, rfl, rfl⟩
    exact meter allowed ((safe_iff allowed).mpr safe) enough rt


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

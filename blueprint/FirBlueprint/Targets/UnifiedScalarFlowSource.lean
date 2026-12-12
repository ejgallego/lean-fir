import FirBlueprint.Targets.UnifiedScalarFlowAdmission

/-! Unbounded source execution for every list of increments. A tagged
payload does not acquire a source heap entry, even if its physical
representation will need promotion. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

open UnboxFrame.Entry (boxed prepare)

def held (rt : RuntimeState) (x : BoxedScalar) (n : Nat) : RuntimeState :=
  if x.kind.allowsTaggedRepresentation = true ∧ x.payload.toNat ≤ maxTaggedPayload then rt
  else {rt with
    heap := (rt.nextLocation, {semanticBoxCell x with rc := 1 + n}) :: rt.heap
    nextLocation := rt.nextLocation + 1}

def after (x : BoxedScalar) (rt : RuntimeState) : List (List Nat) → RuntimeState
  | [] => rt
  | ns :: more => after x (held rt x ns.sum) more

def steps (rounds : List (List Nat)) := 2 * rounds.length + (rounds.map List.length).sum

theorem fresh_held (rt : RuntimeState) (x : BoxedScalar) : held rt x 0 = (boxed rt x).1 := by
  unfold held boxed
  split <;> rfl

theorem inc_held (rt : RuntimeState) (x : BoxedScalar) (n amount : Nat) :
    incValue (held rt x n) (boxed rt x).2 amount true = .ok (held rt x (n + amount)) := by
  unfold held boxed
  split
  · rfl
  · simp [incValue, incLocation, getLiveCell, findCell?, setCell, replaceCell,
      semanticBoxCell, Bind.bind, Except.bind, Nat.add_assoc]

theorem unbox_held (rt : RuntimeState) (x : BoxedScalar) (n : Nat) :
    unbox (held rt x n) x.kind.semanticType (boxed rt x).2 = .ok x.semanticValue := by
  have ok := (prepare rt x).2
  unfold held boxed
  unfold boxed at ok
  split
  · simpa only [*, and_self, ite_true] using ok
  · simp [unbox, getLiveCell, findCell?, semanticBoxCell, Bind.bind, Except.bind, pure, Except.pure]

private def atCode (p : ImpureProgram) (rt : RuntimeState) (env : Env)
    (code : LCNF.Code .impure) : MachineState :=
  {program := p, runtime := rt, env, control := .code code}

variable {impl : ExternalImpl} {p : ImpureProgram} {rt : RuntimeState} {x : BoxedScalar}
  {env : Env} {id : FVarId} {last : MachineState} {count : Nat}

private theorem retain_steps (ns : List Nat) (prior : Nat)
    (tail : LCNF.Code .impure) (arg : lookup env id = some (boxed rt x).2)
    (rest : ExecSteps impl count (atCode p (held rt x (prior + ns.sum)) env tail) last) :
    ExecSteps impl (ns.length + count)
      (atCode p (held rt x prior) env (increments id ns tail)) last := by
  induction ns generalizing prior with
  | nil => simpa [increments] using rest
  | cons n ns ih =>
    rw [List.sum_cons, ← Nat.add_assoc] at rest
    rw [List.length_cons, Nat.succ_add]
    refine .step ?_ (ih (prior + n) rest)
    simp [executeStep, atCode, increments, coreStep, lookupValue, arg, inc_held]

private theorem pack_step (impl : ExternalImpl) (p : ImpureProgram) (rt : RuntimeState)
    (x : BoxedScalar) (n : Nat) (tail : LCNF.Code .impure)
    (input : lookup env (scalarId (n+1)) = some x.semanticValue) :
    executeStep impl (atCode p rt env (.let (pack x.kind n) tail)) =
      .next (atCode p (held rt x 0) (bind env (boxId n) (boxed rt x).2) tail) := by
  simp [executeStep, coreStep, atCode, pack, Rebox.pack, evalLetValue, lookupValue,
    scalarId, Bind.bind, Except.bind, pure, Except.pure, fresh_held] at input ⊢
  rw [input]
  simp [(prepare rt x).1]

private theorem unpack_step (impl : ExternalImpl) (p : ImpureProgram) (rt : RuntimeState)
    (x : BoxedScalar) (n amount : Nat) (tail : LCNF.Code .impure)
    (stored : lookup env (boxId n) = some (boxed rt x).2) :
    executeStep impl (atCode p (held rt x amount) env (.let (unpack x.kind n) tail)) =
      .next (atCode p (held rt x amount) (bind env (scalarId n) x.semanticValue) tail) := by
  simp [executeStep, coreStep, atCode, unpack, Rebox.unpack, evalLetValue, lookupValue,
    boxId, Bind.bind, Except.bind, pure, Except.pure] at stored ⊢
  rw [stored]
  simp [unbox_held]

private theorem body_steps (p : ImpureProgram) (impl : ExternalImpl) (rt : RuntimeState)
    (x : BoxedScalar) (rounds : List (List Nat))
    (input : lookup env (scalarId rounds.length) = some x.semanticValue) :
    ∃ last, ExecSteps impl (steps rounds + 1) (atCode p rt env (body x.kind rounds)) last ∧
      executeStep impl last = .done (ReturnedObservation (after x rt rounds) x.semanticValue) := by
  induction rounds generalizing rt env with
  | nil =>
    let out : MachineState := {program := p, env, runtime := rt, control := .yielded x.semanticValue}
    refine ⟨out, .step ?_ (.refl _), rfl⟩
    simp [executeStep, atCode, body, coreStep, lookupValue, List.length_nil] at input ⊢
    rw [input]
  | cons ns more ih =>
    let b := boxId more.length
    let u := scalarId more.length
    let envB := bind env b (boxed rt x).2
    let envU := bind envB u x.semanticValue
    let tail := LCNF.Code.let (unpack x.kind more.length) (body x.kind more)
    obtain ⟨last, taken, done⟩ := ih (held rt x ns.sum) (env := envU) (lookup_bind_self ..)
    have read : executeStep impl (atCode p (held rt x ns.sum) envB tail) =
        .next (atCode p (held rt x ns.sum) envU (body x.kind more)) := by
      exact unpack_step impl p rt x _ _ _ (lookup_bind_self ..)
    have retain := retain_steps (impl := impl) (p := p) (rt := rt) (x := x)
      (env := envB) (id := b) ns 0 tail (lookup_bind_self ..)
      (by rw [Nat.zero_add]; exact ExecSteps.step read taken :
        ExecSteps impl (steps more + 1 + 1) _ last)
    have total : steps (ns :: more) + 1 = ns.length + (steps more + 1 + 1) + 1 := by
      simp only [steps, List.length_cons, List.map_cons, List.sum_cons]
      omega
    rw [total]
    refine ⟨last, .step ?_ retain, done⟩
    exact pack_step impl p rt x more.length _ input

theorem source_iff (impl : ExternalImpl) (rt : RuntimeState) (x : BoxedScalar)
    (rounds : List (List Nat)) (fuel : Nat) (obs : Observation) :
    runProgram fuel impl (program x.kind rounds) entry #[x.semanticValue] rt = .done obs ↔
      steps rounds + 3 ≤ fuel ∧
        obs = ReturnedObservation (after x rt rounds) x.semanticValue := by
  let prog := program x.kind rounds
  let initial := initialState prog entry #[x.semanticValue] rt
  let env := bind [] (scalarId rounds.length) x.semanticValue
  have invoke : executeStep impl initial = .next (atCode prog rt env (body x.kind rounds)) := rfl
  obtain ⟨_, run, terminal⟩ := body_steps prog impl rt x rounds (env := env) (lookup_bind_self ..)
  exact SourceFuel.result_iff (.step invoke run) terminal

private theorem advance_guard {s t : MachineState} (ok : GuardsHold s)
    (step : executeStep validationExternals s = .next t) : GuardsHold t :=
  fun {_ _ _} steps next => ok (.step step steps) next

private theorem inc_guard (p : ImpureProgram) (a : UInt64) (rt : RuntimeState)
    (ns : List Nat) (prior : Nat) (tail : LCNF.Code .impure)
    (arg : lookup env id = some (boxed rt (.uint64 a)).2)
    (ok : GuardsHold (atCode p (held rt (.uint64 a) prior) env (increments id ns tail)))
    (initial : 1 + prior < UInt32.size) :
    1 + prior + ns.sum < UInt32.size ∧
      GuardsHold (atCode p (held rt (.uint64 a) (prior + ns.sum)) env tail) := by
  induction ns generalizing prior with
  | nil => exact ⟨initial, ok⟩
  | cons n ns ih =>
    have step : executeStep validationExternals
        (atCode p (held rt (.uint64 a) prior) env (increments id (n :: ns) tail)) =
        .next (atCode p (held rt (.uint64 a) (prior + n)) env (increments id ns tail)) := by
      simp [executeStep, atCode, increments, coreStep, lookupValue, arg, inc_held]
    have room := ok (.refl _) step
    change ∀ l c, lookup env id = some (.object (.heap l)) →
      findCell? (held rt (.uint64 a) prior).heap l = some c → c.rc + n < UInt32.size at room
    have next : 1 + prior + n < UInt32.size := by
      apply room rt.nextLocation {semanticBoxCell (.uint64 a) with rc := 1 + prior} arg
      simp [held, BoxedScalar.kind, BoxedScalarKind.allowsTaggedRepresentation, findCell?]
    simpa only [List.sum_cons, Nat.add_assoc] using ih (prior + n) (advance_guard ok step)
      (by omega)

private theorem body_guard (p : ImpureProgram) (a : UInt64) (rt : RuntimeState)
    (rounds : List (List Nat)) (input : lookup env (scalarId rounds.length) =
      some (BoxedScalar.uint64 a).semanticValue)
    (ok : GuardsHold (atCode p rt env (body .uint64 rounds))) : Fits rounds := by
  induction rounds generalizing rt env with
  | nil => simp [Fits]
  | cons ns more ih =>
    let x := BoxedScalar.uint64 a
    let envB := bind env (boxId more.length) (boxed rt x).2
    have arg : lookup envB (boxId more.length) = some (boxed rt x).2 := lookup_bind_self ..
    rw [body] at ok
    have first : GuardsHold _ := advance_guard ok (pack_step _ _ _ x more.length _ input)
    obtain ⟨small, later⟩ := inc_guard p a rt ns 0 _ arg first (by decide)
    have tail : GuardsHold _ := advance_guard later (unpack_step _ _ _ x _ _ _ arg)
    have safe := ih _ (lookup_bind_self ..) tail
    intro q mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact small
    · exact safe q old

theorem fits_of_guard (a : UInt64) (rt : RuntimeState) (rounds : List (List Nat))
    (ok : GuardsHold (initialState (program .uint64 rounds) entry #[.scalar (.uint64 a)] rt)) :
    Fits rounds := by
  let env := bind [] (scalarId rounds.length) (.scalar (.uint64 a))
  exact body_guard (program .uint64 rounds) a rt rounds (env := env) (lookup_bind_self ..) (advance_guard ok rfl)


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

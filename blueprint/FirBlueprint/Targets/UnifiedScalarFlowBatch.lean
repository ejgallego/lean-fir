import FirBlueprint.Targets.UnifiedScalarFlowPredict

/-! Invoke the same compiled declaration repeatedly without resetting
the heap between calls. Inputs may change the physical allocation price. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

open UnboxFrame.Entry (bytes)

variable {x : BoxedScalar} {rounds : List (List Nat)} {c : UnifiedCompilation}
    {st : Wasm.Store Host} {rt : RuntimeState} {w : RefinementWitness}

private theorem reserve (state : ExecutionState unifiedProvider rt st w 0)
    {cost : Nat} (fits : st.host.runtime.heap.heapCursor + cost ≤ wordModulus) :
    ExecutionState unifiedProvider rt st w cost :=
  { state with budget := ⟨state.budget.1, fits⟩ }

private theorem excludes {post}
    (trapped : ConcreteExportTrapsWith c.hosts.env c.target.wasmModule entry.toString st
      [physicalOfLane x.lane] post) {vs last}
    (ran : call? c st x = some (.Success vs last)) : False := by
  obtain ⟨idx, exported, trap⟩ := trapped
  simp only [call?, exported, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at ran
  exact excludes_success (c := c) ⟨idx, exported, trap⟩ exported ran

theorem call_requires (allowed : Allowed x.kind)
    (checked : checkUnifiedCompilation (program x.kind rounds) = .ok c)
    (state : ExecutionState unifiedProvider rt st w 0) {vs last}
    (ran : call? c st x = some (.Success vs last)) :
    st.host.runtime.heap.heapCursor + rounds.length * bytes x ≤ wordModulus ∧
      (x.kind ≠ .uint64 ∨ Fits rounds) := by
  have src := admitted allowed rounds
  obtain ⟨_, _, _, _, sym, target, hosts, lowered, _, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly src
  have eq : checkUnifiedCompilation (program x.kind rounds) = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
    rfl
  cases Except.ok.inj (checked.symm.trans eq)
  have limit : st.host.runtime.heap.heapCursor ≤ wordModulus := state.budget.2
  have spec := forecastFrom_spec limit x rounds
  generalize forecastFrom _ _ _ _ = guess at spec
  cases spec with
  | returned room safe => exact ⟨room, safe⟩
  | @space leading ns later _ safe large room short =>
    let rs := leading ++ ns :: later
    let env := bind [] (scalarId rs.length) x.semanticValue
    have bound : bindParams (declaration x.kind rs).params #[x.semanticValue] = .ok env := rfl
    have args : ConstructorArgumentsRelated w #[x.kind.abiKind].toList
        [physicalOfLane x.lane] #[x.semanticValue].toList :=
      .cons (physicalOfLane_related (x.valueRel _)) .nil
    have path := round_path (rt := rt) (env := env) (program x.kind rs) allowed leading (ns :: later)
      (lookup_bind_self ..) ((safe_iff allowed).mpr safe) (fun _ => large)
    rw [large] at path
    have fault := RoundPath.traps (decl := declaration x.kind rs) (body := body x.kind rs)
      src lowered adapted resolved rfl rfl (signature allowed rs).1 bound args
      (reserve state room) rfl short path
    exact (excludes fault ran).elim
  | @overflow leading n rest later a paid done room bad space =>
    let rs := leading ++ (paid ++ n :: rest) :: later
    have fault := Overflow.compiled (decl := declaration .uint64 rs) (body := body .uint64 rs)
      (env := bind [] (scalarId rs.length) (.scalar (.uint64 a)))
      (inputs := #[.scalar (.uint64 a)]) (physical := [.i64 a])
      src lowered adapted resolved rfl rfl (signature allowed rs).1 rfl
      (.cons (.word64 .uint64) .nil) (reserve state space)
      (first_overflow a leading paid n rest later (lookup_bind_self ..) done room bad)
    exact (excludes fault ran).elim

def batch? (c : UnifiedCompilation) (st : Wasm.Store Host) :
    List BoxedScalar → Option (List (List Wasm.Value) × Wasm.Store Host)
  | [] => some ([], st)
  | v :: vs => do
    let .Success words next ← call? c st v | none
    let (outputs, last) ← batch? c next vs
    return (words :: outputs, last)

def cost (rounds : List (List Nat)) : List BoxedScalar → Nat
  | [] => 0
  | v :: vs => rounds.length * bytes v + cost rounds vs

def batchAfter (rounds : List (List Nat)) (rt : RuntimeState) : List BoxedScalar → RuntimeState
  | [] => rt
  | v :: vs => batchAfter rounds (after v rt rounds) vs

def CanRun (k : BoxedScalarKind) (rounds : List (List Nat))
    (base : Nat) (xs : List BoxedScalar) : Prop :=
  base + cost rounds xs ≤ wordModulus ∧ (xs = [] ∨ k ≠ .uint64 ∨ Fits rounds)

variable {k : BoxedScalarKind}

theorem batch_paid (allowed : Allowed k)
    (checked : checkUnifiedCompilation (program k rounds) = .ok c)
    (state : ExecutionState unifiedProvider rt st w 0) (xs : List BoxedScalar)
    (typed : ∀ x ∈ xs, x.kind = k)
    (ok : CanRun k rounds st.host.runtime.heap.heapCursor xs) :
    ∃ last w', batch? c st xs = some (xs.map (fun x => [physicalOfLane x.lane]), last) ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + cost rounds xs ∧
      ExecutionState unifiedProvider (batchAfter rounds rt xs) last w' 0 := by
  induction xs generalizing rt st w with
  | nil => exact ⟨_, _, rfl, rfl, state⟩
  | cons x xs ih =>
    obtain rfl := typed x (by simp)
    obtain ⟨space, good⟩ := ok
    rw [cost] at space
    have safe := good.resolve_left (by simp)
    obtain ⟨next, w', ran, moved, post⟩ := paid_call allowed checked
      (reserve state (by omega)) safe
    obtain ⟨last, w'', allRuns, endAt, final⟩ :=
      ih post (fun v mem => typed v (List.mem_cons_of_mem _ mem))
        ⟨by rw [moved]; omega, .inr safe⟩
    refine ⟨last, w'', ?_, ?_, final⟩
    · simp [batch?, ran, allRuns]
    · rw [cost, endAt, moved, Nat.add_assoc]

theorem batch_iff (allowed : Allowed k)
    (checked : checkUnifiedCompilation (program k rounds) = .ok c)
    (state : ExecutionState unifiedProvider rt st w 0) (xs : List BoxedScalar)
    (typed : ∀ x ∈ xs, x.kind = k) :
    (∃ result, batch? c st xs = some result) ↔
      CanRun k rounds st.host.runtime.heap.heapCursor xs := by
  constructor
  · intro done
    induction xs generalizing rt st w with
    | nil => exact ⟨state.budget.2, .inl rfl⟩
    | cons x xs ih =>
      obtain rfl := typed x (by simp)
      obtain ⟨result, succeeded⟩ := done
      rw [batch?] at succeeded
      cases eq : call? c st x with
      | none => simp [eq] at succeeded
      | some r =>
        cases r <;> try (simp [eq] at succeeded; done)
        rename_i vs next
        obtain ⟨room, safe⟩ := call_requires allowed checked state eq
        obtain ⟨_, _, ran, moved, post⟩ := paid_call allowed checked (reserve state room) safe
        rw [eq] at ran
        cases ran
        have rest : ∃ v, batch? c next xs = some v := by
          cases h : batch? c next xs with
          | none => simp [eq, h] at succeeded
          | some v => exact ⟨_, rfl⟩
        have space := (ih post (fun v mem => typed v (List.mem_cons_of_mem _ mem)) rest).1
        exact ⟨by rw [cost, ← Nat.add_assoc, ← moved]; exact space, .inr safe⟩
  · intro ok
    obtain ⟨_, _, completed, _⟩ := batch_paid allowed checked state xs typed ok
    exact ⟨_, completed⟩

def batchRun? (k : BoxedScalarKind) (rounds : List (List Nat)) (xs : List BoxedScalar) :
    Option (List (List Wasm.Value) × Wasm.Store Host) := do
  let c ← (checkUnifiedCompilation (program k rounds)).toOption
  batch? c (initialStore c.symbolic c.target.wasmModule unifiedProvider) xs

def allocating (xs : List BoxedScalar) := xs.countP fun x => bytes x == 40

theorem cost_eq (rs : List (List Nat)) (xs : List BoxedScalar) :
    cost rs xs = rs.length * allocating xs * 40 := by
  induction xs with
  | nil => simp [cost, allocating]
  | cons x xs ih =>
    rw [cost, ih]
    have b : bytes x = 0 ∨ bytes x = 40 := by
      rw [UnboxFrame.Entry.bytes_eq]
      split <;> simp
    rcases b with b | b <;>
      simp [allocating, b, Nat.mul_add, Nat.add_mul, Nat.add_comm]

/-- Count only calls whose payload needs physical storage. Empty batches
can succeed even when a call would fail at its first increment. -/
theorem batchRun_iff (allowed : Allowed k)
    (rs : List (List Nat)) (xs : List BoxedScalar) (typed : ∀ x ∈ xs, x.kind = k) :
    (∃ result, batchRun? k rs xs = some result) ↔
      rs.length * allocating xs ≤ 107374156 ∧ (xs = [] ∨ k ≠ .uint64 ∨ Fits rs) := by
  obtain ⟨compiled, checked, _⟩ := compiled_iff allowed rs
  simp only [batchRun?, checked, Except.toOption, Bind.bind, Option.bind]
  have init := fresh compiled.symbolic compiled.target.wasmModule (reserve := 0) (by decide)
  rw [batch_iff allowed checked init xs typed, CanRun, cost_eq]
  change (1024 + rs.length * allocating xs * 40 ≤ 4294967296 ∧ _) ↔ _
  exact and_congr (by omega) Iff.rfl

theorem batchRun_result (allowed : Allowed k)
    (rs : List (List Nat)) (xs : List BoxedScalar) (typed : ∀ x ∈ xs, x.kind = k)
    {outputs last} (ran : batchRun? k rs xs = some (outputs, last)) :
    outputs = xs.map (fun x => [physicalOfLane x.lane]) ∧
      last.host.runtime.heap.heapCursor = heapBase + rs.length * allocating xs * 40 ∧
      ∃ w, ExecutionState unifiedProvider (batchAfter rs {} xs) last w 0 := by
  obtain ⟨compiled, checked, _⟩ := compiled_iff allowed rs
  simp only [batchRun?, checked, Except.toOption, Bind.bind, Option.bind] at ran
  have init := fresh compiled.symbolic compiled.target.wasmModule (reserve := 0) (by decide)
  have ok := (batch_iff allowed checked init xs typed).mp ⟨_, ran⟩
  obtain ⟨_, w, actual, cursor, post⟩ := batch_paid allowed checked init xs typed ok
  rw [ran] at actual
  cases actual
  rw [cost_eq] at cursor
  exact ⟨rfl, cursor, w, post⟩


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

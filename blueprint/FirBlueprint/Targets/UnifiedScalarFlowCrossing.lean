import FirBlueprint.Targets.UnifiedScalarFlowFault

/-! Locate the first increment that cannot be represented, across
any number of earlier boxes. Only allocations through the current
box need to fit. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

open private type_injective from FirBlueprint.Targets.UnifiedScalarFlow

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

open UnboxFrame.Entry (boxed prepare)

variable {rt prior : RuntimeState} {env : Env} {id : FVarId}
  {p : ImpureProgram} {bytes attempted : Nat} {tail : LCNF.Code .impure}

theorem before_increments (a : UInt64) (ns : List Nat) (start : Nat)
    (arg : lookup env id = some (.object (.heap rt.nextLocation)))
    (room : 1 + start + ns.sum < UInt32.size)
    (next : Overflow p (held rt (.uint64 a) (start + ns.sum)) env tail bytes prior attempted) :
    Overflow p (held rt (.uint64 a) start) env (increments id ns tail) bytes prior attempted := by
  induction ns generalizing start with
  | nil => exact next
  | cons n rest ih =>
    rw [List.sum_cons] at room
    rw [List.sum_cons, ← Nat.add_assoc] at next
    refine .inc arg (inc_held rt (.uint64 a) start n) ?_ (ih (start + n) (by omega) next)
    intro l cell eq found
    cases eq
    simp [held, BoxedScalar.kind, BoxedScalarKind.allowsTaggedRepresentation, findCell?] at found
    subst cell
    change 1 + start + n < UInt32.size
    omega

theorem crossing (a : UInt64) (paid : List Nat) (n : Nat) (rest : List Nat)
    (arg : lookup env id = some (.object (.heap rt.nextLocation)))
    (room : 1 + paid.sum < UInt32.size) (bad : UInt32.size ≤ 1 + paid.sum + n) :
    Overflow p (held rt (.uint64 a) 0) env (increments id (paid ++ n :: rest) tail)
      0 (held rt (.uint64 a) paid.sum) (1 + paid.sum + n) := by
  have split : increments id (paid ++ n :: rest) tail =
      increments id paid (.inc id n true false (increments id rest tail)) := by
    clear room bad
    induction paid with
    | nil => rfl
    | cons h t ih => simp only [List.cons_append, increments, ih]
  rw [split]
  apply before_increments a paid 0 arg room
  rw [Nat.zero_add]
  exact .stop (c := {semanticBoxCell (.uint64 a) with rc := 1 + paid.sum}) arg
    (by simp [held, BoxedScalar.kind, BoxedScalarKind.allowsTaggedRepresentation, findCell?])
    rfl rfl bad

theorem before_round (a : UInt64) (ns : List Nat) (more : List (List Nat))
    (input : lookup env (scalarId (more.length+1)) = some (.scalar (.uint64 a)))
    (room : 1 + ns.sum < UInt32.size)
    (next : ∀ {env'}, lookup env' (scalarId more.length) = some (.scalar (.uint64 a)) →
      Overflow p (held rt (.uint64 a) ns.sum) env' (body .uint64 more) bytes prior attempted) :
    Overflow p rt env (body .uint64 (ns :: more)) (40 + bytes) prior attempted := by
  let x := BoxedScalar.uint64 a
  let b := boxId more.length
  let envB := bind env b (.object (.heap rt.nextLocation))
  have packed : UnifiedLetExecution p rt env (pack .uint64 more.length)
      (held rt x 0) (.object (.heap rt.nextLocation)) 40 :=
    .box (id := scalarId (more.length+1)) (type := x.kind.semanticType) rfl input (prepare rt x).1
  refine .letBind packed ?_
  apply before_increments (rt := rt) a ns 0 (id := b) (env := envB) (lookup_bind_self ..) room
  rw [Nat.zero_add]
  have read : UnifiedLetExecution p (held rt x ns.sum) envB (unpack .uint64 more.length)
      (held rt x ns.sum) x.semanticValue 0 := by
    refine .unbox (id := b) rfl (lookup_bind_self ..) (unbox_held rt x ns.sum) ?_
    intro k type
    have same : x.kind = k := type_injective type
    subst k
    exact (unboxCompatible_iff (unbox_held rt x ns.sum)).mpr ⟨x, rfl, rfl⟩
  rw [← Nat.zero_add bytes]
  exact .letBind read (next (lookup_bind_self ..))

theorem first_overflow (a : UInt64) (leading : List (List Nat)) (paid : List Nat)
    (n : Nat) (rest : List Nat) (later : List (List Nat))
    (input : lookup env (scalarId (leading ++ (paid ++ n :: rest) :: later).length) =
      some (.scalar (.uint64 a)))
    (done : Fits leading) (room : 1 + paid.sum < UInt32.size)
    (bad : UInt32.size ≤ 1 + paid.sum + n) :
    Overflow p rt env (body .uint64 (leading ++ (paid ++ n :: rest) :: later))
      ((leading.length+1)*40) (held (after (.uint64 a) rt leading) (.uint64 a) paid.sum)
      (1 + paid.sum + n) := by
  induction leading generalizing rt env with
  | nil =>
    let x := BoxedScalar.uint64 a
    have packed : UnifiedLetExecution p rt env (pack .uint64 later.length)
        (held rt x 0) (.object (.heap rt.nextLocation)) 40 :=
      .box (id := scalarId (later.length+1)) (type := x.kind.semanticType) rfl input (prepare rt x).1
    exact .letBind (used := 40) (cost := 0) packed (crossing (rt := rt) a paid n rest (lookup_bind_self ..) room bad)
  | cons ns more ih =>
    rw [List.length_cons, show (more.length+1+1)*40 = 40 + (more.length+1)*40 by omega]
    apply before_round a ns (more ++ (paid ++ n :: rest) :: later) input (done ns (by simp))
    exact fun h => ih h (fun t ht => done t (List.mem_cons_of_mem _ ht))

theorem trap (leading : List (List Nat)) (paid : List Nat)
    (n : Nat) (rest : List Nat) (later : List (List Nat))
    (done : Fits leading) (room : 1 + paid.sum < UInt32.size)
    (bad : UInt32.size ≤ 1 + paid.sum + n)
    (space : heapBase + (leading.length+1)*40 ≤ wordModulus) :
    ∃ c, checkUnifiedCompilation (program .uint64 (leading ++ (paid ++ n :: rest) :: later)) =
      .ok c ∧ ∀ a : UInt64, ConcreteExportTrapsWith c.hosts.env c.target.wasmModule
        entry.toString (initialStore c.symbolic c.target.wasmModule unifiedProvider)
        [.i64 a] (faultPost (held (after (.uint64 a) {} leading) (.uint64 a) paid.sum)
          (1 + paid.sum + n)) := by
  let rounds := leading ++ (paid ++ n :: rest) :: later
  have ok : Allowed .uint64 := .inr (.inr rfl)
  have src := admitted ok rounds
  obtain ⟨_, _, _, _, sym, target, hosts, lowered, _, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly src
  have checked : checkUnifiedCompilation (program .uint64 rounds) = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
    rfl
  refine ⟨_, checked, fun a => ?_⟩
  exact Overflow.compiled (decl := declaration .uint64 rounds) (body := body .uint64 rounds)
    (env := bind [] (scalarId rounds.length) (.scalar (.uint64 a)))
    (inputs := #[.scalar (.uint64 a)]) (physical := [.i64 a])
    src lowered adapted resolved rfl rfl (signature ok rounds).1 rfl
    (.cons (.word64 .uint64) .nil) (fresh sym target.wasmModule space)
    (first_overflow a leading paid n rest later (lookup_bind_self ..) done room bad)

theorem split_increments (ns : List Nat) (start : Nat)
    (room : start < UInt32.size) (bad : UInt32.size ≤ start + ns.sum) :
    ∃ paid n rest, ns = paid ++ n :: rest ∧ start + paid.sum < UInt32.size ∧
      UInt32.size ≤ start + paid.sum + n := by
  induction ns generalizing start with
  | nil => simp at bad; omega
  | cons h t ih =>
    rw [List.sum_cons] at bad
    by_cases h' : start + h < UInt32.size
    · obtain ⟨paid, n, rest, rfl, safe, cross⟩ := ih (start+h) h' (by omega)
      exact ⟨h :: paid, n, rest, rfl, by rw [List.sum_cons]; omega, by rw [List.sum_cons]; omega⟩
    · exact ⟨[], h, t, rfl, room, Nat.le_of_not_gt h'⟩

theorem split_rounds (rounds : List (List Nat)) (unsafeCount : ¬ Fits rounds) :
    ∃ leading paid n rest later, rounds = leading ++ (paid ++ n :: rest) :: later ∧
      Fits leading ∧ 1 + paid.sum < UInt32.size ∧ UInt32.size ≤ 1 + paid.sum + n := by
  induction rounds with
  | nil => exact False.elim (unsafeCount (by simp [Fits]))
  | cons h t ih =>
    by_cases good : 1 + h.sum < UInt32.size
    · have failed : ¬ Fits t := by
        intro ok
        apply unsafeCount
        intro ns mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact good
        · exact ok _ m
      obtain ⟨l, p, n, r, u, rfl, done, safe, cross⟩ := ih failed
      refine ⟨h :: l, p, n, r, u, rfl, ?_, safe, cross⟩
      intro ns mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact good
      · exact done _ m
    · obtain ⟨p, n, r, rfl, safe, cross⟩ :=
        split_increments h 1 (by decide) (Nat.le_of_not_gt good)
      exact ⟨[], p, n, r, t, rfl, by simp [Fits], safe, cross⟩

theorem excludes_success {c : UnifiedCompilation} {name : String} {st args post}
    {idx gas values last}
    (trapped : ConcreteExportTrapsWith c.hosts.env c.target.wasmModule name st args post)
    (exported : c.target.wasmModule.findExport name = some idx)
    (ran : Wasm.run gas c.target.wasmModule idx st args c.hosts.env = .Success values last) :
    False := by
  obtain ⟨j, ex, limit, run⟩ := trapped
  obtain rfl := Option.some.inj (exported.symm.trans ex)
  obtain ⟨_, _, fault, _⟩ := run (max gas limit) (Nat.le_max_right ..)
  have stable := Wasm.run_fuel_mono (Nat.le_max_left gas limit)
    (fun exhausted => by rw [ran] at exhausted; contradiction)
  rw [stable, ran] at fault
  contradiction

/-- Even allowing any fuel, any return values and an arbitrary terminal store
cannot turn an overflowing count into a successful execution. -/
theorem success_iff (x : BoxedScalar) (allowed : Allowed x.kind) (rounds : List (List Nat))
    (room : heapBase + rounds.length * UnboxFrame.Entry.bytes x ≤ wordModulus) :
    (∃ c idx gas values last, checkUnifiedCompilation (program x.kind rounds) = .ok c ∧
        c.target.wasmModule.findExport entry.toString = some idx ∧
        Wasm.run gas c.target.wasmModule idx
          (initialStore c.symbolic c.target.wasmModule unifiedProvider)
          [physicalOfLane x.lane] c.hosts.env = .Success values last) ↔
      x.kind ≠ .uint64 ∨ Fits rounds := by
  constructor
  · rintro ⟨c, idx, gas, values, last, checked, exported, result⟩
    by_cases large : x.kind = .uint64
    · right
      cases x <;> try contradiction
      rename_i a
      by_contra fail
      obtain ⟨leading, paid, n, rest, later, rfl, done, safe, cross⟩ := split_rounds rounds fail
      have space : heapBase + (leading.length+1)*40 ≤ wordModulus := by
        change heapBase + (leading ++ (paid ++ n :: rest) :: later).length * 40 ≤ wordModulus at room
        rw [List.length_append, List.length_cons] at room
        omega
      obtain ⟨d, eq, traps⟩ := trap leading paid n rest later done safe cross space
      rw [large] at checked
      rw [checked] at eq
      cases eq
      exact excludes_success (c := c) (traps a) exported result
    · exact .inl large
  · intro ok
    obtain ⟨c, checked, _, runs⟩ := compiled_iff allowed rounds
    obtain ⟨idx, exported, limit, ran⟩ := (runs x rfl room).mpr ok
    obtain ⟨last, _, result, _⟩ := ran limit (Nat.le_refl _)
    exact ⟨_, _, _, _, _, checked, exported, result⟩


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

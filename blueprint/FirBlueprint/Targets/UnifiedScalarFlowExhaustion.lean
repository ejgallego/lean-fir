import FirBlueprint.Targets.UnifiedScalarFlowDepletion

/-! An exhausted round does not reach its first increment. Earlier
rounds may have any amounts consistent with their own count guards. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

open private type_injective from FirBlueprint.Targets.UnifiedScalarFlow
open UnboxFrame.Entry (boxed prepare bytes)

variable {rt prior : RuntimeState} {env : Env} {x : BoxedScalar}

private theorem paid_incs {result? : Option Value} (p : ImpureProgram) (id : FVarId) (ns : List Nat)
    (tail : LCNF.Code .impure) (start : Nat) {cost : Nat}
    (arg : lookup env id = some (boxed rt x).2)
    (room : Tagged x ∨ 1 + start + ns.sum < UInt32.size)
    (rest : RoundPath p (held rt x (start + ns.sum)) env tail cost prior result?) :
    RoundPath p (held rt x start) env (increments id ns tail) cost prior result? := by
  induction ns generalizing start with
  | nil => exact rest
  | cons n ns ih =>
    rw [List.sum_cons, ← Nat.add_assoc] at rest
    rw [List.sum_cons] at room
    have later : Tagged x ∨ 1 + (start + n) + ns.sum < UInt32.size :=
      room.imp_right (by omega)
    refine .inc arg (inc_held rt x start n) ?_ (ih (start + n) later rest)
    intro l cell eq read
    unfold boxed at eq
    split at eq
    · cases eq
    rename_i heap
    cases eq
    rw [held, ite_eq_right heap] at read
    simp [findCell?] at read
    subst cell
    change 1 + start + n < UInt32.size
    have limit := room.resolve_left heap
    omega

theorem round_path (p : ImpureProgram) (allowed : Allowed x.kind)
    (leading suffix : List (List Nat))
    (input : lookup env (scalarId (leading ++ suffix).length) = some x.semanticValue)
    (safe : Safe x leading) (large : suffix ≠ [] → bytes x = 40) :
    RoundPath p rt env (body x.kind (leading ++ suffix)) (leading.length * bytes x)
      (after x rt leading) (if suffix.isEmpty then some x.semanticValue else none) := by
  induction leading generalizing rt env with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    cases suffix with
    | nil => exact .ret input
    | cons h t => exact .stop allowed input (large (by simp))
  | cons h t ih =>
    let more := t ++ suffix
    obtain ⟨room, rest⟩ : (Tagged x ∨ 1 + h.sum < UInt32.size) ∧ Safe x t := by
      rcases safe with h | h
      · exact ⟨.inl h, .inl h⟩
      · exact ⟨.inr (h _ (by simp)), .inr (fun q mem => h q (by simp [mem]))⟩
    let envB := bind env (boxId more.length) (boxed rt x).2
    let envU := bind envB (scalarId more.length) x.semanticValue
    have unboxed : UnifiedLetExecution p (held rt x h.sum) envB (unpack x.kind more.length)
        (held rt x h.sum) x.semanticValue 0 := by
      refine .unbox (id := boxId more.length) rfl (lookup_bind_self ..)
        (unbox_held rt x h.sum) ?_
      intro k type
      have eq : x.kind = k := type_injective type
      subst k
      exact (unboxCompatible_iff (unbox_held rt x h.sum)).mpr ⟨x, rfl, rfl⟩
    have packed : UnifiedLetExecution p rt env (pack x.kind more.length)
        (boxed rt x).1 (boxed rt x).2 (bytes x) := by
      rw [← (Payload.fresh rt x).2]
      exact .box (id := scalarId (more.length + 1)) (type := x.kind.semanticType) rfl
        input (prepare rt x).1
    have tail := ih (rt := held rt x h.sum) (env := envU) (lookup_bind_self ..) rest
    have inc := paid_incs (env := envB) (rt := rt) (x := x) p (boxId more.length) h
      (.let (unpack x.kind more.length) (body x.kind more)) 0
      (lookup_bind_self ..) room (by
        rw [Nat.zero_add]
        exact .letBind unboxed (.read allowed (lookup_bind_self ..)) tail :
          RoundPath p _ _ _ (0 + t.length * bytes x) (after x (held rt x h.sum) t)
            (if suffix.isEmpty then some x.semanticValue else none))
    rw [fresh_held, Nat.zero_add] at inc
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact .letBind packed (.box allowed input) inc

theorem exhausted {gas : Nat} (allowed : Allowed x.kind)
    (leading : List (List Nat)) (ns : List Nat) (later : List (List Nat))
    (positive : 0 < gas) (safe : x.kind ≠ .uint64 ∨ Fits leading)
    (large : bytes x = 40)
    (room : heapBase + leading.length * 40 ≤ wordModulus)
    (short : wordModulus < heapBase + leading.length * 40 + 40) :
    ∃ last msg, invoke? (program x.kind (leading ++ ns :: later)) entry gas x =
        some (.Trap last msg) ∧
      spacePost (after x {} leading) (heapBase + leading.length*40) last msg := by
  let rounds := leading ++ ns :: later
  have src := admitted allowed rounds
  obtain ⟨_, _, _, _, sym, target, hosts, lowered, _, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly src
  have checked : checkUnifiedCompilation (program x.kind rounds) = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
    rfl
  let env := bind [] (scalarId rounds.length) x.semanticValue
  have bound : bindParams (declaration x.kind rounds).params #[x.semanticValue] = .ok env := rfl
  have args (w) : ConstructorArgumentsRelated w #[x.kind.abiKind].toList
      [physicalOfLane x.lane] #[x.semanticValue].toList :=
    .cons (physicalOfLane_related (x.valueRel _)) .nil
  have path := round_path (rt := {}) (env := env) (program x.kind rounds) allowed leading (ns :: later)
    (lookup_bind_self ..) ((safe_iff allowed).mpr safe) (fun _ => large)
  rw [large] at path
  obtain ⟨idx, exported, limit, runs⟩ := RoundPath.traps
    (decl := declaration x.kind rounds) (body := body x.kind rounds)
    src lowered adapted resolved rfl rfl (signature allowed rounds).1 bound (args _)
    (fresh sym target.wasmModule room) rfl short path
  obtain ⟨last, msg, ran, post⟩ := runs (limit+1) (Nat.le_succ _)
  refine ⟨last, msg, ?_, post⟩
  rw [(shallow x.kind rounds).at_positive (decl := declaration x.kind rounds)
    src rfl rfl positive x limit, invoke_eq checked exported]
  exact congrArg some ran


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

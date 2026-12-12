import FirBlueprint.Targets.UnifiedScalarFlowDepth

/-! Run the selected scalar export and retain the whole Wasm outcome.
Gas counts nesting, so one unit suffices for arbitrary round lists. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

open UnboxFrame.Entry (bytes)

def invoke? (p : ImpureProgram) (entry : Name) (gas : Nat) (x : BoxedScalar) :
    Option (Wasm.Result Host) := do
  let c ← (checkUnifiedCompilation p).toOption
  let idx ← c.target.wasmModule.findExport entry.toString
  let st := initialStore c.symbolic c.target.wasmModule unifiedProvider
  return Wasm.run gas c.target.wasmModule idx st [physicalOfLane x.lane] c.hosts.env

theorem invoke_eq {p : ImpureProgram} {entry : Name} {c : UnifiedCompilation} {idx}
    (checked : checkUnifiedCompilation p = .ok c)
    (exported : c.target.wasmModule.findExport entry.toString = some idx)
    (gas : Nat) (x : BoxedScalar) :
    invoke? p entry gas x = some (Wasm.run gas c.target.wasmModule idx
      (initialStore c.symbolic c.target.wasmModule unifiedProvider)
      [physicalOfLane x.lane] c.hosts.env) := by
  simp only [invoke?, checked, Except.toOption, Bind.bind, Option.bind, exported, Pure.pure]

theorem Shallow.gas {p entry decl body}
    (src : UnifiedProgram p entry)
    (found : p.findDecl? entry = some decl) (source : decl.value = .code body)
    (flat : Shallow body) (gas : Nat) (x : BoxedScalar) :
    invoke? p entry gas x =
      if gas = 0 then some .OutOfFuel else invoke? p entry 1 x := by
  obtain ⟨_, _, _, _, sym, target, hosts, lowered, _, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly src
  have checked : checkUnifiedCompilation p = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
    rfl
  obtain ⟨idx, exported, depth⟩ := flat.depth src found source checked
  simp only [invoke?, checked, Except.toOption, Bind.bind, Option.bind, exported, Pure.pure]
  cases gas with
  | zero => exact congrArg some (depth _ _ _ 0).2
  | succ n => exact congrArg some (depth _ _ _ n).1

theorem Shallow.at_positive {p entry decl body}
    (src : UnifiedProgram p entry)
    (found : p.findDecl? entry = some decl) (source : decl.value = .code body)
    (flat : Shallow body) {gas : Nat} (positive : 0 < gas) (x : BoxedScalar) (n : Nat) :
    invoke? p entry gas x = invoke? p entry (n+1) x := by
  rw [flat.gas src found source gas, flat.gas src found source (n+1),
    ite_eq_right (Nat.ne_of_gt positive), ite_eq_right (Nat.succ_ne_zero _)]

/-- Any matching entry accepted by the chain scan runs at depth one. -/
theorem chain_invoke {p : ImpureProgram} {entry : Name} {decl : LCNF.Decl .impure}
    {param : LCNF.Param .impure} {code : LCNF.Code .impure} {n gas : Nat} (x : BoxedScalar)
    (src : UnifiedProgram p entry) (found : p.findDecl? entry = some decl)
    (body : decl.value = .code code) (params : decl.params = #[param])
    (input : declarationParameterKinds? p decl = some #[x.kind.abiKind])
    (result : effectiveDeclarationResultKind? decl = some x.kind.abiKind)
    (pass : chain (.scalar param.fvarId x.kind) code = some n)
    (room : heapBase + n * bytes x ≤ wordModulus) (positive : 0 < gas) :
    ∃ rt sourceFuel last w,
      (∀ fuel ≥ sourceFuel, runProgram fuel validationExternals p entry #[x.semanticValue] {} =
        .done (ReturnedObservation rt x.semanticValue)) ∧
      invoke? p entry gas x = some (.Success [physicalOfLane x.lane] last) ∧
      last.host.failure? = none ∧ ConcreteRuntimeRel last.host.runtime w rt := by
  obtain ⟨sym, target, hosts, lowered, _, adapted, resolved, runs⟩ :=
    chain_runner src found body params input result pass
  have checked : checkUnifiedCompilation p = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
    rfl
  obtain ⟨rt, fuel, idx, limit, raw, exported, run⟩ := runs x rfl room
  obtain ⟨last, w, returned, clean, rel⟩ := run (limit+1) (Nat.le_succ _)
  refine ⟨rt, fuel, last, w, raw, ?_, clean, rel⟩
  rw [(shallow_of_chain pass).at_positive src found body positive x limit]
  rw [invoke_eq checked exported, returned]

namespace Family

theorem at_zero {k : BoxedScalarKind} (allowed : Allowed k)
    (rounds : List (List Nat)) (x : BoxedScalar) :
    invoke? (program k rounds) entry 0 x = some .OutOfFuel := by
  exact (shallow k rounds).gas (decl := declaration k rounds)
    (admitted allowed rounds) rfl rfl 0 x

theorem returned {gas : Nat} (x : BoxedScalar) (allowed : Allowed x.kind)
    (rounds : List (List Nat)) (positive : 0 < gas)
    (space : heapBase + rounds.length * bytes x ≤ wordModulus)
    (safe : x.kind ≠ .uint64 ∨ Fits rounds) :
    ∃ last w, invoke? (program x.kind rounds) entry gas x =
        some (.Success [physicalOfLane x.lane] last) ∧
      last.host.failure? = none ∧ ConcreteRuntimeRel last.host.runtime w (after x {} rounds) := by
  obtain ⟨c, checked, _, ok⟩ := compiled_iff allowed rounds
  obtain ⟨idx, exported, limit, runs⟩ := (ok x rfl space).mpr safe
  obtain ⟨last, w, ran, clean, rel⟩ := runs (limit+1) (Nat.le_succ _)
  refine ⟨last, w, ?_, clean, rel⟩
  rw [(shallow x.kind rounds).at_positive (decl := declaration x.kind rounds)
    (admitted allowed rounds) rfl rfl positive x limit, invoke_eq checked exported, ran]

theorem trapped {gas : Nat} (a : UInt64) (positive : 0 < gas)
    (leading : List (List Nat)) (paid : List Nat)
    (n : Nat) (rest : List Nat) (later : List (List Nat))
    (done : Fits leading) (room : 1 + paid.sum < UInt32.size)
    (bad : UInt32.size ≤ 1 + paid.sum + n)
    (space : heapBase + (leading.length+1)*40 ≤ wordModulus) :
    ∃ last msg, invoke? (program .uint64 (leading ++ (paid ++ n :: rest) :: later))
      entry gas (.uint64 a) = some (.Trap last msg) ∧
      faultPost (held (after (.uint64 a) {} leading) (.uint64 a) paid.sum)
        (1 + paid.sum + n) last msg := by
  let rounds := leading ++ (paid ++ n :: rest) :: later
  have ok : Allowed .uint64 := .inr (.inr rfl)
  obtain ⟨c, checked, runs⟩ := trap leading paid n rest later done room bad space
  obtain ⟨idx, exported, limit, run⟩ := runs a
  obtain ⟨last, msg, ran, post⟩ := run (limit+1) (Nat.le_succ _)
  refine ⟨last, msg, ?_, post⟩
  rw [(shallow .uint64 rounds).at_positive (decl := declaration .uint64 rounds)
    (admitted ok rounds) rfl rfl positive (.uint64 a) limit, invoke_eq checked exported]
  exact congrArg some ran

end Family


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow

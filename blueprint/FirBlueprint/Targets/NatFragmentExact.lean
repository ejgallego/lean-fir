import FirBlueprint.Targets.NatFragmentRunner

/-! One positive unit of Talos fuel suffices to realize the affine result
or to observe the trap at the first unpaid operation. -/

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

variable {hosts : ResolvedHosts} {a b gas : Nat}

def OutcomeAt (f : Formula) (a b : Nat) (out : Option (Wasm.Result Host)) : Prop :=
  if inputEnd a b ≤ wordModulus then
    match firstUnpaid (inputEnd a b) (f.demands a b) with
    | none => ∃ values last, out = some (.Success values last) ∧
        NatAddRun.read? last values = some (f.answer.atPair a b)
    | some (cursor, n) => ∃ last msg, out = some (.Trap last msg) ∧ unpaidPost cursor n last msg
  else out = none

theorem EntryProfile.outcome (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (preservation : PreservesNamedExecution program entryName target hosts)
    (gas a b : Nat) :
    OutcomeAt (formula program entryName) a b (execute? sym target hosts entryName (gas + 1) a b) := by
  unfold OutcomeAt
  split
  next fits =>
    obtain ⟨st, l, r, w, rt, u, v, prepared, cursor, valid, related, installed, first, second, ua, vb⟩ :=
      preparedPair sym target.wasmModule fits
    let args := [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
    have raw {idx : Nat} (found : target.wasmModule.findExport entryName.toString = some idx)
        (k : Nat) : execute? sym target hosts entryName (gas + 1) a b =
          some (Wasm.run (k + 1) target.wasmModule idx st args hosts.env) := by
      rw [(p.oneFuel lower adapt found st args hosts.env k).1]
      rw [← (p.oneFuel lower adapt found st args hosts.env gas).1]
      simp [execute?, prepared, found, args]
    cases scan : firstUnpaid (inputEnd a b) ((formula program entryName).demands a b) with
    | none =>
      have enough := ((formula program entryName).fits a b _ fits).mp scan
      have budget : st.host.runtime.heap.AddressSpaceBudget ((formula program entryName).bytes a b) :=
        ⟨valid.1, by rw [cursor]; exact enough⟩
      obtain ⟨_, _, _, idx, found, threshold, successes⟩ :=
        p.exportFormula preservation related installed first second ua vb budget
      obtain ⟨values, last, ran, _, decoded⟩ := successes (threshold + 1) (by omega)
      exact ⟨values, last, (raw found threshold).trans (congrArg some ran), decoded⟩
    | some pair =>
      obtain ⟨stop, n⟩ := pair
      rw [← cursor] at scan
      obtain ⟨idx, found, threshold, failures⟩ :=
        p.traps lower adapt resolve related installed first second ua vb valid scan
      obtain ⟨last, msg, trapped, post⟩ := failures (threshold + 1) (by omega)
      exact ⟨last, msg, (raw found threshold).trans (congrArg some trapped), post⟩
  next short =>
    cases prepared : prepare? sym target.wasmModule a b with
    | none => simp [execute?, prepared]
    | some pair =>
      obtain ⟨st, l, r⟩ := pair
      exact False.elim (short (prepare_fits prepared))

theorem EntryProfile.zero (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target) (hosts : ResolvedHosts) (a b : Nat) :
    answer? sym target hosts entryName 0 a b = none := by
  cases prepared : prepare? sym target.wasmModule a b with
  | none => simp [answer?, execute?, prepared]
  | some pair =>
    obtain ⟨st, l, r⟩ := pair
    cases found : target.wasmModule.findExport entryName.toString with
    | none => simp [answer?, execute?, prepared, found]
    | some idx =>
      let args := [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
      have eq : execute? sym target hosts entryName 0 a b =
          some (Wasm.run 0 target.wasmModule idx st args hosts.env) := by
        simp [execute?, prepared, found, args]
      have invalid := (p.oneFuel lower adapt found st args hosts.env 0).2
      cases run : Wasm.run 0 target.wasmModule idx st args hosts.env <;>
        first | exact False.elim (invalid _ _ run) | simp [answer?, eq, run]

theorem EntryProfile.answer_iff (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (preservation : PreservesNamedExecution program entryName target hosts)
    (gas a b n : Nat) :
    answer? sym target hosts entryName gas a b = some n ↔
      0 < gas ∧ (formula program entryName).required a b ≤ wordModulus ∧
        n = (formula program entryName).answer.atPair a b := by
  cases gas with
  | zero => simp [p.zero lower adapt]
  | succ gas =>
    have actual := p.outcome lower adapt resolve preservation gas a b
    unfold OutcomeAt at actual
    split at actual
    next fits =>
      have price := (formula program entryName).fits a b _ fits
      split at actual
      · rename_i scan
        obtain ⟨_, _, ran, decoded⟩ := actual
        simp [answer?, ran, decoded, Formula.required, price.mp scan, eq_comm]
      · rename_i cursor value scan
        have short : ¬ (formula program entryName).required a b ≤ wordModulus :=
          fun enough => by rw [price.mpr enough] at scan; contradiction
        obtain ⟨_, _, ran, _⟩ := actual
        simp [answer?, ran, short]
    next short =>
      have all : ¬ (formula program entryName).required a b ≤ wordModulus := by
        unfold Formula.required
        omega
      simp [answer?, actual, all]


theorem natFragmentExecutable (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program) :
    let f := formula program entryName
    (∀ a b, f.bytes a b = namedAllocationBytes program entryName a b) ∧
    (∀ {rt u v a b}, Below rt → NatArgument rt u a → NatArgument rt v b →
      ∃ final result, EvaluatesFormula program entryName rt u v a b final result) ∧
    ∃ sym target hosts,
      lowerSupported program = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      (∀ gas a b, OutcomeAt f a b (execute? sym target hosts entryName (gas + 1) a b)) ∧
      ∀ gas a b n, answer? sym target hosts entryName gas a b = some n ↔
        0 < gas ∧ f.required a b ≤ wordModulus ∧ n = f.answer.atPair a b := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨_, _, _, lower, valid, adapt, resolve, preservation⟩ :=
    natFragmentCompilerPreservation source canonical
  exact ⟨p.formula_bytes, fun below x y => p.evaluatesFormula below x y, _, _, _,
    lower, valid, adapt, resolve, p.outcome lower adapt resolve preservation,
    p.answer_iff lower adapt resolve preservation⟩

end FirBlueprint.Targets.NatFragment

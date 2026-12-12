import FirBlueprint.Targets.UnifiedReturnedInputs
import FirBlueprint.Targets.UnifiedRunSafety
import FirBlueprint.Targets.UnifiedInversion
import FirBlueprint.Targets.CoreFragmentExecution

/-! Separate source representation and ownership checks from allocation
accounting. On returning checked programs these are the only guards
needed to recover some charged derivation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.SourceSafety
open private validationExternals from Fir.Validation.LCNF
open private FirBlueprint.Targets.CoreFragment.invokeSaturated from FirBlueprint.Targets.CoreFragmentExecution
open private declarationRequest from FirBlueprint.Targets.UnifiedFragmentExecution

namespace FirBlueprint.Targets.UnifiedFragment

def LetGuard (s : MachineState) (decl : LCNF.LetDecl .impure) : Prop :=
  match decl.value with
  | .unbox id =>
      ∀ object, lookup s.env id = some object →
        ∀ kind : BoxedScalarKind, decl.type = kind.semanticType →
          SourceUnboxKindCompatible s.runtime kind object
  | .fap name args =>
      ∀ target data values, s.program.findDecl? name = some target →
        target.value = .extern data → evalArgs s.env args = .ok values →
        ArrayRoom s.runtime name values
  | _ => True

def StepGuard (s : MachineState) : Prop :=
  match s.control with
  | .code (.let decl _) => LetGuard s decl
  | .code (.inc id amount _ _ _) =>
      ∀ l c, lookup s.env id = some (.object (.heap l)) →
        findCell? s.runtime.heap l = some c → c.rc + amount < UInt32.size
  | _ => True

/-- A property of reachable source states, independent of fuel, byte
charges, termination, the target heap and the program's return value. -/
def GuardsHold (start : MachineState) : Prop :=
  ∀ {count s next}, ExecSteps validationExternals count start s →
    executeStep validationExternals s = .next next → StepGuard s

theorem LocalCharge.guard {s cost} (paid : LocalCharge s cost) : StepGuard s := by
  unfold LocalCharge at paid
  unfold StepGuard
  cases ctrl : s.control <;> try trivial
  rename_i code
  rw [ctrl] at paid
  cases code <;> try trivial
  case inc => exact paid.2
  case «let» decl tail =>
    change LetCharge s decl cost at paid
    change LetGuard s decl
    unfold LetGuard
    unfold LetCharge at paid
    cases eq : decl.value <;> try trivial
    case unbox =>
      simp only [eq, DirectCharge] at paid
      exact paid.2
    case fap =>
      intro target data values found code operands
      rw [eq] at paid
      simp only [found, code] at paid
      exact (paid values operands).room

namespace Recovery

/-- During inversion allow an as-yet unproved charge only when the
step guard holds. Once a charge is exhibited this second case is
impossible. No unchecked charge appears in the recovered derivation. -/
def PendingCharge (s : MachineState) (cost : Nat) : Prop :=
  LocalCharge s cost ∨ (StepGuard s ∧ ¬ ∃ bytes, LocalCharge s bytes)

theorem PendingCharge.resolve {s cost} (paid : PendingCharge s cost)
    (produce : StepGuard s → ∃ bytes, LocalCharge s bytes) : LocalCharge s cost :=
  paid.elim id fun h => False.elim (h.2 (produce h.1))

theorem relax {s fuel reserve}
    (safe : SafeThrough validationExternals LocalCharge fuel s reserve) :
    SafeThrough validationExternals PendingCharge fuel s reserve := by
  induction fuel generalizing s reserve with
  | zero => trivial
  | succ n ih =>
    intro next step
    obtain ⟨cost, charge, bound, rest⟩ := safe next step
    exact ⟨cost, .inl charge, bound, ih rest⟩

theorem available {s} (guard : GuardsHold s) (fuel : Nat) :
    ∃ reserve, SafeThrough validationExternals PendingCharge fuel s reserve := by
  induction fuel generalizing s with
  | zero => exact ⟨0, trivial⟩
  | succ fuel ih =>
    cases step : executeStep validationExternals s with
    | done => exact ⟨0, fun _ next => by rw [step] at next; contradiction⟩
    | next t =>
      obtain ⟨reserve, rest⟩ := ih (s := t) (fun path => guard (.step step path))
      have existsCharge : ∃ cost, PendingCharge s cost := by
        by_cases ok : ∃ cost, LocalCharge s cost
        · obtain ⟨cost, paid⟩ := ok
          exact ⟨cost, .inl paid⟩
        · exact ⟨0, .inr ⟨guard (.refl _) step, ok⟩⟩
      obtain ⟨cost, charge⟩ := existsCharge
      refine ⟨cost + reserve, fun next other => ?_⟩
      cases ExecResult.next.inj (step.symm.trans other)
      exact ⟨cost, charge, Nat.le_add_right .., by simpa using rest⟩

variable {s : MachineState} {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
  {cost : Nat}

/-- A successful direct let always has a cost once the unbox
compatibility check is available. -/
theorem directCost {result}
    (ctrl : s.control = .code (.let decl tail))
    (guard : StepGuard s)
    (evaluated : evalLetValue s decl = .ok result) :
    ∃ n, DirectCharge s decl n := by
  simp only [StepGuard, ctrl, LetGuard] at guard
  unfold DirectCharge
  cases binder : decl.value <;> try exact ⟨_, rfl⟩
  case unbox =>
    rw [binder] at guard
    exact ⟨0, rfl, guard⟩
  case box ty id _ =>
    cases read : lookupValue s.env id with
    | error => simp [evalLetValue, binder, read, Bind.bind, Except.bind] at evaluated
    | ok scalar =>
      cases alloc : Fir.LeanIR.Impure.box s.runtime ty scalar with
      | error => simp [evalLetValue, binder, read, alloc, Bind.bind, Except.bind] at evaluated
      | ok data =>
        obtain ⟨after, value⟩ := data
        simp [evalLetValue, binder, read, alloc, Bind.bind, Except.bind, pure, Except.pure]

theorem PendingCharge.direct {result}
    (paid : PendingCharge s cost) (ctrl : s.control = .code (.let decl tail))
    (direct : ∀ name args, decl.value ≠ .fap name args)
    (evaluated : evalLetValue s decl = .ok result) :
    DirectCharge s decl cost := by
  have equ (n : Nat) : LocalCharge s n ↔ DirectCharge s decl n := by
    simp only [LocalCharge, ctrl, LetCharge]
  apply (equ cost).mp
  apply paid.resolve
  intro guard
  simp only [equ]
  exact directCost ctrl guard evaluated

/-- Force the invocation immediately after the staging step. A fault
there would contradict the returned outcome of the entire run. -/
theorem externalCost {target : LCNF.Decl .impure}
    {entry obs fuel value args values callee metadata}
    (ctrl : s.control = .code (.let decl tail))
    (src : UnifiedProgram s.program entry)
    (guard : StepGuard s) (done : run fuel validationExternals s = .done obs)
    (returned : obs.outcome = .returned value)
    (binder : decl.value = .fap target.name args)
    (operands : evalArgs s.env args = .ok values)
    (found : s.program.findDecl? target.name = some target)
    (positive : 0 < target.params.size) (bound : bindParams target.params values = .ok callee)
    (external : target.value = .extern metadata) :
    ∃ cost, ExternalInputs s.runtime target.name values cost := by
  simp only [StepGuard, ctrl, LetGuard, binder] at guard
  have room := guard target metadata values found external operands
  have member := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  obtain ⟨op, _, named, _⟩ := unifiedExternalImport src member external
  let staged := { pushBindFrame s decl tail with control := .invokeName target.name values }
  let waiting := { staged with env := callee, joins := [] }
  let req := declarationRequest target values
  have head : executeStep validationExternals s = .next staged := by
    simp [executeStep, coreStep, ctrl, evalLetValue, binder, operands, staged, pushBindFrame,
      Bind.bind, Except.bind, pure, Except.pure]
  have enter := FirBlueprint.Targets.CoreFragment.invokeSaturated
    (state := staged) rfl found positive bound
  rw [external] at enter
  have classified : coreStep staged = .external req waiting := enter
  cases called : validationExternals.call req s.runtime with
  | error f =>
    have enough := SourceFuel.done_mono (more := fuel + 1 + 1) done (by omega)
    rw [run, head] at enough
    change run (fuel + 1) validationExternals staged = .done obs at enough
    simp only [run, executeStep, classified, show waiting.runtime = s.runtime from rfl, called]
      at enough
    cases enough
    contradiction
  | ok response => exact externalInputs_of_call (req := req) named room called

theorem PendingCharge.external {target : LCNF.Decl .impure}
    {entry obs fuel reserve args values callee metadata}
    (paid : PendingCharge s cost) (ctrl : s.control = .code (.let decl tail))
    (src : UnifiedProgram s.program entry)
    (run : GuardedRun validationExternals PendingCharge obs fuel reserve s)
    (binder : decl.value = .fap target.name args)
    (operands : evalArgs s.env args = .ok values)
    (found : s.program.findDecl? target.name = some target)
    (positive : 0 < target.params.size) (bound : bindParams target.params values = .ok callee)
    (external : target.value = .extern metadata) :
    ExternalInputs s.runtime target.name values cost := by
  have equ (n : Nat) : LocalCharge s n ↔ ExternalInputs s.runtime target.name values n := by
    simp [LocalCharge, ctrl, LetCharge, binder, found, external, operands]
  apply (equ cost).mp
  apply paid.resolve
  intro guard
  simp only [equ]
  obtain ⟨_, returned⟩ := run.success
  exact externalCost ctrl src guard run.done returned binder operands found positive bound external

end Recovery

end FirBlueprint.Targets.UnifiedFragment

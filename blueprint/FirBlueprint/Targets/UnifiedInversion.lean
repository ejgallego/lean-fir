import FirBlueprint.Targets.SourceSafety
import FirBlueprint.Targets.JoinFragmentPreservation
import FirBlueprint.Targets.UnifiedFragmentExecution
import FirTalos.ConcreteFinalLcnfTyping

/-! Recover operands, saturation, and lexical destinations from a successful
interpreter prefix. The frame stack can still contain pending calls. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.SourceSafety
open FirBlueprint.Targets.JoinFragment
open private checkCallOperands from FirBlueprint.Contracts.UnifiedFragment
open private RuntimeJoins from FirBlueprint.Targets.JoinFragmentPreservation
open private joinTargetMember from FirBlueprint.Targets.JoinFragmentLowering

namespace FirBlueprint.Targets.UnifiedFragment.Recovery

variable {program : ImpureProgram} {joins actual : JoinEnv} {locals : LocalKinds} {kind : AbiKind}
  {impl : ExternalImpl} {charge : MachineState → Nat → Prop} {fuel reserve : Nat}
  {obs : Observation} {s : MachineState}

abbrev atControl (program : ImpureProgram) (runtime : RuntimeState) (env : Env)
    (joins : JoinEnv) (frames : List Frame) (control : Control) : MachineState :=
  { program, runtime, env, joins, frames, control }

theorem requireOk {α : Type} (h : GuardedRun impl charge obs fuel reserve s)
    (test : Except RuntimeFault α)
    (fails : ∀ f, test = .error f → coreStep s = fail s f) :
    ∃ value, test = .ok value := by
  cases eq : test with
  | ok v => exact ⟨_, rfl⟩
  | error f =>
    exact False.elim (h.noFault (waiting := s) (fault := f) (by rw [executeStep, fails _ eq]; rfl))

theorem requireSome {α : Type} (h : GuardedRun impl charge obs fuel reserve s)
    (test : Option α) (f : RuntimeFault)
    (fails : test = none → coreStep s = fail s f) :
    ∃ value, test = some value := by
  cases eq : test with
  | some v => exact ⟨_, rfl⟩
  | none =>
    exact False.elim (h.noFault (waiting := s) (fault := f) (by rw [executeStep, fails eq]; rfl))

/-- The unified operand checker rules out both under- and over-application. -/
theorem saturated {name args env values}
    (checked : checkLet program locals kind (.fap name args) = true)
    (operands : evalArgs env args = .ok values) :
    ∃ (target : LCNF.Decl .impure) (calleeEnv : Env), target.name = name ∧
      program.findDecl? name = some target ∧ 0 < target.params.size ∧
      bindParams target.params values = .ok calleeEnv := by
  simp only [checkLet, Bool.and_eq_true, Bool.not_eq_true'] at checked
  cases found : program.findDecl? name with
  | none => simp [found] at checked
  | some target =>
    cases known : declarationParameterKinds? program target with
    | none => simp [found, known] at checked
    | some kinds =>
      simp only [found, Option.any_some, known, Bool.and_eq_true, checkCallOperands,
        beq_iff_eq] at checked
      have count := FirTalos.Concrete.declarationParameterKinds?_size_of_some known
      have actual := FirTalos.Concrete.evalArgs_size_of_ok operands
      have nonempty : 0 < args.size := by
        simpa [Array.isEmpty, Nat.pos_iff_ne_zero] using checked.1
      have same : target.params.size = values.size := by omega
      have bound : ∃ env, bindParams target.params values = .ok env := by simp [bindParams, same]
      obtain ⟨calleeEnv, binds⟩ := bound
      exact ⟨target, calleeEnv, eq_of_beq (Array.find?_some
        (p := fun d : LCNF.Decl .impure => d.name == name) found), rfl, by omega, binds⟩

theorem lexicalTarget {id args}
    (checked : checkUnifiedCode program locals joins kind (.jmp id args) = true) :
    ∃ target, Fir.LeanIR.Impure.findJoinPoint? joins id = some target := by
  rw [checkUnifiedCode, findCompilerJoinPoint] at checked
  cases found : Fir.LeanIR.Impure.findJoinPoint? joins id with
  | none => simp [found] at checked
  | some target => exact ⟨_, rfl⟩

/-- Leaving a lexical block does not remove its declaration from the
machine. The declaration is fresh for all still-visible names. -/
theorem outerJoins {decl : LCNF.FunDecl .impure}
    (fresh : decl.fvarId.name ∉ joins.map (fun p => p.1.name))
    (visible : RuntimeJoins ((decl.fvarId, decl) :: joins) actual) :
    RuntimeJoins joins actual := by
  intro label target found
  have other : decl.fvarId.name ≠ label.name := by
    intro same
    apply fresh
    simpa only [List.map_map, Function.comp_def] using
      (List.mem_map.mpr ⟨label, (joinTargetMember found).1, same.symm⟩ :
        decl.fvarId.name ∈ (joins.map Prod.fst).map FVarId.name)
  exact visible _ _ (by simp [Fir.LeanIR.Impure.findJoinPoint?, other, found])

end FirBlueprint.Targets.UnifiedFragment.Recovery

import FirBlueprint.Targets.ResidentArithZeroImportPrograms

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open FirBlueprint.Contracts.ArithFragment FirBlueprint.Targets.ArithFragment
open FirBlueprint.Targets.ArithFragment.Examples FirBlueprint.Targets.WasmBinaryDecoder
open private parameterRetained objectResultKind from FirBlueprint.Targets.ArithFragmentLowering
open private recursiveDecl externDecl from FirBlueprint.Targets.ArithFragmentAcceptance

namespace FirBlueprint.Targets.ResidentArithZeroImport

attribute [local cbv_opaque] effectiveDeclarationResultKind? erasedOnlyParameter

private theorem externalKind (op : NatOperation) :
    effectiveDeclarationResultKind? (externDecl op) = some op.resultKind := by
  cases op <;> rfl

private theorem symbolicOfFunctions {p : Fir.LeanIR.ImpureProgram} {entry : Name}
    (admit : ArithProgram p entry) {fns : Array Fir.Wasm.Function}
    (compiled : p.decls.filterMapM (lowerDecl p #[]) = .ok fns) :
    lowerSupported p = .ok (arithSymbolicModule p fns) := by
  obtain ⟨sym, lowered, profile⟩ := arithFragmentLowering admit admit.canonical
  have raw : lower p = .ok sym := by
    cases checked : validateSupported p <;> cases ran : lower p <;>
      simp_all [lowerSupported, Bind.bind, Except.bind, pure, Except.pure]
  unfold lower lowerWithClosureTargetFilter at raw
  simp only [arithCacheEmpty admit, Option.map_none, ← show
    lowerDecl p #[] = lowerDeclWithClosureCandidates p #[] none from rfl, compiled,
    Bind.bind, Except.bind, pure, Except.pure] at raw
  split at raw <;> try contradiction
  split at raw <;> try contradiction
  cases raw
  exact lowered.trans (congrArg Except.ok profile.shape)

-- The result analysis is opaque to the kernel. Retain all its possible
-- object-family answers when reducing the production compiler.
local macro "lowerRecursive" prog:ident admission:ident entry:ident test:term:arg combine:term:arg
    threshold:num base:num : tactic => `(tactic| (
  obtain ⟨k, selected, obj⟩ := objectResultKind
    (decl := recursiveDecl $entry $test $combine $threshold $base) rfl
  refine ⟨k, obj, symbolicOfFunctions $admission ?_⟩
  have decision := externalKind $test
  have subtract := externalKind .sub
  have finish := externalKind $combine
  have userParam := parameterRetained $admission ($admission).canonical
    (decl := recursiveDecl $entry $test $combine $threshold $base) (by unfold $prog; simp)
  have decisionParam := parameterRetained $admission ($admission).canonical
    (decl := externDecl $test) (by unfold $prog; simp)
  have subParam := parameterRetained $admission ($admission).canonical
    (decl := externDecl .sub) (by unfold $prog; simp)
  have combineParam := parameterRetained $admission ($admission).canonical
    (decl := externDecl $combine) (by unfold $prog; simp)
  cbv at selected decision subtract finish
  conv at userParam => intro param; cbv
  conv at decisionParam => intro param; cbv
  conv at subParam => intro param; cbv
  conv at combineParam => intro param; cbv
  cases k <;> cases obj
  all_goals
    cbv
    repeat ((first | rw [decision] | rw [subtract] | rw [finish] | rw [selected]
                   | rw [userParam] | rw [decisionParam] | rw [subParam] | rw [combineParam]); cbv)))

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem factorialLowered : ∃ k : AbiKind, k.isObjectLike = true ∧
    lowerSupported factorialProgram = .ok (factorialSymbolic k) := by
  lowerRecursive factorialProgram factorialArithProgram factorialEntry .eq .mul 0 1

theorem triangularLowered : ∃ k : AbiKind, k.isObjectLike = true ∧
    lowerSupported triangularSumProgram = .ok (triangularSymbolic k) := by
  lowerRecursive triangularSumProgram triangularSumArithProgram triangularSumEntry .lt .add 1 0

end FirBlueprint.Targets.ResidentArithZeroImport

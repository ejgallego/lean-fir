import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Lower
import FirBlueprint.Targets.RcFlowTail

/-!
# Pipeline non-forwarding for PAP + RC + variable-call + return entries

An entry declaration whose body builds a partial application `pap` of a
return-only target `target`, runs an `rcPrefix` schedule on `pap.fvarId`,
invokes `pap.fvarId` via a variable call `decl.value = .fvar pap.fvarId args`,
and returns `decl.fvarId` never forwards any free variable to an erased
parameter, provided no captured parameter of `target` is a raw erased/void sink
(`erasedParameterSinkType p.type = false`, which holds definitionally whenever
`p.type = LCNF.ImpureType.tobject` or any other canonical non-erased, non-void
`LCNF.ImpureType`).

The compiler treats the two uses of entry parameters differently.
- Captured inputs passed to `.pap target.name fixed` are inspected statically by
  `namedArgsForwardToErasedParameterAux`; they never reach an erased sink when
  `target` is return-only with non-sink captured parameter types.
- Supplied inputs passed to the variable call `.fvar pap.fvarId args` never
  contribute to `fvarForwardedToErasedParameter` (whose `letValue` helper only
  inspects `.fap`/`.pap`).

Consequently `erasedOnlyParameter program entry param = false` for every
parameter `param`, and a canonical object target preserves each direct
entry parameter kind.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private erasedParameterTraversalFuel erasedOnlyParameterAux
  parameterAcceptsErasedForwardingAux namedArgsForwardToErasedParameterAux
  letValueForwardsToErasedParameterAux fvarForwardedToErasedParameterAux
  from Fir.Wasm.Lower

private theorem erasedOnlyParameterAux_of_return
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) {target : LCNF.Decl .impure}
    {id : FVarId} (param : LCNF.Param .impure)
    (targetBody : target.value = .code (.return id)) :
    erasedOnlyParameterAux program fuel visited target param = false := by
  cases fuel with
  | zero =>
      simp [erasedOnlyParameterAux]
  | succ fuel =>
      simp [erasedOnlyParameterAux, targetBody, fvarForwardedToErasedParameterAux]

private theorem parameterAcceptsErasedForwardingAux_of_return
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) {target : LCNF.Decl .impure}
    {id : FVarId} {param : LCNF.Param .impure}
    (targetBody : target.value = .code (.return id))
    (notSink : erasedParameterSinkType param.type = false) :
    parameterAcceptsErasedForwardingAux program fuel visited target param = false := by
  simp [parameterAcceptsErasedForwardingAux, notSink,
    erasedOnlyParameterAux_of_return program fuel visited param targetBody]

private theorem namedArgsForwardToErasedParameterAux_of_return
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked : FVarId)
    {target : LCNF.Decl .impure} {id : FVarId}
    {fixed : Array (LCNF.Arg .impure)}
    (targetFound : program.findDecl? target.name = some target)
    (targetBody : target.value = .code (.return id))
    (nonSink : ∀ p ∈ (target.params.extract 0 fixed.size).toList,
      erasedParameterSinkType p.type = false) :
    namedArgsForwardToErasedParameterAux program fuel visited tracked target.name fixed = false := by
  unfold namedArgsForwardToErasedParameterAux
  rw [targetFound]
  dsimp only
  apply Bool.eq_false_iff.mpr
  intro hTrue
  have hAny := (Bool.and_eq_true _ _).mp hTrue |>.2
  obtain ⟨pair, _, hPair⟩ := Array.any_eq_true'.mp hAny
  have hMemParam : pair.val.fst ∈ (target.params.extract 0 fixed.size).toList :=
    Array.mem_toList_iff.mpr (Array.of_mem_zip pair.property).1
  have hNotSink := nonSink pair.val.fst hMemParam
  have hNoForward :=
    parameterAcceptsErasedForwardingAux_of_return program fuel visited targetBody hNotSink
  cases hArg : pair.val.snd with
  | fvar fvarId =>
      simp [hArg, hNoForward] at hPair
  | erased =>
      simp [hArg] at hPair
  | type _ h => nomatch h

private theorem letValueForwardsToErasedParameterAux_fvar
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked fn : FVarId)
    (args : Array (LCNF.Arg .impure)) :
    letValueForwardsToErasedParameterAux program fuel visited tracked (.fvar fn args) = false := by
  simp [letValueForwardsToErasedParameterAux]

private theorem fvarForwardedToErasedParameterAux_rcPrefix
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked x : FVarId)
    (steps : List (Bool × Nat)) (tail : LCNF.Code .impure) :
    fvarForwardedToErasedParameterAux program fuel visited tracked (rcPrefix x steps tail) =
      fvarForwardedToErasedParameterAux program fuel visited tracked tail := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change fvarForwardedToErasedParameterAux program fuel visited tracked
            (.inc x count true false (rcPrefix x rest tail)) = _
          rw [fvarForwardedToErasedParameterAux]
          exact ih
      | false =>
          change fvarForwardedToErasedParameterAux program fuel visited tracked
            (.dec x count true false none (rcPrefix x rest tail)) = _
          rw [fvarForwardedToErasedParameterAux]
          exact ih

private theorem mem_toList_of_mem_extract_toList
    {α : Type} {xs : Array α} {start stop : Nat} {x : α}
    (hMem : x ∈ (xs.extract start stop).toList) :
    x ∈ xs.toList := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
  have hi' : i < (xs.extract start stop).size := by
    rwa [Array.length_toList] at hi
  have hBound : start + i < xs.size := by
    have hSize := hi'
    rw [Array.size_extract] at hSize
    omega
  have hElem : (xs.extract start stop).toList[i]'hi = xs[start + i]'hBound := by
    rw [Array.getElem_toList]
    exact Array.getElem_extract hi'
  rw [hElem]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem hBound)

/-- A partial application to a return-only target whose captured parameter
slots are non-sink never forwards any tracked variable to an erased parameter. -/
theorem namedArgsForwardToErasedParameter_of_return
    {program : Fir.LeanIR.ImpureProgram} {target : LCNF.Decl .impure}
    {id : FVarId} {fixed : Array (LCNF.Arg .impure)}
    (targetFound : program.findDecl? target.name = some target)
    (targetBody : target.value = .code (.return id))
    (nonSink : ∀ p ∈ (target.params.extract 0 fixed.size).toList,
      erasedParameterSinkType p.type = false)
    (tracked : FVarId) :
    namedArgsForwardToErasedParameter program tracked target.name fixed = false :=
  namedArgsForwardToErasedParameterAux_of_return program _ [] tracked
    targetFound targetBody nonSink

/-- An entry body consisting solely of a PAP of a return-only target (with
non-sink captured parameter types), an `rcPrefix` schedule on the PAP, a
variable closure call `decl.value = .fvar pap.fvarId args`, and a return of
`decl.fvarId` never forwards any free variable to an erased parameter. -/
theorem fvarForwardedToErasedParameter_pap_rc_apply_return
    {program : Fir.LeanIR.ImpureProgram} {target : LCNF.Decl .impure}
    {pap decl : LCNF.LetDecl .impure} {fixed args : Array (LCNF.Arg .impure)}
    {steps : List (Bool × Nat)} {id : FVarId}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : program.findDecl? target.name = some target)
    (targetBody : target.value = .code (.return id))
    (call : decl.value = .fvar pap.fvarId args)
    (nonSink : ∀ p ∈ (target.params.extract 0 fixed.size).toList,
      erasedParameterSinkType p.type = false)
    (tracked : FVarId) :
    fvarForwardedToErasedParameter program tracked
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))) = false := by
  unfold fvarForwardedToErasedParameter
  rw [fvarForwardedToErasedParameterAux, producer, letValueForwardsToErasedParameterAux,
    namedArgsForwardToErasedParameterAux_of_return program
      (erasedParameterTraversalFuel program) [] tracked targetFound targetBody nonSink,
    Bool.false_or, fvarForwardedToErasedParameterAux_rcPrefix,
    fvarForwardedToErasedParameterAux, call, letValueForwardsToErasedParameterAux_fvar,
    fvarForwardedToErasedParameterAux]
  rfl

/-- No parameter of a PAP + RC + variable-call + return entry targeting a
return-only declaration with non-sink captured parameter types is classified as
`erasedOnlyParameter`. -/
theorem erasedOnlyParameter_pap_rc_apply_return
    {program : Fir.LeanIR.ImpureProgram} {entry target : LCNF.Decl .impure}
    {pap decl : LCNF.LetDecl .impure} {fixed args : Array (LCNF.Arg .impure)}
    {steps : List (Bool × Nat)} {id : FVarId}
    (entryBody : entry.value =
      .code (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (producer : pap.value = .pap target.name fixed)
    (targetFound : program.findDecl? target.name = some target)
    (targetBody : target.value = .code (.return id))
    (call : decl.value = .fvar pap.fvarId args)
    (nonSink : ∀ p ∈ (target.params.extract 0 fixed.size).toList,
      erasedParameterSinkType p.type = false)
    (param : LCNF.Param .impure) :
    erasedOnlyParameter program entry param = false := by
  have hNotForwarded :=
    fvarForwardedToErasedParameter_pap_rc_apply_return
      (steps := steps) producer targetFound targetBody call nonSink param.fvarId
  simp [erasedOnlyParameter, entryBody, hNotForwarded]

/-- Specialization of `erasedOnlyParameter_pap_rc_apply_return` when every
parameter of `target` has canonical type `LCNF.ImpureType.tobject`. -/
theorem erasedOnlyParameter_pap_rc_apply_return_of_tobject
    {program : Fir.LeanIR.ImpureProgram} {entry target : LCNF.Decl .impure}
    {pap decl : LCNF.LetDecl .impure} {fixed args : Array (LCNF.Arg .impure)}
    {steps : List (Bool × Nat)} {id : FVarId}
    (entryBody : entry.value =
      .code (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (producer : pap.value = .pap target.name fixed)
    (targetFound : program.findDecl? target.name = some target)
    (targetBody : target.value = .code (.return id))
    (call : decl.value = .fvar pap.fvarId args)
    (targetTobject : ∀ p ∈ target.params.toList, p.type = LCNF.ImpureType.tobject)
    (param : LCNF.Param .impure) :
    erasedOnlyParameter program entry param = false := by
  apply erasedOnlyParameter_pap_rc_apply_return entryBody producer targetFound targetBody call
  intro p hp
  rw [targetTobject p (mem_toList_of_mem_extract_toList hp)]
  exact erasedParameterSinkType_tobject

/-- Every direct entry parameter keeps its ABI kind when the target
parameters all have canonical type `LCNF.ImpureType.tobject`. -/
theorem declarationParamKind?_pap_rc_apply_return_of_tobject
    {program : Fir.LeanIR.ImpureProgram} {entry target : LCNF.Decl .impure}
    {pap decl : LCNF.LetDecl .impure} {fixed args : Array (LCNF.Arg .impure)}
    {steps : List (Bool × Nat)} {id : FVarId}
    {param : LCNF.Param .impure} {kind : AbiKind}
    (entryBody : entry.value =
      .code (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (producer : pap.value = .pap target.name fixed)
    (targetFound : program.findDecl? target.name = some target)
    (targetBody : target.value = .code (.return id))
    (call : decl.value = .fvar pap.fvarId args)
    (targetTobject : ∀ p ∈ target.params.toList, p.type = LCNF.ImpureType.tobject)
    (direct : abiKind? param.type = .ok (some kind)) :
    declarationParamKind? program entry param = some kind := by
  have hNotErased :=
    erasedOnlyParameter_pap_rc_apply_return_of_tobject
      entryBody producer targetFound targetBody call targetTobject param
  simp [declarationParamKind?, direct, hNotErased]


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

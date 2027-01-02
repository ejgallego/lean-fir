module

public import FirTalos.Binary.RuntimeDecrementAdapt.ReleaseValidation
public import FirTalos.HostedValidate.StackLaws
public import FirTalos.Binary.RoutedOperationSet
import all FirTalos.Binary.RuntimeDecrementAdapt.ReleaseValidation

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.RuntimeDecrementAdapt

open Fir.Wasm (Function Instruction Module RuntimeOp CallTarget)
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrements)
open FirTalos.HostedValidate
open FirTalos.Linker (targets targetsOne)
open FirTalos.RoutedOps (mem_collectRuntimeOps)
open FirTalos.Linking (RuntimeOnly)

open private specialize_callSignature_decl specialize_callSignature_runtime specialize_globalKinds
  from FirTalos.Binary.RuntimeDecrementAdapt.ReleaseValidation

private theorem physSig?_congr_called
    {m : Module} {fn : Function} {inst : Instruction} {ins outs : List Wasm.ValueType}
    (hGlob : (specializeCheckedDecrements m).globalKinds = m.globalKinds)
    (hCall : ∀ t sig, inst = .call t → m.callSignature? t = some sig →
      (specializeCheckedDecrements m).callSignature? t = some sig)
    (hSig : physSig? m fn inst = some (ins, outs)) :
    physSig? (specializeCheckedDecrements m) fn inst = some (ins, outs) := by
  cases inst
  case localGet x | localGetObject x | localSet x =>
    simpa [physSig?] using hSig
  case globalGet idx k | globalSet idx k =>
    simpa [physSig?, hGlob] using hSig
  case call t =>
    simp only [physSig?] at hSig ⊢
    obtain ⟨sig, hS, hEq⟩ := Option.map_eq_some_iff.mp hSig
    rw [hCall t sig rfl hS]
    simp [hEq]
  all_goals (simp only [physSig?] at hSig ⊢; exact hSig)

private theorem strictFlow_specialize_of_targets
    {m : Module} (rt : RuntimeOnly m)
    {fn : Function} {ls : LabelContext} {stk out : List Wasm.ValueType}
    {code : List Instruction}
    (hFlow : StrictFlow m fn ls stk code out)
    (hOps : ∀ op, CallTarget.runtime op ∈ targets code →
      op ∈ (specializeCheckedDecrements m).runtimeOperations) :
    StrictFlow (specializeCheckedDecrements m) fn ls stk code out := by
  induction hFlow with
  | nil => exact .nil
  | @flat ls inst rest pre ins outs out hSig hRest ih =>
      have hOpsTail : ∀ op, CallTarget.runtime op ∈ targets rest →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, hmem]
      have hCall : ∀ t sig, inst = .call t → m.callSignature? t = some sig →
          (specializeCheckedDecrements m).callSignature? t = some sig := by
        intro t sig hInst hS
        cases inst with
        | call _ =>
            cases hInst
            cases t with
            | declaration n =>
                rw [specialize_callSignature_decl rt n]
                exact hS
            | runtime op =>
                have hOpMem : op ∈ (specializeCheckedDecrements m).runtimeOperations := by
                  apply hOps op
                  simp [targets, targetsOne]
                rw [specialize_callSignature_runtime rt hOpMem]
                have hSigEq : sig = op.signature := by
                  unfold Module.callSignature? at hS
                  by_cases hAny : m.imports.any (·.key == .runtime op) = true
                  · simp [hAny] at hS
                    exact hS.symm
                  · simp [hAny] at hS
                rw [hSigEq]
        | _ => cases hInst
      exact .flat (physSig?_congr_called (specialize_globalKinds rt) hCall hSig) (ih hOpsTail)
  | @block ls lbl body rest stk out hBody hRest ihBody ihRest =>
      have hOpsBody : ∀ op, CallTarget.runtime op ∈ targets body →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, targetsOne, hmem]
      have hOpsRest : ∀ op, CallTarget.runtime op ∈ targets rest →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, targetsOne, hmem]
      exact .block (ihBody hOpsBody) (ihRest hOpsRest)
  | @loop ls lbl body rest stk out hBody hRest ihBody ihRest =>
      have hOpsBody : ∀ op, CallTarget.runtime op ∈ targets body →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, targetsOne, hmem]
      have hOpsRest : ∀ op, CallTarget.runtime op ∈ targets rest →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, targetsOne, hmem]
      exact .loop (ihBody hOpsBody) (ihRest hOpsRest)
  | @ifElse ls thn els rest pre out hThen hElse hRest ihThen ihElse ihRest =>
      have hOpsThen : ∀ op, CallTarget.runtime op ∈ targets thn →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, targetsOne, hmem]
      have hOpsElse : ∀ op, CallTarget.runtime op ∈ targets els →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, targetsOne, hmem]
      have hOpsRest : ∀ op, CallTarget.runtime op ∈ targets rest →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, targetsOne, hmem]
      exact .ifElse (ihThen hOpsThen) (ihElse hOpsElse) (ihRest hOpsRest)
  | @br ls lbl rest stk out hLbl hRest ih =>
      have hOpsRest : ∀ op, CallTarget.runtime op ∈ targets rest →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, targetsOne, hmem]
      exact .br hLbl (ih hOpsRest)
  | @ret ls rest pre out hRest ih =>
      have hOpsRest : ∀ op, CallTarget.runtime op ∈ targets rest →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, targetsOne, hmem]
      exact .ret (ih hOpsRest)
  | @unreachable ls rest stk out hRest ih =>
      have hOpsRest : ∀ op, CallTarget.runtime op ∈ targets rest →
          op ∈ (specializeCheckedDecrements m).runtimeOperations := by
        intro op hmem
        apply hOps op
        simp [targets, targetsOne, hmem]
      exact .unreachable (ih hOpsRest)

/-- Transport a strict stack proof across checked-decrement specialization when the specialized
runtime table covers every runtime call actually present in the proof's code. -/
theorem transport_specialized_code
    {m : Module} (rt : RuntimeOnly m)
    {fn : Function} {ls : LabelContext} {stk out : List Wasm.ValueType}
    {code : List Instruction}
    (flow : StrictFlow m fn ls stk code out)
    (covered : ∀ op, CallTarget.runtime op ∈ targets code →
      op ∈ (specializeCheckedDecrements m).runtimeOperations) :
    StrictFlow (specializeCheckedDecrements m) fn ls stk code out :=
  strictFlow_specialize_of_targets rt flow covered

/-- A strict-flow proof for a specialized function uses only the runtime operations
recomputed from the specialized bodies. -/
theorem transport_specialized
    {m : Module} (rt : RuntimeOnly m) {f : Function}
    (mem : f ∈ (specializeCheckedDecrements m).functions)
    (flow : StrictFlow m f [] [] f.body []) :
    StrictFlow (specializeCheckedDecrements m) f [] [] f.body [] := by
  apply transport_specialized_code rt flow
  intro op hCall
  have hCollected : op ∈ Fir.Wasm.collectRuntimeOps (specializeCheckedDecrements m).functions :=
    (mem_collectRuntimeOps).2 ⟨f, mem, hCall⟩
  simpa [specializeCheckedDecrements] using hCollected

end FirTalos.Binary.RuntimeDecrementAdapt

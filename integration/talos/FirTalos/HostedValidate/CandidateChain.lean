module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedValidate.StackLaws
import all FirTalos.HostedValidate.StackLaws
import all FirTalos.HostedEntry

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private bind_success from FirTalos.HostedEntry
open private checkInstructions_append_inv from FirTalos.HostedValidate.StackLaws

/-- A checked candidate chain has an empty-stack strict flow whenever each
matcher and both arms have their local stack behavior. -/
theorem strictFlow_compileClosureCandidateChainFrom
    {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {final : List Fir.Wasm.Instruction}
    {cands : List (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction)}
    (hFinal : ∀ ls', StrictFlow raw fn ls' [] final [])
    (hAll : ∀ cand ∈ cands, ∀ (ls' : LabelContext) (ts' : List LabelTarget)
      (s1' s2' : Option OperandStack) (fl1 fl2 : Flow),
        checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s1' cand.1 = .ok fl1 →
        checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s2' cand.2 = .ok fl2 →
        StrictFlow raw fn ls' [] cand.1 [.i32] ∧
        StrictFlow raw fn (none :: ls') [] cand.2 [])
    {ts : List LabelTarget} {s : Option OperandStack} {flow : Flow}
    (hChk : checkInstructions { validationContext raw.checkIndex raw fn with labels := ts } s
      (compileClosureCandidateChainFrom final cands) = .ok flow) :
    StrictFlow raw fn ls [] (compileClosureCandidateChainFrom final cands) [] := by
  have hChain : ∀ (cs : List (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction)),
      (∀ cand ∈ cs, ∀ (ls' : LabelContext) (ts' : List LabelTarget)
        (s1' s2' : Option OperandStack) (fl1 fl2 : Flow),
          checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s1' cand.1 = .ok fl1 →
          checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s2' cand.2 = .ok fl2 →
          StrictFlow raw fn ls' [] cand.1 [.i32] ∧
          StrictFlow raw fn (none :: ls') [] cand.2 []) →
      ∀ (ls' : LabelContext) (ts' : List LabelTarget) (s' : Option OperandStack) (fl : Flow),
        checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s'
          (compileClosureCandidateChainFrom final cs) = .ok fl →
        StrictFlow raw fn ls' [] (compileClosureCandidateChainFrom final cs) [] := by
    intro cs
    induction cs with
    | nil =>
        intro _ ls' _ _ _ _
        exact hFinal ls'
    | cons c rest ih =>
        intro hall ls' ts' s' fl hC
        simp only [compileClosureCandidateChainFrom, List.foldr_cons] at hC ⊢
        obtain ⟨f1, f2, hC1, hC2⟩ := checkInstructions_append_inv hC
        rw [checkInstructions_cons] at hC2
        obtain ⟨_, hIfChk, _⟩ := bind_success hC2
        simp only [checkInstruction] at hIfChk
        obtain ⟨argStk, _, hIf1⟩ := bind_success hIfChk
        obtain ⟨fT, hCT, hIf2⟩ := bind_success hIf1
        obtain ⟨fE, hCE, _⟩ := bind_success hIf2
        have ⟨hM, hB⟩ := hall c (List.mem_cons_self ..) ls' ts' s' argStk f1 fT hC1 hCT
        have hRest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          (none :: ls') ts' argStk fE hCE
        exact hM.append (.ifElse (pre := []) hB hRest .nil)
  exact hChain cands hAll ls ts s flow hChk


theorem strictFlow_compileClosureCandidateChain
    {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {cands : List (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction)}
    (hAll : ∀ cand ∈ cands, ∀ (ls' : LabelContext) (ts' : List LabelTarget)
      (s1' s2' : Option OperandStack) (fl1 fl2 : Flow),
        checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s1' cand.1 = .ok fl1 →
        checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s2' cand.2 = .ok fl2 →
        StrictFlow raw fn ls' [] cand.1 [.i32] ∧
        StrictFlow raw fn (none :: ls') [] cand.2 [])
    {ls : LabelContext} {ts : List LabelTarget} {s : Option OperandStack} {flow : Flow}
    (hChk : checkInstructions { validationContext raw.checkIndex raw fn with labels := ts } s
      (compileClosureCandidateChain cands) = .ok flow) :
    StrictFlow raw fn ls [] (compileClosureCandidateChain cands) [] := by
  have hFinal : ∀ ls', StrictFlow raw fn ls' [] [.unreachable] [] := fun _ => .unreachable .nil
  have hFrom := strictFlow_compileClosureCandidateChainFrom (ls := ls) (final := [.unreachable]) hFinal hAll hChk
  rw [compileClosureCandidateChain_eq]
  exact hFrom

end FirTalos.HostedValidate

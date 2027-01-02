module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedValidate.Arguments
public import FirTalos.HostedValidate.ApplyArguments
public import FirTalos.HostedValidate.ApplyCandidate
public import FirTalos.HostedValidate.ApplySignature
public import FirTalos.HostedValidate.ApplySuffix
import all FirTalos.HostedValidate.StackLaws

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private checkInstructions_append_inv from FirTalos.HostedValidate.StackLaws

/-- Validate each generated apply function, including erased returns and calls that
consume only a prefix of the supplied arguments. -/
theorem strictFlow_applyFunction {mod : Spec.Module} {raw : Fir.Wasm.Module} {n : Nat}
    (checked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lower mod.program = .ok raw)
    (hVal : Fir.Wasm.validateModule raw = .ok ())
    (hPos : 0 < n)
    (mem : applyFunction mod.program mod.program.decls n ∈ raw.functions.toList)
    (fresh : ∀ d ∈ mod.program.decls,
      d.name ≠ (applyFunction mod.program mod.program.decls n).name) :
    StrictFlow raw (applyFunction mod.program mod.program.decls n) [] []
      (applyFunction mod.program mod.program.decls n).body [] := by
  let fn := applyFunction mod.program mod.program.decls n
  have fnValid : Fir.Wasm.validateFunction raw fn = .ok () :=
    Fir.Wasm.validateFunction_ok_of_validateModule raw fn hVal mem
  obtain ⟨flow, hBodyChecked⟩ := Fir.Wasm.checkInstructions_ok_of_validateFunction raw fn fnValid
  have bodyEq : fn.body = compileClosureCandidateChain
        (applyCandidates mod.program mod.program.decls n) ++
      [.localGet applyResultId, .ret] := by rfl
  rw [bodyEq] at hBodyChecked
  obtain ⟨chainFlow, tailFlow, hChainChecked, hTailChecked⟩ :=
    checkInstructions_append_inv hBodyChecked
  have hWF : mod.WF .bits32 := Spec.checkModule_sound checked
  have hRows : ∀ cand ∈ applyCandidates mod.program mod.program.decls n,
      ∀ (ls' : LabelContext) (ts' : List LabelTarget)
        (s1' s2' : Option OperandStack) (fl1 fl2 : Flow),
        checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' }
          s1' cand.1 = .ok fl1 →
        checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' }
          s2' cand.2 = .ok fl2 →
        StrictFlow raw fn ls' [] cand.1 [.i32] ∧
          StrictFlow raw fn (none :: ls') [] cand.2 [] := by
    intro cand candMem ls' ts' s1' s2' fl1 fl2 hC1 hC2
    obtain ⟨target, targetMem, candMem⟩ := List.mem_flatMap.mp candMem
    cases hPK : declarationParameterKinds? mod.program target with
    | none => simp [hPK] at candMem
    | some paramKinds =>
      simp only [hPK] at candMem
      obtain ⟨fixed, fixedMem, hAt⟩ := List.mem_filterMap.mp candMem
      have fixedLt : fixed < paramKinds.size := List.mem_range.mp fixedMem
      let taken := min n (paramKinds.size - fixed)
      have fixedTaken : fixed + taken ≤ paramKinds.size := by unfold taken; omega
      have takenPos : 0 < taken := by unfold taken; omega
      unfold applyCandidateAt at hAt
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hAt
      obtain ⟨⟨code, kinds⟩, hArgs, hAt⟩ := hAt
      dsimp only at hAt
      have argBound : (paramKinds.extract fixed (fixed + taken)).size ≤ n := by
        rw [Array.size_extract]
        unfold taken
        omega
      have argFlow := strictFlow_applyArguments (program := mod.program)
        (targets := mod.program.decls) (n := n) (raw := raw) hArgs argBound
      have closureLoc : ∃ kc, findLocalKind? (fn.params.toList ++ fn.locals.toList)
          applyClosureId = some kc ∧ abiKind kc = .i32 :=
        ⟨.tobject, applyClosureLocalKind, rfl⟩
      have resultLoc : findLocalKind? (fn.params.toList ++ fn.locals.toList)
          applyResultId = some .tobject := applyResultLocalKind
      -- All three cases reuse the ordinary closure row, then run their own suffix.
      have baseFlow : ∀ {dest : FVarId} {kind : AbiKind}
          {row : List Fir.Wasm.Instruction × List Fir.Wasm.Instruction}
          {suffix : List Fir.Wasm.Instruction},
          findLocalKind? (fn.params.toList ++ fn.locals.toList) dest = some kind →
          compileClosureCandidateAt dest applyClosureId kind code kinds target paramKinds fixed =
            some row →
          cand = (row.1, row.2 ++ suffix) →
          StrictFlow raw fn (none :: ls') [] suffix [] →
          StrictFlow raw fn ls' [] cand.1 [.i32] ∧
            StrictFlow raw fn (none :: ls') [] cand.2 [] := by
        intro dest kind row suffix loc rowAt eq extra
        rw [eq] at hC1 hC2 ⊢
        obtain ⟨_, _, chk, _⟩ := checkInstructions_append_inv (p := row.2) (q := suffix) hC2
        have h := strictFlow_compileClosureCandidate
          (ctx := {program := mod.program, localKinds := []}) (fn := fn) (ls := ls')
          (ts := ts') hWF hLower hVal rfl loc rfl closureLoc argFlow targetMem
          (applyCandidate_mem hPK hArgs fixedTaken takenPos rowAt) hC1 chk
        exact ⟨h.1, h.2.append extra⟩
      have excess : taken < n → StrictFlow raw fn (none :: ls') [] (applyExcess n taken) [] := fun more =>
        strictFlow_applySuffix (fn := fn) (prog := mod.program) rfl
          (apply_call_phys hLower hVal (generated_of_le (k := n - taken) hLower mem fresh (by omega) (by omega)))
          more ls'
      split at hAt
      · obtain ⟨row, rowAt, eq⟩ := Option.bind_eq_some_iff.mp hAt
        have zero : StrictFlow raw fn (none :: ls') [] [.i32Const .tobject 0, .localSet applyResultId] [] :=
          .flat (pre := []) (ins := []) (outs := [.i32]) (by rfl)
            (.flat (pre := []) (ins := [.i32]) (outs := []) (by simp [physSig?, resultLoc]; rfl) .nil)
        split at eq
        · rename_i more
          refine baseFlow applyErasedLocalKind rowAt ?_ (zero.append (excess more))
          simpa only [List.append_assoc] using (Option.some.inj eq).symm
        · exact baseFlow applyErasedLocalKind rowAt (Option.some.inj eq).symm zero
      · obtain ⟨row, rowAt, eq⟩ := Option.bind_eq_some_iff.mp hAt
        split at eq
        · rename_i more
          exact baseFlow resultLoc rowAt (Option.some.inj eq).symm (excess more)
        · refine baseFlow (suffix := []) resultLoc rowAt ?_ (.nil)
          simpa only [List.append_nil] using (Option.some.inj eq).symm

  have chain := strictFlow_compileClosureCandidateChain (ls := []) (ts := []) hRows hChainChecked
  have resultLocal : findLocalKind? (fn.params.toList ++ fn.locals.toList) applyResultId =
      some .tobject := by
    exact applyResultLocalKind
  have getResult : StrictFlow raw fn [] [] [.localGet applyResultId] [.i32] :=
    StrictFlow.singleton_flat (pre := []) (ins := []) (outs := [.i32]) (by simp [physSig?, resultLocal]; rfl)
  exact chain.append (getResult.append (StrictFlow.ret (pre := []) .nil))

end FirTalos.HostedValidate

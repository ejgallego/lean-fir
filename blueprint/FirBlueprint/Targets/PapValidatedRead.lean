import FirTalos.ConcreteCompilerCorrectness
import FirTalos.Correctness.Exports

/-!
# Local reads and writes in validated functions

Talos checks every instruction, including those under labels. Recover the
check on a particular instruction from successful validation. In particular
a lowered dispatch which ends in a local read needs no separate premise
about the size of the receiver frame.
-/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
open Wasm

private theorem tailOk {α β : Type} [Subsingleton α] {a : Except String α}
    {b : α → Except String β} {x : β} (ok : (a >>= b) = .ok x) (u : α) : b u = .ok x := by
  cases a with
  | error => contradiction
  | ok w => cases Subsingleton.elim u w; exact ok

private theorem headOk {α β : Type} [Subsingleton α] {a : Except String α}
    {b : α → Except String β} {x : β} (ok : (a >>= b) = .ok x) (u : α) : a = .ok u := by
  cases a with
  | error => contradiction
  | ok w => cases Subsingleton.elim u w; rfl

private theorem forInOk {α : Type} {check : α → PUnit → Except String (ForInStep PUnit)}
    {xs : List α} {x : α} (ok : forIn xs PUnit.unit check = .ok PUnit.unit) (mem : x ∈ xs)
    (continues : ∀ y, check y PUnit.unit ≠ .ok (.done PUnit.unit)) :
    check x PUnit.unit = .ok (.yield PUnit.unit) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.forIn_cons] at ok
    cases h : check y PUnit.unit with
    | error => rw [h] at ok; contradiction
    | ok step =>
      cases step with
      | done u => exact False.elim (continues y h)
      | yield u =>
        rw [h] at ok
        rcases List.mem_cons.mp mem with rfl | tail
        · exact h
        · exact ih ok tail

/-- A member of a validated function body passed the local reference check. -/
private theorem validLocal {m : Wasm.Module} {f : Wasm.Function} {i : Instruction}
    (valid : m.validate = .ok ()) (mem : f ∈ m.funcs) (hit : i ∈ f.body.allInstrs) :
    i.checkLocalRefs (f.params.length + f.locals.length) = .ok () := by
  unfold Wasm.Module.validate at valid
  replace valid := tailOk (tailOk valid ()) PUnit.unit
  split at valid <;> split at valid <;> try contradiction
  -- Skip the checks before the instruction loop. Memory can be absent.
  all_goals
    repeat' (fail_if_success (have _ := forInOk (headOk valid PUnit.unit) mem)
             replace valid := tailOk valid PUnit.unit)
    have fn := forInOk (headOk valid PUnit.unit) mem
      (by intro y no; have bad := tailOk no PUnit.unit; cases bad)
    have op := forInOk (headOk fn PUnit.unit) hit (by
      intro y done
      -- The loop can fail but never breaks, including on GC instructions.
      repeat' replace done := tailOk done ()
      repeat' first | cases done | split at done | simp only [Pure.pure, Except.pure, Bind.bind, Except.bind] at done)
    repeat' first | exact headOk op () | replace op := tailOk op ()

open Lean Fir.Wasm FirTalos FirTalos.Correctness FirTalos.Concrete

/-- Validation checks both reads and writes in a real adapted function.
Membership in the top-level program suffices for either bound. -/
theorem adapted_local_in_bounds {sm : Fir.Wasm.Module} {m : AdaptedModule}
    {f : Wasm.Function} {index i : Nat} {op : Wasm.Instruction}
    (ok : adapt sm = .ok m) (member : m.wasmModule.funcs[index]? = some f)
    (top : op ∈ f.body) (localOp : op = .localGet i ∨ op = .localSet i) :
    i < f.numParams + f.locals.length := by
  have all : op ∈ f.body.allInstrs := by
    rw [Wasm.Program.allInstrs, List.mem_flatMap]
    exact ⟨⟨_, top⟩, List.mem_attach _ _, .head _⟩
  exact Wasm.Instruction.checkLocalRefs_ok _ _ _ localOp
    (validLocal (adapt_target_valid ok) (List.mem_of_getElem? member) all)

/-- A symbolic local read at the end of an adapted sequence has a valid
slot in the function containing that sequence. The symbolic function
used to resolve the read need not itself be the containing function. -/
theorem adapted_read_in_bounds {sm : Fir.Wasm.Module} {m : AdaptedModule} {f : Wasm.Function}
    {sf : Fir.Wasm.Function} {head body tail : Wasm.Program}
    {labels : LabelContext} {xs : List Fir.Wasm.Instruction} {x : FVarId} {index ri : Nat}
    (ok : adapt sm = .ok m) (member : m.wasmModule.funcs[index]? = some f)
    (entry : f.body = head ++ (body ++ tail))
    (code : instructions sm sf labels (xs ++ [.localGet x]) = .ok body)
    (idx : findFVar? (functionBindings sf) x = some ri) :
    ri < f.numParams + f.locals.length := by
  obtain ⟨pre, post, _, get, rfl⟩ := instructions_append_eq_ok code
  change findFVar? (sf.params.toList ++ sf.locals.toList) x = some ri at idx
  simp [instructions, instruction, idx] at get
  cases Except.ok.inj get
  have top : Wasm.Instruction.localGet ri ∈ f.body := by simp [entry]
  exact adapted_local_in_bounds ok member top (.inl rfl)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

module

public import FirTalos.HostedScalarModule
public import Fir.Wasm.ValidateLaws
public import Fir.Wasm.RuntimeOpLaws
import all FirTalos.HostedScalarModule
import all Fir.Wasm.Validate

/-!
# Total translation of symbolically checked functions

The symbolic checker resolves names through precomputed indices. The
Talos adapter searches the original ordered tables. We only need the
existence of a row here, irrespective of the order of name resolution.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Fir.Wasm
open Fir.Wasm (insertDeclarationCall)

private theorem foldOrigin {α β : Type} {step : β → α → β} {property : β → Prop}
    {hit : α → Prop} {rows : Array α} {initial : β}
    (one : ∀ s row, property (step s row) → property s ∨ hit row)
    (present : property (rows.foldl step initial)) :
    property initial ∨ ∃ row ∈ rows, hit row := by
  rw [← Array.foldl_toList] at present
  simp only [← Array.mem_toList_iff]
  generalize rows.toList = allRows at present ⊢
  induction allRows generalizing initial with
  | nil => exact Or.inl present
  | cons x xs ih =>
    rw [List.foldl_cons] at present
    rcases ih present with prev | ⟨row,member,h⟩
    · rcases one initial x prev with prev | h
      · exact Or.inl prev
      · exact Or.inr ⟨x, by simp, h⟩
    · exact Or.inr ⟨row, List.mem_cons_of_mem x member, h⟩

private theorem findFVar_of_name {xs : List (FVarId × AbiKind)} {x : FVarId}
    (present : ∃ row ∈ xs, row.1.name = x.name) :
    ∃ n, findFVar? xs x = some n := by
  induction xs with
  | nil => simp at present
  | cons row rest ih =>
    by_cases h : row.1.name = x.name
    · exact ⟨0, by simp [findFVar?, h]⟩
    · obtain ⟨r, m, eq⟩ := present
      rcases List.mem_cons.mp m with rfl | mem
      · contradiction
      obtain ⟨n, found⟩ := ih ⟨r, mem, eq⟩
      exact ⟨n + 1, by simp [findFVar?, h, found]⟩

private theorem local_present {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {x : FVarId} {k : AbiKind}
    (found : (validationContext m.checkIndex m fn).localKind? x = some k) :
    ∃ n, findFVar? (fn.params.toList ++ fn.locals.toList) x = some n := by
  apply findFVar_of_name
  rw [← Array.toList_append]
  simp only [Array.mem_toList_iff]
  simp only [validationContext, CheckContext.localKind?] at found
  rcases foldOrigin (property := fun index : Std.HashMap Name AbiKind => index.get? x.name = some k)
      (hit := fun row : FVarId × AbiKind => row.1.name = x.name)
      (step := fun index row => index.insert row.1.name row.2)
      (by
        intro index row present
        by_cases same : row.1.name = x.name
        · exact Or.inr same
        · exact Or.inl (by simpa [same, Ne.symm same, Std.HashMap.getElem?_insert] using present))
      (rows := fn.params ++ fn.locals) found with absent | done
  · simp at absent
  · exact done

private theorem index_of_row {α : Type} {rows : Array α} {pred : α → Bool}
    {x : α} (member : x ∈ rows) (ok : pred x) :
    ∃ n, rows.findIdx? pred = some n := by
  have : (rows.findIdx? pred).isSome := by
    rw [Array.findIdx?_isSome]
    obtain ⟨i, bound, rfl⟩ := Array.mem_iff_getElem.mp member
    exact Array.any_eq_true.mpr ⟨i, bound, ok⟩
  exact Option.isSome_iff_exists.mp this

private theorem inserted_name {s : Std.HashMap Name Signature} {x y : Name}
    {value result : Signature}
    (found : (insertDeclarationCall s y value).get? x = some result) :
    s.get? x = some result ∨ y = x := by
  by_cases h : y = x
  · exact Or.inr h
  left
  unfold insertDeclarationCall at found
  split at found
  · exact found
  · simpa [h, Ne.symm h, Std.HashMap.getElem?_insert] using found

private theorem call_present {m : Fir.Wasm.Module} {key : CallTarget} {sig : Signature}
    (found : m.checkIndex.callSignature? key = some sig) :
    ∃ i, callIndex? m key = some i := by
  cases key with
  | runtime op =>
    simp only [CheckIndex.callSignature?] at found
    split at found
    case isFalse => contradiction
    next visible =>
      simp only [Module.checkIndex] at visible
      rcases foldOrigin
          (property := fun s : Std.HashSet RuntimeOp => s.contains op = true)
          (hit := fun r : Fir.Wasm.Import => r.operation? = some op)
          (step := fun s r => match r.operation? with
            | some v => s.insert v
            | none => s)
          (by
            intro s r known
            cases h : r.operation? with
            | none => exact .inl (by simpa [h] using known)
            | some v =>
              by_cases eq : v = op
              · exact .inr (by simp [eq])
              · exact .inl (by simpa [h, eq, Ne.symm eq, Std.HashSet.contains_insert] using known))
          (rows := m.imports) visible with empty | ⟨row, mem, is⟩
      · simp at empty
      · exact index_of_row (pred := fun r => r.operation? == some op) mem (by simp [is])
  | declaration x =>
    simp only [CheckIndex.callSignature?, Module.checkIndex] at found
    rcases foldOrigin (property := fun s : Std.HashMap Name Signature => s.get? x = some sig)
        (hit := fun f : Fir.Wasm.Function => f.name = x)
        (step := fun s f => insertDeclarationCall s f.name f.signature)
        (fun _ _ h => inserted_name h) (rows := m.functions) found with fromImports | localRow
    · rcases foldOrigin
          (property := fun s : Std.HashMap Name Signature => s.get? x = some sig)
          (hit := fun r : Fir.Wasm.Import => r.declaration? = some x)
          (step := fun s r => match r.declaration? with
            | some y => insertDeclarationCall s y r.signature
            | none => s)
          (by
            intro s r known
            cases h : r.declaration? with
            | none => exact .inl (by simpa [h] using known)
            | some y =>
              simp only [h] at known
              rcases inserted_name known with earlier | eq
              · exact .inl earlier
              · exact .inr (by simp [eq]))
          (rows := m.imports) fromImports with empty | ⟨row, mem, is⟩
      · simp at empty
      · obtain ⟨i, idx⟩ := index_of_row (pred := fun r => r.declaration? == some x) mem
          (by simp [is])
        exact ⟨i, by simp [callIndex?, findImportTarget?, idx]⟩
    · obtain ⟨row, mem, is⟩ := localRow
      obtain ⟨i, idx⟩ := index_of_row (pred := fun f => f.name == x) mem (by simp [is])
      cases imp : findImportTarget? m (.declaration x) with
      | some j => exact ⟨j, by simp [callIndex?, imp]⟩
      | none => exact ⟨m.imports.size + i, by simp [callIndex?, imp, findFunctionTarget?, idx]⟩

private def coversLabels (ts : List LabelTarget) (ls : LabelContext) : Prop :=
  ∀ x : FVarId, ∀ t, ts.find? (·.fvarId.name == x.name) = some t →
    ∃ n, findLabel? ls x = some n

private theorem coversLabels.enter {ts : List LabelTarget} {ls : LabelContext}
    (prior : coversLabels ts ls) (t : LabelTarget) :
    coversLabels (t :: ts) (some t.fvarId :: ls) := by
  intro x r found
  by_cases h : t.fvarId.name = x.name
  · exact ⟨0, by simp [findLabel?, h]⟩
  · have different : (t.fvarId.name == x.name) = false := by simp [h]
    obtain ⟨i, older⟩ := prior x r (by simpa [List.find?, different] using found)
    exact ⟨i + 1, by simp [findLabel?, h, older]⟩

private theorem coversLabels.conditional {ts : List LabelTarget} {ls : LabelContext}
    (prior : coversLabels ts ls) : coversLabels ts (none :: ls) := by
  intro x r found
  obtain ⟨i, older⟩ := prior x r found
  exact ⟨i + 1, by simp [findLabel?, older]⟩

theorem boundOk {α β ε : Type} {a : Except ε α} {f : α → Except ε β} {b : β}
    (success : (a >>= f) = .ok b) :
    ∃ x, a = .ok x ∧ f x = .ok b := by
  cases a with
  | error _ => contradiction
  | ok x => exact ⟨x, rfl, success⟩

private abbrev checker (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function) (ts : List LabelTarget) :=
  { validationContext m.checkIndex m fn with labels := ts }

set_option maxHeartbeats 1000000 in
private theorem translate_checked {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ts : List LabelTarget} {ls : LabelContext}
    {stk : Option OperandStack} {flow : Flow} {body : List Fir.Wasm.Instruction}
    (labels : coversLabels ts ls)
    (checked : checkInstructions (checker m fn ts) stk body = .ok flow) :
    ∃ target, instructions m fn ls body = .ok target := by
  cases hBody : body with
  | nil => exact ⟨[], by rw [instructions]; rfl⟩
  | cons inst rest =>
    rw [hBody, checkInstructions_cons] at checked
    obtain ⟨first, one, next⟩ := boundOk checked
    obtain ⟨last, tail, _⟩ := boundOk next
    obtain ⟨targetRest, done⟩ := translate_checked labels tail
    suffices ∃ emitted, instruction m fn ls inst = .ok emitted by
      obtain ⟨emitted, ok⟩ := this
      refine ⟨emitted :: targetRest, ?_⟩
      rw [instructions, ok, done]
      rfl
    generalize hInst : inst = tag at one ⊢
    cases tag
    case localGet x | localGetObject x | localSet x =>
      cases found : (checker m fn ts).localKind? x with
      | none => simp [checkInstruction, found] at one
      | some k =>
        obtain ⟨i, actual⟩ := local_present (m := m) (fn := fn) found
        simp [instruction, actual, pure, Except.pure]
    case call key =>
      cases found : (checker m fn ts).callSignature? key with
      | none => simp [checkInstruction, found] at one
      | some sig =>
        obtain ⟨i, actual⟩ := call_present (m := m) (key := key) found
        simp [instruction, actual, pure, Except.pure]
    case br x =>
      cases found : (checker m fn ts).findLabel? x with
      | none => simp [checkInstruction, found] at one
      | some t =>
        obtain ⟨i, actual⟩ := labels x t found
        simp [instruction, actual, pure, Except.pure]
    case block x code | loop x code =>
      rw [checkInstruction] at one
      obtain ⟨inner, validated, _⟩ := boundOk one
      obtain ⟨adapted, ok⟩ := translate_checked (m := m) (fn := fn) (body := code)
        (labels.enter ⟨x,stk⟩) validated
      simp [instruction, ok, bind, Except.bind, pure, Except.pure]
    case ifElse yes no =>
      rw [checkInstruction] at one
      obtain ⟨arg, _, next⟩ := boundOk one
      obtain ⟨_, hYes, more⟩ := boundOk next
      obtain ⟨_, hNo, _⟩ := boundOk more
      obtain ⟨_, yesOk⟩ := translate_checked labels.conditional hYes
      obtain ⟨_, noOk⟩ := translate_checked labels.conditional hNo
      simp [instruction, yesOk, noOk, bind, Except.bind, pure, Except.pure]
    all_goals rw [instruction]; exact ⟨_, rfl⟩
termination_by sizeOf body
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals omega

/-- The adapter resolves every local, branch depth and call index of every
symbolically validated function, even in unreachable code. -/
theorem function_of_checked {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (checked : validateFunction m fn = .ok ()) :
    ∃ f, function m fn = .ok f := by
  obtain ⟨flow, ok⟩ := checkInstructions_ok_of_validateFunction m fn checked
  have empty : coversLabels [] [] := by intro x t eq; contradiction
  obtain ⟨body, emitted⟩ := translate_checked (m := m) (fn := fn) empty ok
  simp [function, emitted, bind, Except.bind, pure, Except.pure]

theorem functions_of_checked {m : Fir.Wasm.Module}
    (checked : validateModule m = .ok ()) :
    ∃ rows, m.functions.toList.mapM (function m) = .ok rows := by
  suffices ∀ xs, (∀ f ∈ xs, f ∈ m.functions.toList) →
      ∃ rows, List.mapM (function m) xs = .ok rows by
    exact this _ (fun _ h => h)
  intro xs
  induction xs with
  | nil => exact fun _ => ⟨[], rfl⟩
  | cons fn xs ih =>
    intro included
    obtain ⟨f, ok⟩ := function_of_checked
      (validateFunction_ok_of_validateModule m fn checked (included _ (by simp)))
    obtain ⟨fs, tail⟩ := ih (fun _ mem => included _ (List.mem_cons_of_mem _ mem))
    rw [List.mapM_cons, ok, tail]
    exact ⟨f :: fs, rfl⟩

/-- For any spelling, symbolic success discharges all adapter errors
except the independent Talos validator. The row equations expose the
exact layout passed to that validator even if it rejects the module. -/
theorem adapt_of_checked {m : Fir.Wasm.Module} (spell : Name → String)
    (checked : validateModule m = .ok ()) :
    ∃ rows, m.functions.toList.mapM (function m) = .ok rows ∧
      let target : Wasm.Module := {
        funcs := rows
        imports := m.imports.toList.map importDecl
        exports := m.exports.toList.filterMap fun name =>
          (m.functions.findIdx? (·.name == name)).map fun index =>
            { name := spell name, funcIdx := m.imports.size + index : Wasm.Export }
        memory := m.memory.map fun memory =>
          { pagesMin := memory.pagesMin
            pagesMax := memory.pagesMax
            data := m.dataSegments.toList.map dataSegment }
        memoryExports := m.memory.toList.filterMap fun memory =>
          memory.exportName.map fun name => (name, 0)
        globals := globalDecls m }
      adapt m spell = match target.validate with
        | .ok _ => .ok {
            wasmModule := target
            sourceMap := { functionOrigins := m.imports.map (FunctionOrigin.import ·.key) ++
              m.functions.map (FunctionOrigin.definition ·.name) } }
        | .error message => .error (.targetValidation message) := by
  obtain ⟨rows, ok⟩ := functions_of_checked checked
  refine ⟨rows, ok, ?_⟩
  simp only [adapt, checked, bind, Except.bind, ok, pure, Except.pure]
  rfl

/-- No unknown-name, label-depth, call-index or source-validation error
can survive the production symbolic checker. -/
theorem adapt_or_targetError {m : Fir.Wasm.Module} (spell : Name → String)
    (checked : validateModule m = .ok ()) :
    (∃ target, adapt m spell = .ok target) ∨
    (∃ message, adapt m spell = .error (.targetValidation message)) := by
  obtain ⟨rows, _, equation⟩ := adapt_of_checked spell checked
  rw [equation]
  split
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩

open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open private route_empty from FirTalos.HostedScalarModule

/-- No cached calls means export routing leaves the module unchanged. For
a supported export set the only possible failure after successful lowering
is then a rejection by the Talos validator itself. -/
theorem uncached_artifact_or_targetError {p : ImpureProgram} {entries : Array Name}
    {entry : Name} {lowered : Fir.Wasm.Module}
    (supported : SupportedEntries p entries) (member : entry ∈ entries)
    (compiled : lowerWithTailCalls p = .ok lowered) (empty : cachedDeclarationNames p = #[])
    (fits : ClosuresResolve lowered) :
    Nonempty (CompiledArtifact FirTalos.hostedBackend p entries entry) ∨
      (∃ message, adapt lowered Fir.Wasm.Symbol.spelling = .error (.targetValidation message)) := by
  obtain ⟨raw, success, _, _, tables, _⟩ :=
    Coverage.lowerWithTailCalls_preserves_module_tables compiled
  have noSlots : lowered.initializers = #[] :=
    tables.trans ((Coverage.lower_success_field_equations success).2.1.trans empty)
  rcases adapt_or_targetError Fir.Wasm.Symbol.spelling
      (Coverage.validateModule_of_lowerWithTailCalls_success compiled) with ⟨target, ok⟩ | bad
  · exact .inl (hostedBackend_compiles_and_resolves_of_successful_stages
      supported member compiled (route_empty noSlots entries) fits ok)
  · exact .inr bad

/-- All requested entries of an arbitrary scalar module share one
validation decision. An accepted target supplies an artifact for every
export, without a separate hypothesis about translation or lookup. -/
theorem ScalarProgram.artifacts_or_targetError {mod : Spec.Module}
    {entries : Array Name} {lowered : Fir.Wasm.Module}
    (fragment : ScalarProgram mod.program)
    (nonempty : ∀ d ∈ mod.program.decls, d.params.isEmpty = false)
    (supported : SupportedEntries mod.program entries)
    (compiled : lowerWithTailCalls mod.program = .ok lowered) (fits : ClosuresResolve lowered) :
    (∀ entry ∈ entries,
      Nonempty (CompiledArtifact FirTalos.hostedBackend mod.program entries entry)) ∨
      (∃ message, adapt lowered Fir.Wasm.Symbol.spelling = .error (.targetValidation message)) := by
  by_cases bad : ∃ message,
      adapt lowered Fir.Wasm.Symbol.spelling = .error (.targetValidation message)
  · exact .inr bad
  · refine .inl ?_
    intro entry member
    exact (uncached_artifact_or_targetError supported member compiled
      (fragment.no_cache nonempty (mod := mod)) fits).resolve_right bad

end FirTalos.HostedSteps

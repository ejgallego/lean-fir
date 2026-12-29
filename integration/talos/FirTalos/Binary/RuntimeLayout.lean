import FirTalos.Binary.ImportlessLayout
import FirTalos.Binary.ClosedSource
import FirTalos.Binary.DecrementPass

/-!
# Linking programs with resident runtime imports

Generalizes `ImportlessLayout` from import-free (`m.imports = #[]`) modules to
`RuntimeOnly` modules (where every import is a `.runtime op`, with no external
Lean declarations).

Key results:
1. `installed_of_runtimeOnly`: `ResidentPanicReport.installFunctions` leaves
   `installPanic` inert on any `RuntimeOnly` module, preserving `initializers`,
   `imports`, `RuntimeOnly`, and user functions.
2. `Stability.prepared_stable_of_runtimeOnly`: `BinaryNames.prepare` preserves
   `TailStable` for every `RuntimeOnly` module lowered via `lowerWithTailCalls`
   (no `m.imports = #[]` assumption needed).
3. `Front.runtime_unchanged` and `Front.runtime_general`: characterize the front
   end of `ResidentLinker.linkModule` for `RuntimeOnly` modules both when
   `specializeCheckedDecrements` leaves user functions unchanged (for example
   under `NoCheckedDec`) and in full generality when checked decrements are
   specialized (producing the `DecrementPass`-post-front user module `s₁`,
   including an optional second self-tail rewrite).
   `specializeCheckedDecrement_can_expose_selfTailCall` records a concrete
   witness showing why checked-decrement specialization can genuinely expose a
   new direct self-tail call.
4. `layout_of_runtime_shape`, `layout_of_runtime_front_shape`,
   `compiled_runtime_layout`, `compiled_runtime_layout_front`, and
   `binaryArtifactRefines_regular_runtime_of_shape`: derive `Linker.Layout`
   parameterized by the linker's explicit `(c, ρ)` and per-op `Falls (c (.runtime op))`
   condition (discharged by `HelperStays` op-to-code proofs) and connect
   directly into `ClosedSource.binaryArtifactRefines_regular_runtime`.
-/

set_option autoImplicit false

namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Wasm (CallTarget Function Instruction RuntimeOp AbiKind validateModule)
open FirTalos.Binary FirTalos.Binary.BinaryPureBridge FirTalos.Binary.CompiledAbi
open FirTalos.Linking (RuntimeOnly)
open private route_empty from FirTalos.HostedScalarModule
open private installPanic from Fir.Wasm.Emit.ResidentPanicReport
open private specializeCheckedDecrementInstructions from Fir.Wasm.Emit.ResidentRelease
open private availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall
open private operation rewrite from Fir.Wasm.Emit.BinaryNames
open private Reflects ren_quiet rewritten_emitted from FirTalos.Binary.TailStable
open private sameFVar instructionContainsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

/-! ## Core proved resident runtime operations and `RuntimeOnly` metadata -/

/-- Families handled by the core linker, independent of decrement amount.
The placement check adds the one-step restriction and admits cache writes. -/
def coreRuntimeFamily : RuntimeOp → Bool
  | .getTag | .isShared | .objectProj .. | .usizeProj .. | .scalarProj .. | .unbox .. => true
  | .objectSet .. | .usizeSet .. | .scalarSet .. | .setTag .. | .inc .. | .delete | .dec .. => true
  | .allocCtor .. | .partialApply .. | .box .. | .literal .. => true
  | .cacheSet .. | .reset .. | .reuse .. | .closureMatches .. | .closureProj .. | .closureApply .. => false

def CoreRuntimeOp (op : RuntimeOp) : Prop := coreRuntimeFamily op = true

theorem coreRuntimeOp_operation (rename : Name → Name) {op : RuntimeOp}
    (h : CoreRuntimeOp op) : CoreRuntimeOp (operation rename op) := by
  cases op <;> exact h

theorem prepare_runtimeOnly {m : Mod} (rt : RuntimeOnly m) :
    RuntimeOnly (BinaryNames.prepare m) := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact rt
  · intro i mem
    simp only [rewrite] at mem
    obtain ⟨j, memJ, rfl⟩ := Array.mem_map.mp mem
    obtain ⟨op, key⟩ := rt j memJ
    exact ⟨_, by simp [key]; rfl⟩

theorem prepare_coreRuntimeOps {m : Mod}
    (h : ∀ i ∈ m.imports, ∃ op, i.key = .runtime op ∧ CoreRuntimeOp op) :
    ∀ i ∈ (BinaryNames.prepare m).imports, ∃ op, i.key = .runtime op ∧ CoreRuntimeOp op := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact h
  · intro i mem
    simp only [rewrite] at mem
    obtain ⟨j, memJ, rfl⟩ := Array.mem_map.mp mem
    obtain ⟨op, key, core⟩ := h j memJ
    rw [key]
    exact ⟨_, rfl, coreRuntimeOp_operation _ core⟩

/-- In a `RuntimeOnly` module, no import is a declaration import, so any
resolved declaration call index lies at or above `m.imports.size`. -/
theorem callIndex_declaration_ge_of_runtimeOnly {m : Mod} (rt : RuntimeOnly m)
    {n : Name} {idx : Nat} (h : callIndex? m (.declaration n) = some idx) :
    m.imports.size ≤ idx := by
  have noImp : findImportTarget? m (.declaration n) = none := by
    unfold findImportTarget?
    rw [Array.findIdx?_eq_none_iff]
    intro i mem
    obtain ⟨op, key⟩ := rt i mem
    simp [Fir.Wasm.Import.declaration?, key]
  rw [callIndex?, noImp] at h
  change findFunctionTarget? m n = some idx at h
  unfold findFunctionTarget? at h
  obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp h
  omega

/-- Conversely, in a `RuntimeOnly` module, every call target whose index falls
within `m.imports` is a `.runtime op` backed by an import in `m.imports`. -/
theorem callIndex_lt_imports_of_runtimeOnly {m : Mod} (rt : RuntimeOnly m)
    {t : CallTarget} {k : Nat} (idx : callIndex? m t = some k) (lt : k < m.imports.size) :
    ∃ op, t = .runtime op ∧ ∃ i ∈ m.imports, i.key = .runtime op := by
  cases t with
  | declaration n =>
    exact False.elim (Nat.not_le_of_gt lt (callIndex_declaration_ge_of_runtimeOnly rt idx))
  | runtime op =>
    simp only [callIndex?, findImportTarget?] at idx
    obtain ⟨kLt, pred, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp idx
    refine ⟨op, rfl, m.imports[k], Array.getElem_mem kLt, ?_⟩
    cases hKey : m.imports[k].key with
    | external _ => simp [Fir.Wasm.Import.operation?, hKey] at pred
    | runtime op' =>
      simp only [Fir.Wasm.Import.operation?, hKey, beq_iff_eq, Option.some.injEq] at pred
      rw [pred]

/-! ## Step 1: `ResidentPanicReport.installFunctions` on `RuntimeOnly` modules -/

/-- A `RuntimeOnly` module has no `panicCore` declaration import, so
`installPanic` returns it unchanged. -/
theorem installPanic_of_runtimeOnly {m : Mod} (rt : RuntimeOnly m) :
    installPanic m = .ok m := by
  have noPanic : m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) =
      none := by
    rw [Array.find?_eq_none]
    intro i mem
    obtain ⟨op, key⟩ := rt i mem
    simp [Fir.Wasm.Import.declaration?, key]
  simp [installPanic, noPanic, pure, Except.pure]

/-- Generalization of `ImportlessLayout.installed` from `m.imports = #[]` to
arbitrary `RuntimeOnly m`. -/
theorem installed_of_runtimeOnly {m p : Mod} {d : ResidentPanicReport.Descriptor}
    {config : ResidentPanicReport.Config} (rt : RuntimeOnly m)
    (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    p.initializers = m.initializers ∧
    (∀ f ∈ m.functions, f ∈ p.functions) ∧
    p.imports = m.imports ∧
    RuntimeOnly p := by
  have same := installPanic_of_runtimeOnly rt
  unfold ResidentPanicReport.installFunctions at ok
  rw [same] at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := CompiledAbi.output_same (by assumption)
  cases ‹(Except.ok m : Except ResidentPanicReport.Error _) = .ok _›
  exact ⟨rfl, fun f mem => Array.mem_append_left _ mem, rfl, rt⟩

/-! ## Step 2: `TailStable` generalization to `RuntimeOnly` modules -/

namespace Stability

open FirTalos.Renaming Fir.Wasm Fir.Compiler.Coverage FirTalos.Correctness

private theorem reflects_reference_of_runtimeOnly {m : Mod} {f : Fn}
    (valid : validateModule m = .ok ()) (rt : RuntimeOnly m) (mem : f ∈ m.functions) :
    Reflects (BinaryNames.reference m) f f.body := by
  have ok := Fir.Wasm.validateFunction_ok_of_validateModule m f valid (by simpa using mem)
  obtain ⟨_, _, _, checked, _⟩ := validateFunction_facts ok
  intro n called eq
  obtain ⟨_, sig⟩ := checked_calls checked _ called
  obtain ⟨_, idx⟩ := resolved_of_signature ((checkIndex_signature m (.declaration n)).symm.trans sig)
  obtain ⟨i, lt, name, _⟩ := defined_target idx (callIndex_declaration_ge_of_runtimeOnly rt idx)
  have src : f.name ∈ defined m := List.mem_map.mpr ⟨f, by simpa using mem, rfl⟩
  have dst : n ∈ defined m := List.mem_map.mpr
    ⟨m.functions[i], by simp, (CallTarget.declaration.inj name).symm⟩
  rw [reference_defined src, reference_defined dst] at eq
  exact binaryName_injective eq

/-- Generalization of `TailStable.prepared_stable` to any `RuntimeOnly` module:
every declaration callee is a defined function, so binary name preparation
cannot turn any non-self call into a direct self call. -/
theorem prepared_stable_of_runtimeOnly {prog : Fir.LeanIR.ImpureProgram} {m : Mod} {f : Fn}
    (ok : lowerWithTailCalls prog = .ok m) (rt : RuntimeOnly m)
    (mem : f ∈ (BinaryNames.prepare m).functions) : TailStable f := by
  rw [prepare_eq, renMod_eq] at mem
  obtain ⟨g, atG, rfl⟩ := Array.mem_map.mp mem
  exact ren_quiet _ _
    (reflects_reference_of_runtimeOnly (validateModule_of_lowerWithTailCalls_success ok) rt atG)
    (lowered_stable ok atG)

end Stability

/-! ## Step 3: `NoCheckedDec`, `specializeCheckedDecrements`, and `Front` for `RuntimeOnly` -/

mutual
/-- The instruction sequence contains no checked runtime decrement call
(`.call (.runtime (.dec _ true _))`). All other runtime calls (allocators,
projections, boxing, literals, mutations, `inc`, `delete`, unchecked `dec`)
are permitted. -/
def NoCheckedDec : List Ins → Prop
  | [] => True
  | i :: is => NoCheckedDecInst i ∧ NoCheckedDec is
termination_by p => sizeOf p

def NoCheckedDecInst : Ins → Prop
  | .call (.runtime (.dec _ true _)) => False
  | .block _ b | .loop _ b => NoCheckedDec b
  | .ifElse a b => NoCheckedDec a ∧ NoCheckedDec b
  | _ => True
termination_by i => sizeOf i
end

private theorem specializeCheckedDecrementInstructions_of_noCheckedDec
    (locals : Fir.Wasm.LocalKinds) (p : List Ins) (h : NoCheckedDec p) :
    specializeCheckedDecrementInstructions locals p = p := by
  rw [specializeCheckedDecrementInstructions.eq_def]
  split
  · rfl
  · rw [NoCheckedDec, NoCheckedDec, NoCheckedDecInst] at h
    exact False.elim h.2.1
  · rename_i i rest _
    rw [NoCheckedDec] at h
    have hRest := specializeCheckedDecrementInstructions_of_noCheckedDec locals rest h.2
    rw [hRest]
    dsimp only
    split
    · next label body _ =>
      rw [NoCheckedDecInst] at h
      rw [specializeCheckedDecrementInstructions_of_noCheckedDec locals body h.1]
    · next label body _ =>
      rw [NoCheckedDecInst] at h
      rw [specializeCheckedDecrementInstructions_of_noCheckedDec locals body h.1]
    · next a b _ =>
      rw [NoCheckedDecInst] at h
      rw [specializeCheckedDecrementInstructions_of_noCheckedDec locals a h.1.1,
        specializeCheckedDecrementInstructions_of_noCheckedDec locals b h.1.2]
    · rfl
termination_by sizeOf p

theorem specializeCheckedDecrementFunction_of_noCheckedDec (f : Fn) (h : NoCheckedDec f.body) :
    ResidentRelease.specializeCheckedDecrementFunction f = f := by
  cases f
  simp only [ResidentRelease.specializeCheckedDecrementFunction]
  congr 1
  exact specializeCheckedDecrementInstructions_of_noCheckedDec _ _ h

private theorem emitted_specializeCheckedDecrementInstructions
    (locals : Fir.Wasm.LocalKinds) (p : List Ins) (h : emitted p = true) :
    emitted (specializeCheckedDecrementInstructions locals p) = true := by
  rw [specializeCheckedDecrementInstructions.eq_def]
  split
  · exact h
  · next value amount objFields? rest =>
    rw [emitted, emitted, Bool.and_eq_true, Bool.and_eq_true] at h
    split
    · exact emitted_specializeCheckedDecrementInstructions locals rest h.2.2
    · rw [emitted, emitted, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨h.1, h.2.1, emitted_specializeCheckedDecrementInstructions locals rest h.2.2⟩
  · next i rest _ =>
    rw [emitted, Bool.and_eq_true] at h
    dsimp only
    rw [emitted, Bool.and_eq_true]
    refine ⟨?_, emitted_specializeCheckedDecrementInstructions locals rest h.2⟩
    split
    · next label body _ =>
      rw [emittedOne] at h ⊢
      exact emitted_specializeCheckedDecrementInstructions locals body h.1
    · next label body _ =>
      rw [emittedOne] at h ⊢
      exact emitted_specializeCheckedDecrementInstructions locals body h.1
    · next a b _ =>
      rw [emittedOne, Bool.and_eq_true] at h ⊢
      exact ⟨emitted_specializeCheckedDecrementInstructions locals a h.1.1,
        emitted_specializeCheckedDecrementInstructions locals b h.1.2⟩
    · exact h.1
termination_by sizeOf p

theorem emitted_specializeCheckedDecrementFunction (f : Fn) (h : emitted f.body = true) :
    emitted (ResidentRelease.specializeCheckedDecrementFunction f).body = true :=
  emitted_specializeCheckedDecrementInstructions _ _ h

/-- Witness demonstrating why checked-decrement specialization can genuinely
expose a new direct self-tail call: removing `.localGet y; .call (.runtime (.dec 1 true none))`
for a `.tagged` local `y` right before `.localGet x; .ret` turns a `TailStable`
function into one rewritten by `TailCall.rewriteFunction`. -/
theorem specializeCheckedDecrement_can_expose_selfTailCall :
    ∃ f : Fn,
      TailStable f ∧
      containsDirectSelfTailCall
        (ResidentRelease.specializeCheckedDecrementFunction f)
        (ResidentRelease.specializeCheckedDecrementFunction f).body = true := by
  let x : FVarId := ⟨`x⟩
  let y : FVarId := ⟨`y⟩
  let f : Fn := {
    name := `selfLoop
    params := #[(y, .tagged)]
    results := #[.tobject]
    locals := #[(x, .tobject)]
    body := [
      .call (.declaration `selfLoop),
      .localSet x,
      .localGet y,
      .call (.runtime (.dec 1 true none)),
      .localGet x,
      .ret] }
  refine ⟨f, ?_, ?_⟩
  · unfold TailStable
    simp only [f, x, y]
    repeat (rw [containsDirectSelfTailCall.eq_def]; simp only [instructionContainsDirectSelfTailCall.eq_def, Bool.false_or])
    rfl
  · have hBody : (ResidentRelease.specializeCheckedDecrementFunction f).body = [
        .call (.declaration `selfLoop),
        .localSet x,
        .localGet x,
        .ret] := by
      unfold ResidentRelease.specializeCheckedDecrementFunction
      simp only [f, x, y]
      rw [specializeCheckedDecrementInstructions.eq_def]; dsimp only
      rw [specializeCheckedDecrementInstructions.eq_def]; dsimp only
      rw [specializeCheckedDecrementInstructions.eq_def]; dsimp only
      have hFind : Fir.Wasm.findLocalKind?
          ((#[({ name := `y }, AbiKind.tagged)] : Array (FVarId × AbiKind)).toList ++
           (#[({ name := `x }, AbiKind.tobject)] : Array (FVarId × AbiKind)).toList)
          { name := `y } = some .tagged := by
        simp [Fir.Wasm.findLocalKind?]
      rw [hFind]
      rw [specializeCheckedDecrementInstructions.eq_def]; dsimp only
      rw [specializeCheckedDecrementInstructions.eq_def]; dsimp only
      rw [specializeCheckedDecrementInstructions.eq_def]
    rw [hBody, containsDirectSelfTailCall.eq_def]
    simp [ResidentRelease.specializeCheckedDecrementFunction, f, x, sameFVar]

private theorem tail_fixed_runtime {f g : Fn} (k : Kept keep f g) (stable : TailStable f) :
    (TailCall.rewriteFunction g).1 = g := by
  have h : containsDirectSelfTailCall g g.body = false := by
    rw [k.body, subst_keep, HelperStays.tail_congr k.name k.results]
    exact stable
  simp [TailCall.rewriteFunction, h]

/-- Front-end preservation for a `RuntimeOnly` function whose refined copy is
unchanged by `specializeCheckedDecrements` (for instance under `NoCheckedDec`). -/
theorem Front.runtime_unchanged {policy : ResidentLinker.Policy} {m s : Mod}
    (front : Front policy m s) (empty : m.initializers = #[])
    {f : Fn} (mem : f ∈ m.functions) (stable : TailStable f)
    (unchanged : ResidentRelease.specializeCheckedDecrementFunction
        (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps m) f) =
      ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps m) f) :
    ∃ g ∈ s.functions, Kept keep f g := by
  obtain ⟨routed, route, tail, _⟩ := front
  have eq : routed = m := by
    cases exp : policy.publicExports with
    | none => simpa only [exp] using route
    | some names =>
      rw [exp] at route
      exact Except.ok.inj (route.symm.trans (route_empty empty names))
  subst routed
  suffices h : ∃ g ∈ (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (typed policy m) else typed policy m).functions,
      Kept keep f g by
    obtain ⟨g, atG, kept⟩ := h
    rcases ResidentLinker.sourceTailCalls_ok tail with rfl | rfl
    · exact ⟨g, atG, kept⟩
    · exact ⟨_, Array.mem_map.mpr ⟨g, atG, rfl⟩, by rw [tail_fixed_runtime kept stable]; exact kept⟩
  have base : ∃ g ∈ (typed policy m).functions, Kept keep f g :=
    ⟨_, Array.mem_map.mpr ⟨f, mem, rfl⟩, refineLocals_keeps _ f⟩
  split
  · obtain ⟨g, atG, kept⟩ := base
    have gAt : ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps m) f ∈
        (typed policy m).functions := Array.mem_map.mpr ⟨f, mem, rfl⟩
    exact ⟨_, Array.mem_map.mpr ⟨_, gAt, unchanged⟩, refineLocals_keeps _ f⟩
  · exact base

theorem Front.runtime_noCheckedDec {policy : ResidentLinker.Policy} {m s : Mod}
    (front : Front policy m s) (empty : m.initializers = #[])
    {f : Fn} (mem : f ∈ m.functions) (noDec : NoCheckedDec f.body) (stable : TailStable f) :
    ∃ g ∈ s.functions, Kept keep f g := by
  refine front.runtime_unchanged empty mem stable ?_
  have k := refineLocals_keeps (availableCallSiteRewrites policy.steps m) f
  exact specializeCheckedDecrementFunction_of_noCheckedDec _
    (by rw [k.body, subst_keep]; exact noDec)

/-- The user-function sub-module produced by `Front` before any second self-tail
pass: local-kind refinement followed (when `.releases` is enabled) by
`DecrementPass.pass`. -/
def frontUserBase (policy : ResidentLinker.Policy) (p m : Mod) : Mod :=
  let refine := ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps p)
  if policy.steps.contains .releases then
    DecrementPass.pass refine m
  else
    { m with functions := m.functions.map refine }

theorem frontUserBase_runtimeOnly {policy : ResidentLinker.Policy} {p m : Mod}
    (rt : RuntimeOnly m) : RuntimeOnly (frontUserBase policy p m) := by
  unfold frontUserBase
  dsimp only
  split
  · intro i mem
    simp only [DecrementPass.pass, ResidentRelease.specializeCheckedDecrements] at mem
    rcases Array.mem_append.mp mem with hRt | hExt
    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hRt
      rw [Array.getElem_mapIdx]
      exact ⟨_, rfl⟩
    · obtain ⟨memM, noneOp⟩ := Array.mem_filter.mp hExt
      obtain ⟨op, key⟩ := rt i memM
      simp [Fir.Wasm.Import.operation?, key] at noneOp
  · exact rt

private theorem rewriteFunction_name (f : Fn) : (TailCall.rewriteFunction f).1.name = f.name := by
  unfold TailCall.rewriteFunction; split <;> rfl

private theorem rewriteFunction_params (f : Fn) : (TailCall.rewriteFunction f).1.params = f.params := by
  unfold TailCall.rewriteFunction; split <;> rfl

private theorem rewriteFunction_results (f : Fn) : (TailCall.rewriteFunction f).1.results = f.results := by
  unfold TailCall.rewriteFunction; split <;> rfl

/-- General front-end characterization for any `RuntimeOnly` module, including
checked-decrement specialization (`DecrementPass.pass`) and any second
`TailCall.rewriteFunction` triggered after specialization. -/
theorem Front.runtime_general {policy : ResidentLinker.Policy} {p s m : Mod}
    (front : Front policy p s) (empty : p.initializers = #[])
    (rtM : RuntimeOnly m) (sub : ∀ f ∈ m.functions, f ∈ p.functions) :
    let base := frontUserBase policy p m
    ∃ s₁ : Mod,
      (s₁ = base ∨
        s₁ = { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }) ∧
      (∀ f ∈ s₁.functions, f ∈ s.functions) ∧
      RuntimeOnly s₁ ∧
      ((∀ f ∈ m.functions, Free f.name) → ∀ f ∈ s₁.functions, Free f.name) ∧
      ((∀ f ∈ m.functions, emitted f.body = true) → ∀ f ∈ s₁.functions, emitted f.body = true) ∧
      (∀ f ∈ m.functions, ∃ g ∈ s₁.functions,
        g.name = f.name ∧ g.params = f.params ∧ g.results = f.results) := by
  intro base
  obtain ⟨routed, route, tail, _⟩ := front
  have eq : routed = p := by
    cases exp : policy.publicExports with
    | none => simpa only [exp] using route
    | some names =>
      rw [exp] at route
      exact Except.ok.inj (route.symm.trans (route_empty empty names))
  subst routed
  let refine := ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps p)
  have hBaseSub : ∀ f ∈ base.functions,
      f ∈ (if policy.steps.contains .releases then
        ResidentRelease.specializeCheckedDecrements (typed policy p) else typed policy p).functions := by
    intro f mem
    unfold base frontUserBase at mem
    dsimp only at mem
    split at mem
    · rename_i hRel
      simp only [hRel, ↓reduceIte]
      simp only [DecrementPass.pass, ResidentRelease.specializeCheckedDecrements,
        Array.map_map] at mem
      obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem
      have hTyped : refine f0 ∈ (typed policy p).functions :=
        Array.mem_map.mpr ⟨f0, sub f0 mem0, rfl⟩
      exact Array.mem_map.mpr ⟨refine f0, hTyped, rfl⟩
    · rename_i hRel
      simp only [hRel]
      obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem
      exact Array.mem_map.mpr ⟨f0, sub f0 mem0, rfl⟩
  have hBaseMeta : ∀ f ∈ base.functions, ∃ f0 ∈ m.functions,
      f.name = f0.name ∧ (emitted f0.body = true → emitted f.body = true) := by
    intro f mem
    unfold base frontUserBase at mem
    dsimp only at mem
    split at mem
    · simp only [DecrementPass.pass, ResidentRelease.specializeCheckedDecrements] at mem
      obtain ⟨f1, mem1, rfl⟩ := Array.mem_map.mp mem
      obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem1
      have k := refineLocals_keeps (availableCallSiteRewrites policy.steps p) f0
      refine ⟨f0, mem0, k.name, fun hEm => ?_⟩
      exact emitted_specializeCheckedDecrementFunction _ (by rw [k.body, subst_keep]; exact hEm)
    · obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem
      have k := refineLocals_keeps (availableCallSiteRewrites policy.steps p) f0
      exact ⟨f0, mem0, k.name, fun hEm => by rw [k.body, subst_keep]; exact hEm⟩
  have hBaseImg : ∀ f ∈ m.functions, ∃ g ∈ base.functions,
      g.name = f.name ∧ g.params = f.params ∧ g.results = f.results := by
    intro f mem
    have k := refineLocals_keeps (availableCallSiteRewrites policy.steps p) f
    unfold base frontUserBase
    dsimp only
    split
    · refine ⟨ResidentRelease.specializeCheckedDecrementFunction (refine f), ?_,
        k.name, k.params, k.results⟩
      simp only [DecrementPass.pass, ResidentRelease.specializeCheckedDecrements]
      exact Array.mem_map.mpr ⟨refine f, Array.mem_map.mpr ⟨f, mem, rfl⟩, rfl⟩
    · exact ⟨refine f, Array.mem_map.mpr ⟨f, mem, rfl⟩, k.name, k.params, k.results⟩
  have hBaseRt : RuntimeOnly base := frontUserBase_runtimeOnly rtM
  rcases ResidentLinker.sourceTailCalls_ok tail with rfl | rfl
  · refine ⟨base, .inl rfl, hBaseSub, hBaseRt, ?_, ?_, hBaseImg⟩
    · intro hFree f mem
      obtain ⟨f0, mem0, hNm, _⟩ := hBaseMeta f mem
      rw [hNm]; exact hFree f0 mem0
    · intro hEm f mem
      obtain ⟨f0, mem0, _, hEm'⟩ := hBaseMeta f mem
      exact hEm' (hEm f0 mem0)
  · let s₁ : Mod := { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }
    refine ⟨s₁, .inr rfl, ?_, hBaseRt, ?_, ?_, ?_⟩
    · intro f mem
      obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
      exact Array.mem_map.mpr ⟨g, hBaseSub g memG, rfl⟩
    · intro hFree f mem
      obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
      obtain ⟨f0, mem0, hNm, _⟩ := hBaseMeta g memG
      rw [rewriteFunction_name, hNm]; exact hFree f0 mem0
    · intro hEm f mem
      obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
      obtain ⟨f0, mem0, _, hEm'⟩ := hBaseMeta g memG
      exact rewritten_emitted g (hEm' (hEm f0 mem0))
    · intro f mem
      obtain ⟨g, memG, hN, hP, hR⟩ := hBaseImg f mem
      exact ⟨(TailCall.rewriteFunction g).1, Array.mem_map.mpr ⟨g, memG, rfl⟩,
        (rewriteFunction_name g).trans hN, (rewriteFunction_params g).trans hP,
        (rewriteFunction_results g).trans hR⟩

/-! ## Step 4: `Layout` theorems for `RuntimeOnly` modules -/

/-- The effective linker policy used inside `ResidentPanicReport.link` for a
compiled binary artifact. -/
def artifactFrontPolicy (art : BinaryArtifact) (entries : Array Name) : ResidentLinker.Policy :=
  let m := BinaryNames.prepare art.source
  let policy := ResidentLinker.closedApplicationAvailablePolicy m (entries.map binaryName)
  { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) }

/-- Explicit-`(c, ρ)` layout theorem for a `RuntimeOnly` compiled binary
artifact whose prepared user functions are unchanged by
`specializeCheckedDecrements`.

Takes `(c, ρ)` explicitly alongside `install`, `front`, `shape`, and per-op
`falls` so downstream `HelperStays` op-to-code proofs can supply the exact `c`
shared with `ResidentOperations`. -/
theorem layout_of_runtime_shape
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {d : ResidentPanicReport.Descriptor} {pMod s : Mod} {c : Code} {ρ : Nat → Nat}
    (ok : compileBinaryArtifact p entries = .ok art)
    (empty : art.source.initializers = #[])
    (rt : RuntimeOnly art.source)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (pMod, d))
    (front : Front (artifactFrontPolicy art entries) pMod s)
    (shape : ∀ f ∈ s.functions, Free f.name →
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) → ∃ g ∈ art.linked.functions, Placed c ρ f g))
    (unchanged : ∀ f ∈ (BinaryNames.prepare art.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction
        (ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites (artifactFrontPolicy art entries).steps pMod) f) =
      ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites (artifactFrontPolicy art entries).steps pMod) f)
    (falls : ∀ op, (∃ i ∈ (BinaryNames.prepare art.source).imports, i.key = .runtime op) →
      Falls (c (.runtime op)) ∧ c (.runtime op) ≠ []) :
    Layout (BinaryNames.prepare art.source) art.linked c ρ := by
  have rtPrep : RuntimeOnly (BinaryNames.prepare art.source) := prepare_runtimeOnly rt
  obtain ⟨_, _, _, _, _, _, init, _⟩ := prepare_preserves_metadata art.source
  obtain ⟨pInit, sub, _, _⟩ := installed_of_runtimeOnly rtPrep install
  have step (f : Fn) (mem : f ∈ (BinaryNames.prepare art.source).functions) :
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) →
        ∃ g ∈ art.linked.functions, Placed c ρ f g) := by
    obtain ⟨g, atG, k⟩ := front.runtime_unchanged (pInit.trans (init empty))
      (sub f mem)
      (Stability.prepared_stable_of_runtimeOnly (compileBinaryArtifact_source ok) rt mem)
      (unchanged f mem)
    obtain ⟨stays, kept⟩ := shape g atG (by rw [k.name]; exact prepared_free mem)
    rw [k.name] at stays kept
    refine ⟨stays, fun found => ?_⟩
    obtain ⟨h, atH, placed⟩ := kept found
    exact ⟨h, atH, placed.afterKeep k⟩
  refine ⟨fun f mem => (step f mem).2, fun f mem => (step f mem).1,
    fun _ mem => Stability.prepared_emitted (compileBinaryArtifact_source ok) mem,
    ?_, (CompilerImports.compileBinaryArtifact_success_has_closed_encoded_module _ _ _ ok).1⟩
  intro _ _ t _ k idx lt
  obtain ⟨op, rfl, imp⟩ := callIndex_lt_imports_of_runtimeOnly rtPrep idx lt
  exact falls op imp

/-- Specialization of `layout_of_runtime_shape` when no prepared user function
contains a checked decrement call (`NoCheckedDec`). -/
theorem layout_of_runtime_shape_noCheckedDec
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {d : ResidentPanicReport.Descriptor} {pMod s : Mod} {c : Code} {ρ : Nat → Nat}
    (ok : compileBinaryArtifact p entries = .ok art)
    (empty : art.source.initializers = #[])
    (rt : RuntimeOnly art.source)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (pMod, d))
    (front : Front (artifactFrontPolicy art entries) pMod s)
    (shape : ∀ f ∈ s.functions, Free f.name →
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) → ∃ g ∈ art.linked.functions, Placed c ρ f g))
    (noDec : ∀ f ∈ (BinaryNames.prepare art.source).functions, NoCheckedDec f.body)
    (falls : ∀ op, (∃ i ∈ (BinaryNames.prepare art.source).imports, i.key = .runtime op) →
      Falls (c (.runtime op)) ∧ c (.runtime op) ≠ []) :
    Layout (BinaryNames.prepare art.source) art.linked c ρ := by
  refine layout_of_runtime_shape ok empty rt install front shape ?_ falls
  intro f mem
  have k := refineLocals_keeps
    (availableCallSiteRewrites (artifactFrontPolicy art entries).steps pMod) f
  exact specializeCheckedDecrementFunction_of_noCheckedDec _
    (by rw [k.body, subst_keep]; exact noDec f mem)

/-- General explicit-`(c, ρ)` layout theorem for ANY `RuntimeOnly` compiled
binary artifact, including checked-decrement specialization (`DecrementPass`)
and any second self-tail pass. Produces `Layout s₁ art.linked c ρ` on the
post-front user sub-module `s₁`. -/
theorem layout_of_runtime_front_shape
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {d : ResidentPanicReport.Descriptor} {pMod s : Mod} {c : Code} {ρ : Nat → Nat}
    (ok : compileBinaryArtifact p entries = .ok art)
    (empty : art.source.initializers = #[])
    (rt : RuntimeOnly art.source)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (pMod, d))
    (front : Front (artifactFrontPolicy art entries) pMod s)
    (shape : ∀ f ∈ s.functions, Free f.name →
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) → ∃ g ∈ art.linked.functions, Placed c ρ f g))
    (falls : ∀ op,
      (∃ i ∈ (frontUserBase (artifactFrontPolicy art entries) pMod
        (BinaryNames.prepare art.source)).imports, i.key = .runtime op) →
      Falls (c (.runtime op)) ∧ c (.runtime op) ≠ []) :
    let base := frontUserBase (artifactFrontPolicy art entries) pMod (BinaryNames.prepare art.source)
    ∃ s₁ : Mod,
      (s₁ = base ∨
        s₁ = { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }) ∧
      RuntimeOnly s₁ ∧
      (∀ f ∈ (BinaryNames.prepare art.source).functions, ∃ g ∈ s₁.functions,
        g.name = f.name ∧ g.params = f.params ∧ g.results = f.results) ∧
      Layout s₁ art.linked c ρ := by
  intro base
  have rtPrep : RuntimeOnly (BinaryNames.prepare art.source) := prepare_runtimeOnly rt
  obtain ⟨_, _, _, _, _, _, init, _⟩ := prepare_preserves_metadata art.source
  obtain ⟨pInit, sub, _, _⟩ := installed_of_runtimeOnly rtPrep install
  obtain ⟨s₁, hEq, hSub, hRt₁, hFree₁, hEm₁, hImg⟩ :=
    front.runtime_general (pInit.trans (init empty)) rtPrep sub
  have hImpEq : s₁.imports = base.imports := by
    have hWith : ∀ (u : Mod) (fs : Array Fn), ({ u with functions := fs } : Mod).imports = u.imports :=
      fun _ _ => rfl
    rcases hEq with h1 | h1
    · exact congrArg Fir.Wasm.Module.imports h1
    · exact (congrArg Fir.Wasm.Module.imports h1).trans (hWith _ _)
  refine ⟨s₁, hEq, hRt₁, hImg, layout_of_shape hSub shape
    (hFree₁ fun _ mem => prepared_free mem)
    (hEm₁ fun _ mem => Stability.prepared_emitted (compileBinaryArtifact_source ok) mem) ?_
    (CompilerImports.compileBinaryArtifact_success_has_closed_encoded_module _ _ _ ok).1⟩
  intro t k idx lt
  obtain ⟨op, rfl, imp⟩ := callIndex_lt_imports_of_runtimeOnly hRt₁ idx lt
  rw [hImpEq] at imp
  exact falls op imp

/-- Existential wrapper mirroring `compiled_importless_layout` for `RuntimeOnly`
modules whose prepared user functions are unchanged by
`specializeCheckedDecrements`. -/
theorem compiled_runtime_layout
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact p entries = .ok art)
    (empty : art.source.initializers = #[])
    (rt : RuntimeOnly art.source)
    (unchanged : ∀ {d pMod},
      ResidentPanicReport.installFunctions { capacity := floorReportBytes }
        (BinaryNames.prepare art.source) = .ok (pMod, d) →
      ∀ f ∈ (BinaryNames.prepare art.source).functions,
        ResidentRelease.specializeCheckedDecrementFunction
          (ResidentCallSite.refineFunctionLocals
            (availableCallSiteRewrites (artifactFrontPolicy art entries).steps pMod) f) =
        ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites (artifactFrontPolicy art entries).steps pMod) f)
    (falls : ∀ {c : Code} {ρ : Nat → Nat} {s : Mod},
      (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ art.linked.functions, g.name = f.name) →
          ∃ g ∈ art.linked.functions, Placed c ρ f g)) →
      ∀ op, (∃ i ∈ (BinaryNames.prepare art.source).imports, i.key = .runtime op) →
        Falls (c (.runtime op)) ∧ c (.runtime op) ≠ []) :
    ∃ c ρ, Layout (BinaryNames.prepare art.source) art.linked c ρ := by
  obtain ⟨d, linked⟩ := compiled_link ok
  obtain ⟨pMod, s, install, front, c, ρ, shape⟩ := link_shape rfl linked
  exact ⟨c, ρ, layout_of_runtime_shape ok empty rt install front shape
    (unchanged install) (falls shape)⟩

/-- Existential front-end wrapper for general `RuntimeOnly` modules (including
checked-decrement specialization and optional second tail-call elimination). -/
theorem compiled_runtime_layout_front
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact p entries = .ok art)
    (empty : art.source.initializers = #[])
    (rt : RuntimeOnly art.source)
    (falls : ∀ {d : ResidentPanicReport.Descriptor} {pMod s : Mod} {c : Code} {ρ : Nat → Nat},
      ResidentPanicReport.installFunctions { capacity := floorReportBytes }
        (BinaryNames.prepare art.source) = .ok (pMod, d) →
      Front (artifactFrontPolicy art entries) pMod s →
      (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ art.linked.functions, g.name = f.name) →
          ∃ g ∈ art.linked.functions, Placed c ρ f g)) →
      ∀ op,
        (∃ i ∈ (frontUserBase (artifactFrontPolicy art entries) pMod
          (BinaryNames.prepare art.source)).imports, i.key = .runtime op) →
        Falls (c (.runtime op)) ∧ c (.runtime op) ≠ []) :
    ∃ d pMod s s₁ c ρ,
      ResidentPanicReport.installFunctions { capacity := floorReportBytes }
        (BinaryNames.prepare art.source) = .ok (pMod, d) ∧
      Front (artifactFrontPolicy art entries) pMod s ∧
      RuntimeOnly s₁ ∧
      Layout s₁ art.linked c ρ := by
  obtain ⟨d, linked⟩ := compiled_link ok
  obtain ⟨pMod, s, install, front, c, ρ, shape⟩ := link_shape rfl linked
  obtain ⟨s₁, _, hRt₁, _, hLay⟩ :=
    layout_of_runtime_front_shape ok empty rt install front shape (falls install front shape)
  exact ⟨d, pMod, s, s₁, c, ρ, install, front, hRt₁, hLay⟩

end FirTalos.Linker

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Emit
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open Fir.Wasm.Emit.BinaryNames (prepare)
open private availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker

-- Preserve the named argument `result` for existing callers.
set_option linter.unusedVariables false in
/-- Direct consumer connecting `Linker.layout_of_runtime_shape` into
`ClosedSource.binaryArtifactRefines_regular_runtime`.

Discharges the `Linker.Layout` premise for any `RuntimeOnly` regular non-void
compiled binary artifact whose prepared user functions are unchanged by
`specializeCheckedDecrements`, leaving only the explicit-`(c, ρ)` per-op
`falls` and `ResidentOperations` obligations for `HelperStays` + operation
proofs. -/
theorem binaryArtifactRefines_regular_runtime_of_shape
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {d : ResidentPanicReport.Descriptor} {pMod s : Linker.Mod}
    {code : Linker.Code} {ρ : Nat → Nat}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (install : ResidentPanicReport.installFunctions
      { capacity := floorReportBytes }
      (prepare artifact.artifact.source) = .ok (pMod, d))
    (front : Linker.Front (Linker.artifactFrontPolicy artifact.artifact entries) pMod s)
    (shape : ∀ f ∈ s.functions, Linker.Free f.name →
      code (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ artifact.artifact.linked.functions, g.name = f.name) →
        ∃ g ∈ artifact.artifact.linked.functions, Linker.Placed code ρ f g))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction
        (ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites (Linker.artifactFrontPolicy artifact.artifact entries).steps pMod) f) =
      ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites (Linker.artifactFrontPolicy artifact.artifact entries).steps pMod) f)
    (falls : ∀ op, (∃ i ∈ (prepare artifact.artifact.source).imports, i.key = .runtime op) →
      Linker.Falls (code (.runtime op)) ∧ code (.runtime op) ≠ [])
    (regular : (mod.metaOf entry).initClass = .regular)
    (result : (artifact.abi : HostedAbi).results ≠ []) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (h.artifact.symbolic = art.source →
      Renaming.Tables art.source (prepare art.source) (Fir.Wasm.Emit.BinaryNames.reference art.source) →
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      ResidentOperations art h.artifact code ρ rows hosts tgt init) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have layout := Linker.layout_of_runtime_shape ok empty runtime install front shape unchanged falls
  exact binaryArtifactRefines_regular_runtime artifact h accepted empty runtime layout regular

end FirTalos.Linking

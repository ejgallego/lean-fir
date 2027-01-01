import Fir.Compiler.LinkCoverage.ExtRuntime

/-!
# First-batch commutation

Replaying the runtime steps on a module with imported declarations
produces the same runtime helpers as the closed pass. The frame records
earlier helpers and an optional in-place provider already installed
between the rewrite probe and the remaining helper suffix.
-/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage
open Fir.Compiler.LinkCoverage
open Internal

/-! ## Section 2: `ExtPlan1Rel` & Commutation of All 14 Plan 1 Steps -/

/-- Field accessors for private emitter binding structures. -/
def rrBOp : rrRuntimeBinding → RuntimeOp | rrRuntimeBindingMk op _ _ => op
def rrBNm : rrRuntimeBinding → Name | rrRuntimeBindingMk _ nm _ => nm
def rrBFn : rrRuntimeBinding → Function | rrRuntimeBindingMk _ _ fn => fn
def rmutBOp : rmutBinding → RuntimeOp | rmutBindingMk op _ _ => op
def rmutBNm : rmutBinding → Name | rmutBindingMk _ nm _ => nm
def rmutBFn : rmutBinding → Function | rmutBindingMk _ _ fn => fn
def rctorBOp : rctorBinding → RuntimeOp | rctorBindingMk op _ _ => op
def rctorBNm : rctorBinding → Name | rctorBindingMk _ nm _ => nm
def rctorBFn : rctorBinding → Function | rctorBindingMk _ _ fn => fn
def rrcBOp : rrcBinding → RuntimeOp | rrcBindingMk op _ _ => op
def rrcBNm : rrcBinding → Name | rrcBindingMk _ nm _ => nm
def rrcBFn : rrcBinding → Function | rrcBindingMk _ _ fn => fn
def rcaBNm : rcaBinding → Name | rcaBindingMk _ nm _ => nm
def rcaBFn : rcaBinding → Function | rcaBindingMk _ _ fn => fn

theorem list_mapM_congr {ε α β : Type} {xs : List α} {f g : α → Except ε β}
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem array_mapM_congr_except {ε α β : Type} {xs : Array α} {f g : α → Except ε β}
    (h : ∀ x ∈ xs.toList, f x = g x) : xs.mapM f = xs.mapM g := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, list_mapM_congr h]

theorem array_mapM_all {ε α β : Type} {xs : Array α} {f : α → Except ε β} {P : β → Prop}
    {out : Array β} (hStep : ∀ a ∈ xs.toList, ∀ b, f a = .ok b → P b)
    (hOk : xs.mapM f = .ok out) : ∀ b ∈ out.toList, P b := by
  rw [Array.mapM_eq_mapM_toList] at hOk
  have go : ∀ (ls : List α) (os : List β), (∀ a ∈ ls, ∀ b, f a = .ok b → P b) →
      ls.mapM f = .ok os → ∀ b ∈ os, P b := by
    intro ls; induction ls with
    | nil => intro os _ h; simp [pure, Except.pure] at h; subst h; intro _ hb; cases hb
    | cons a tl ih =>
        intro os hS h; rw [List.mapM_cons] at h
        obtain ⟨b, hB, h⟩ := except_bind_eq_ok h
        obtain ⟨bs, hBs, h⟩ := except_bind_eq_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro z hz; rcases List.mem_cons.mp hz with rfl | hIn
        · exact hS a List.mem_cons_self z hB
        · exact ih bs (fun w hw => hS w (List.mem_cons_of_mem _ hw)) hBs z hIn
  cases hL : xs.toList.mapM f with
  | error _ => rw [hL] at hOk; cases hOk
  | ok os => rw [hL] at hOk; simp [Functor.map, Except.map] at hOk; subst hOk; exact go xs.toList os hStep hL

theorem rtImpsAllRt_mapIdx (ops : Array RuntimeOp) :
    ∀ imp ∈ (ops.mapIdx runtimeImport).toList, ∃ op, imp.key = .runtime op := by
  intro imp himp
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
  exact ⟨ops[i]'(by simpa using hi), by simp [runtimeImport]⟩

theorem except_bind_mapM_congr {ε α β γ : Type}
    {xs : Array α} {fA fB : α → Except ε β} {k : Array β → Except ε γ} {bs : Array β}
    (hB : xs.mapM fB = .ok bs) (hCon : ∀ a ∈ xs.toList, fA a = fB a) :
    (xs.mapM fA >>= k) = k bs := by
  rw [array_mapM_congr_except hCon, hB]; rfl

theorem array_mapIdxM_congr_except {ε α β : Type} {xs : Array α} {f g : Nat → α → Except ε β}
    (h : ∀ i (hi : i < xs.size), f i xs[i] = g i xs[i]) : xs.mapIdxM f = xs.mapIdxM g := by
  unfold Array.mapIdxM Array.mapFinIdxM
  have go : ∀ (k n : Nat) (hkn : n + k = xs.size) (acc : Array β),
      Array.mapFinIdxM.map xs (fun i a _ => f i a) k n (by omega) acc =
      Array.mapFinIdxM.map xs (fun i a _ => g i a) k n (by omega) acc := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
        intro n hkn acc
        unfold Array.mapFinIdxM.map
        simp only [Bind.bind, Except.bind]
        rw [h n (by omega)]
        cases g n xs[n] with
        | error _ => rfl
        | ok y => exact ih (n + 1) (by omega) (acc.push y)
  exact go xs.size 0 (Nat.zero_add _) _

theorem except_bind_mapIdxM_congr {ε α β γ : Type}
    {xs : Array α} {fA fB : Nat → α → Except ε β} {k : Array β → Except ε γ} {bs : Array β}
    (hB : xs.mapIdxM fB = .ok bs) (hCon : ∀ i (hi : i < xs.size), fA i xs[i] = fB i xs[i]) :
    (xs.mapIdxM fA >>= k) = k bs := by
  rw [array_mapIdxM_congr_except hCon, hB]; rfl

theorem array_forIn_congr_except {ε α β : Type} {xs : Array α} {init : β}
    {f g : α → β → Except ε (ForInStep β)}
    (h : ∀ x ∈ xs.toList, ∀ s, f x s = g x s) :
    ForIn.forIn (m := Except ε) xs init f = ForIn.forIn (m := Except ε) xs init g := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  have go : ∀ (ls : List α) (s : β), (∀ x ∈ ls, ∀ t, f x t = g x t) →
      ForIn.forIn (m := Except ε) ls s f = ForIn.forIn (m := Except ε) ls s g := by
    intro ls; induction ls with
    | nil => intro _ _; rfl
    | cons a tl ih =>
        intro s hs; rw [List.forIn_cons, List.forIn_cons, hs a List.mem_cons_self s]
        cases g a s with
        | error _ => rfl
        | ok st => cases st with | done _ => rfl | yield s' => exact ih s' fun y hy => hs y (List.mem_cons_of_mem _ hy)
  exact go xs.toList init h

theorem except_bind_forIn_congr {ε α β γ : Type}
    {xs : Array α} {init : β} {fA fB : α → β → Except ε (ForInStep β)} {k : β → Except ε γ} {out : β}
    (hB : ForIn.forIn (m := Except ε) xs init fB = .ok out)
    (hCon : ∀ x ∈ xs.toList, ∀ s, fA x s = fB x s) :
    (ForIn.forIn (m := Except ε) xs init fA >>= k) = k out := by
  rw [array_forIn_congr_except hCon, hB]; rfl

theorem except_bind_ok {ε α β : Type} {a : α} {f : α → Except ε β} : (Except.ok a >>= f) = f a := rfl
theorem except_bind_error {ε α β : Type} {e : ε} {f : α → Except ε β} : (Except.error e >>= f) = Except.error e := rfl
theorem except_pure_eq {ε α : Type} {a : α} : (pure a : Except ε α) = Except.ok a := rfl

theorem addUnique_mem_or (es : Array Name) (nm e : Name)
    (h : e ∈ (Fir.Wasm.addUnique es nm).toList) : e ∈ es.toList ∨ e = nm := by
  unfold Fir.Wasm.addUnique at h
  split at h
  · exact Or.inl h
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at h; exact h

theorem foldl_addUnique_mem_or {α : Type} (xs : List α) (f : α → Name) (acc : Array Name) (e : Name)
    (h : e ∈ (xs.foldl (fun es x => Fir.Wasm.addUnique es (f x)) acc).toList) :
    e ∈ acc.toList ∨ ∃ x ∈ xs, e = f x := by
  induction xs generalizing acc with
  | nil => exact Or.inl h
  | cons a tl ih =>
      rw [List.foldl_cons] at h
      rcases ih _ h with hA | ⟨x, hx, rfl⟩
      · rcases addUnique_mem_or acc (f a) e hA with hOld | rfl
        · exact Or.inl hOld
        · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

theorem rcsInstructionCalls_false_of_noRuntimeOp (op : RuntimeOp) (x : Instruction)
    (hNo : NoRuntimeOpInstr x) : rcsInstructionCalls (.runtime op) x = false := by
  induction hSz : sizeOf x using Nat.strongRecOn generalizing x with
  | _ sz ih =>
      subst hSz; cases x with
      | call t =>
          cases t with
          | runtime _ => simp [NoRuntimeOpInstr] at hNo
          | declaration _ => unfold rcsInstructionCalls; rfl
      | block l b =>
          simp only [NoRuntimeOpInstr] at hNo
          unfold rcsInstructionCalls; rw [List.any_eq_false]
          intro y hy
          rw [ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) y (hNo y hy) rfl]; decide
      | loop l b =>
          simp only [NoRuntimeOpInstr] at hNo
          unfold rcsInstructionCalls; rw [List.any_eq_false]
          intro y hy
          rw [ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) y (hNo y hy) rfl]; decide
      | ifElse t e =>
          simp only [NoRuntimeOpInstr] at hNo
          unfold rcsInstructionCalls
          have hT : t.any (rcsInstructionCalls (.runtime op)) = false := by
            rw [List.any_eq_false]; intro y hy
            rw [ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) y (hNo.1 y hy) rfl]; decide
          have hE : e.any (rcsInstructionCalls (.runtime op)) = false := by
            rw [List.any_eq_false]; intro y hy
            rw [ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) y (hNo.2 y hy) rfl]; decide
          simp [hT, hE]
      | _ => unfold rcsInstructionCalls; rfl

/-- Bisimulation relation between the real Plan-1 probe module `pmA` (carrying `extImps`
in `imports` and `extBlocks` appended to `probe.body`) and the stubbed Plan-1 probe
module `pmB` (carrying `skelStubs` in `functions` and no external imports). -/
structure ExtPlan1Rel (extImps : Array Fir.Wasm.Import) (skelSrc skelStubs : Array Function)
    (extBlocks : List Instruction) (fr : TagCoverage.Frame) (pmA pmB : Fir.Wasm.Module) : Type where
  probeB : Function
  newFns : Array Function
  rtImps : Array Fir.Wasm.Import
  rtImpsAllRt : ∀ imp ∈ rtImps.toList, ∃ op, imp.key = .runtime op
  probeName : probeB.name = rlRewriteProbeName
  probeSafe : NumericRefinement.Probe probeB.body
  fnsB : pmB.functions = skelSrc ++ skelStubs ++ #[probeB] ++ fr.earlier ++ newFns
  fnsA : pmA.functions = skelSrc ++ #[{ probeB with body := probeB.body ++ extBlocks }] ++ fr.actual ++ newFns
  impsB : pmB.imports = rtImps
  impsA : pmA.imports = rtImps ++ extImps
  rtEq : pmA.runtimeOperations = pmB.runtimeOperations
  expEq : pmA.exports = pmB.exports
  globEq : pmA.globals = pmB.globals
  initEq : pmA.initializers = pmB.initializers
  memEq : pmA.memory = pmB.memory
  dataEq : pmA.dataSegments = pmB.dataSegments
  cdEq : pmA.closureDispatch = pmB.closureDispatch
  cdescEq : pmA.closureDescriptors = pmB.closureDescriptors

/-- Side-conditions on `extImps`, `skelSrc`, `skelStubs`, `extBlocks` for Plan 1 commutation. -/
structure ExtPlan1Context (extImps : Array Fir.Wasm.Import) (skelSrc skelStubs : Array Function)
    (extBlocks : List Instruction) : Prop where
  extValid : ValidExtImps extImps
  extSafe : ∀ imp ∈ extImps.toList, ∀ d, imp.declaration? = some d → coreFamilyOfName d = 0
  skelSrcEmpty : ∀ f ∈ skelSrc.toList, f.body = []
  skelStubsEmpty : ∀ f ∈ skelStubs.toList, f.body = []
  skelStubsZero : ∀ f ∈ skelStubs.toList, coreFamilyOfName f.name = 0
  extBlocksNoRt : ∀ x ∈ extBlocks, NoRuntimeOpInstr x

section ExtRelHelpers

variable {fr : TagCoverage.Frame}

variable {extImps : Array Fir.Wasm.Import} {skelSrc skelStubs : Array Function} {extBlocks : List Instruction}

theorem extRel_any_fn_eq (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB : Fir.Wasm.Module} (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    {nm : Name} (hPos : 1 ≤ coreFamilyOfName nm) :
    pmA.functions.any (·.name == nm) = pmB.functions.any (·.name == nm) := by
  have hStubFalse : skelStubs.any (·.name == nm) = false := by
    rw [Array.any_eq_false]
    intro i hi hEq
    have hZ := hCtx.skelStubsZero skelStubs[i] (Array.getElem_mem_toList hi)
    rw [beq_iff_eq.mp hEq] at hZ; omega
  rw [hRel.fnsA, hRel.fnsB]
  simp only [Array.any_append, hStubFalse, Bool.or_false, fr.any hPos]
  simp only [← Array.any_toList, List.any_cons, List.any_nil]

theorem extRel_find_fn_eq (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB : Fir.Wasm.Module} (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    {nm : Name} (hPos : 1 ≤ coreFamilyOfName nm) :
    pmA.functions.find? (·.name == nm) = pmB.functions.find? (·.name == nm) := by
  have hStubNone : skelStubs.toList.find? (·.name == nm) = none := by
    rw [List.find?_eq_none]
    intro f hf hEq
    have hZ := hCtx.skelStubsZero f hf
    rw [beq_iff_eq.mp hEq] at hZ; omega
  have hProbeNe : (hRel.probeB.name == nm) = false := by
    rw [hRel.probeName]
    have hZ : coreFamilyOfName rlRewriteProbeName = 0 := by decide +kernel
    exact beq_false_of_ne (fun h => by rw [h] at hZ; omega)
  rw [← Array.find?_toList, ← Array.find?_toList, hRel.fnsA, hRel.fnsB]
  simp only [Array.toList_append, List.find?_append, hStubNone, Option.or_none, fr.find hPos]
  cases skelSrc.toList.find? (·.name == nm) with
  | some f => rfl
  | none =>
      simp only [Option.none_or, List.find?_cons, List.find?_nil, hProbeNe]

theorem extRel_any_imp_eq (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB : Fir.Wasm.Module} (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    {nm : Name} (hPos : 1 ≤ coreFamilyOfName nm) :
    pmA.imports.any (·.declaration? == some nm) = false ∧
    pmB.imports.any (·.declaration? == some nm) = false := by
  have hRtFalse : hRel.rtImps.any (·.declaration? == some nm) = false := by
    rw [Array.any_eq_false]; intro i hi
    obtain ⟨op, hK⟩ := hRel.rtImpsAllRt hRel.rtImps[i] (Array.getElem_mem_toList hi)
    simp [Fir.Wasm.Import.declaration?, hK]
  have hExtFalse : extImps.any (·.declaration? == some nm) = false := by
    rw [Array.any_eq_false]; intro i hi hB
    have hS := hCtx.extSafe extImps[i] (Array.getElem_mem_toList hi) nm (beq_iff_eq.mp hB)
    omega
  rw [hRel.impsA, hRel.impsB]
  exact ⟨by simp [hRtFalse, hExtFalse], hRtFalse⟩

theorem extRel_filter_ext_imps (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB : Fir.Wasm.Module} (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB) :
    pmA.imports.filter (·.operation?.isNone) = extImps ∧
    pmB.imports.filter (·.operation?.isNone) = #[] := by
  have hRt : hRel.rtImps.filter (·.operation?.isNone) = #[] := by
    rw [Array.filter_eq_empty_iff]; intro imp himp
    obtain ⟨op, hK⟩ := hRel.rtImpsAllRt imp (Array.mem_toList_iff.mpr himp)
    simp [Fir.Wasm.Import.operation?, hK]
  have hExt : extImps.filter (·.operation?.isNone) = extImps := by
    rw [Array.filter_eq_self]
    intro imp himp
    rw [hCtx.extValid.allOpNone imp (Array.mem_toList_iff.mpr himp)]; rfl
  rw [hRel.impsA, hRel.impsB, Array.filter_append (by rw [Array.size_append]), hRt, Array.empty_append, hExt]
  exact ⟨rfl, rfl⟩

theorem extRel_impSet_contains_false (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB : Fir.Wasm.Module} (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    (capA capB : Nat) {nm : Name} (hPos : 1 ≤ coreFamilyOfName nm) :
    (pmA.imports.foldl (init := Std.HashSet.emptyWithCapacity capA) fun decls imp =>
      match imp.declaration? with | some n => decls.insert n | none => decls).contains nm = false ∧
    (pmB.imports.foldl (init := Std.HashSet.emptyWithCapacity capB) fun decls imp =>
      match imp.declaration? with | some n => decls.insert n | none => decls).contains nm = false := by
  have hGo : ∀ (xs : List Fir.Wasm.Import) (acc : Std.HashSet Name),
      acc.contains nm = false →
      (∀ imp ∈ xs, imp.declaration? ≠ some nm) →
      (xs.foldl (fun decls imp => match imp.declaration? with | some n => decls.insert n | none => decls) acc).contains nm = false := by
    intro xs; induction xs with
    | nil => intro acc h _; exact h
    | cons a tl ih =>
        intro acc hA hXs
        rw [List.foldl_cons]
        apply ih _ _ (fun y hy => hXs y (List.mem_cons_of_mem _ hy))
        cases hD : a.declaration? with
        | none => exact hA
        | some d =>
            have hNe : d ≠ nm := fun h => hXs a List.mem_cons_self (h ▸ hD)
            simp [Std.HashSet.contains_insert, beq_false_of_ne hNe, hA]
  have ⟨hAnyA, hAnyB⟩ := extRel_any_imp_eq hCtx hRel hPos
  have hNoneOfAny : ∀ (arr : Array Fir.Wasm.Import), arr.any (·.declaration? == some nm) = false →
      ∀ imp ∈ arr.toList, imp.declaration? ≠ some nm := by
    intro arr hA imp himp hEq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    have := (Array.any_eq_false.mp hA) i (by simpa using hi)
    rw [Array.getElem_toList] at hEq
    exact this (by simp [hEq])
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact ⟨hGo _ _ (by simp) (hNoneOfAny _ hAnyA), hGo _ _ (by simp) (hNoneOfAny _ hAnyB)⟩

theorem extRel_impSet_contains_false_left (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB : Fir.Wasm.Module} (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    (capA : Nat) {nm : Name} (hPos : 1 ≤ coreFamilyOfName nm)
    {f : Std.HashSet Name → Fir.Wasm.Import → Std.HashSet Name}
    (hf : ∀ s imp, f s imp = match imp.declaration? with | some n => s.insert n | none => s) :
    (pmA.imports.foldl (init := Std.HashSet.emptyWithCapacity capA) f).contains nm = false := by
  have hEq : f = fun decls imp => match imp.declaration? with | some n => decls.insert n | none => decls := by
    funext s imp; exact hf s imp
  rw [hEq]; exact (extRel_impSet_contains_false hCtx hRel capA 0 hPos).1

theorem extRel_impSet_contains_false_right (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB : Fir.Wasm.Module} (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    (capB : Nat) {nm : Name} (hPos : 1 ≤ coreFamilyOfName nm)
    {f : Std.HashSet Name → Fir.Wasm.Import → Std.HashSet Name}
    (hf : ∀ s imp, f s imp = match imp.declaration? with | some n => s.insert n | none => s) :
    (pmB.imports.foldl (init := Std.HashSet.emptyWithCapacity capB) f).contains nm = false := by
  have hEq : f = fun decls imp => match imp.declaration? with | some n => decls.insert n | none => decls := by
    funext s imp; exact hf s imp
  rw [hEq]; exact (extRel_impSet_contains_false hCtx hRel 0 capB hPos).2

theorem extRel_fnSet_contains_eq (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB : Fir.Wasm.Module} (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    (capA capB : Nat) {nm : Name} (hPos : 1 ≤ coreFamilyOfName nm) :
    (pmA.functions.foldl (init := Std.HashSet.emptyWithCapacity capA) fun s f => s.insert f.name).contains nm =
    (pmB.functions.foldl (init := Std.HashSet.emptyWithCapacity capB) fun s f => s.insert f.name).contains nm := by
  have hFoldIff : ∀ (xs : List Function) (acc : Std.HashSet Name),
      (xs.foldl (fun s f => s.insert f.name) acc).contains nm = true ↔
        acc.contains nm = true ∨ nm ∈ xs.map (·.name) := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons a tl ih =>
        intro acc; rw [List.foldl_cons, ih]
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.map_cons, List.mem_cons]
        constructor
        · rintro ((rfl | hAcc) | hTl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hAcc
          · exact Or.inr (Or.inr hTl)
        · rintro (hAcc | rfl | hTl)
          · exact Or.inl (Or.inr hAcc)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hTl
  rw [Bool.eq_iff_iff, ← Array.foldl_toList, ← Array.foldl_toList, hFoldIff, hFoldIff]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, false_or]
  have hAny := extRel_any_fn_eq hCtx hRel hPos
  have hMemIff : ∀ (arr : Array Function), nm ∈ arr.toList.map (·.name) ↔ arr.any (·.name == nm) = true := by
    intro arr; rw [← Array.any_toList, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, beq_self_eq_true _⟩
    · rintro ⟨f, hf, hB⟩; exact ⟨f, hf, beq_iff_eq.mp hB⟩
  rw [hMemIff, hMemIff, hAny]

theorem extRel_fnMap_get_eq (fr : TagCoverage.Frame) (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    (probeB : Function) (newFns : Array Function)
    (hProbeNm : probeB.name = rlRewriteProbeName)
    (capA capB : Nat) {nm : Name} (hPos : 1 ≤ coreFamilyOfName nm) :
    ((skelSrc ++ #[{ probeB with body := probeB.body ++ extBlocks }] ++ fr.actual ++ newFns).foldl
      (init := Std.HashMap.emptyWithCapacity capA) fun (byName : Std.HashMap Name Function) (f : Function) => byName.insert f.name f).get? nm =
    ((skelSrc ++ skelStubs ++ #[probeB] ++ fr.earlier ++ newFns).foldl
      (init := Std.HashMap.emptyWithCapacity capB) fun (byName : Std.HashMap Name Function) (f : Function) => byName.insert f.name f).get? nm := by
  have hStep : ∀ (fs : List Function) (m1 m2 : Std.HashMap Name Function),
      m1.get? nm = m2.get? nm →
      (fs.foldl (fun byName f => byName.insert f.name f) m1).get? nm =
      (fs.foldl (fun byName f => byName.insert f.name f) m2).get? nm := by
    intro fs; induction fs with
    | nil => intro _ _ h; exact h
    | cons a tl ih =>
        intro m1 m2 h
        rw [List.foldl_cons, List.foldl_cons]
        apply ih
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?,
          Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
        by_cases hE : (a.name == nm) = true
        · simp [hE]
        · simp [hE, ← Std.HashMap.get?_eq_getElem?, h]
  have hSkip : ∀ (fs : List Function) (m : Std.HashMap Name Function),
      (∀ f ∈ fs, f.name ≠ nm) →
      (fs.foldl (fun byName f => byName.insert f.name f) m).get? nm = m.get? nm := by
    intro fs; induction fs with
    | nil => intro _ _; rfl
    | cons a tl ih =>
        intro m hNe
        rw [List.foldl_cons, ih _ (fun x hx => hNe x (List.mem_cons_of_mem _ hx))]
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?,
          Std.HashMap.getElem?_insert, beq_false_of_ne (hNe a List.mem_cons_self)]
        simp
  have hProbeNe : probeB.name ≠ nm := by
    rw [hProbeNm]; intro h; have hZ : coreFamilyOfName rlRewriteProbeName = 0 := by decide +kernel
    rw [h] at hZ; omega
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  simp only [Array.toList_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  apply hStep newFns.toList
  rw [TagCoverage.Frame.actual, Array.toList_append, List.foldl_append,
    hSkip fr.extra.toList _ (fun f hf eq => by
      have z := fr.extraZero f hf
      rw [eq] at z
      omega)]
  apply hStep fr.earlier.toList
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?,
    Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, beq_false_of_ne hProbeNe]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]
  rw [hSkip skelStubs.toList _ (fun f hf hEq => by have hZ := hCtx.skelStubsZero f hf; rw [hEq] at hZ; omega)]
  exact hStep skelSrc.toList _ _ (by simp [Std.HashMap.get?_eq_getElem?])

theorem extRel_collectRuntimeOps_eq (fr : TagCoverage.Frame) (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    (probeB : Function) (newFns : Array Function) :
    collectRuntimeOps (skelSrc ++ #[{ probeB with body := probeB.body ++ extBlocks }] ++ fr.actual ++ newFns) =
    collectRuntimeOps (skelSrc ++ skelStubs ++ #[probeB] ++ fr.earlier ++ newFns) := by
  have hEmptyFns : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fs, f.body = []) →
      fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) st = st := by
    intro fs; induction fs with
    | nil => intro st _; rfl
    | cons a tl ih =>
        intro st hE
        rw [List.foldl_cons, hE a List.mem_cons_self]
        exact ih st fun x hx => hE x (List.mem_cons_of_mem _ hx)
  unfold collectRuntimeOps collectRuntimeOpsFrom; dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  simp only [List.foldl_nil, Array.toList_append, List.foldl_append, List.foldl_cons]
  rw [hEmptyFns skelStubs.toList _ hCtx.skelStubsEmpty,
    collectRuntimeOps_noRuntimeOp_foldl extBlocks _ hCtx.extBlocksNoRt,
    fr.inert.fold, fr.earlierNR.fold]
  have hEmptyInit : ∀ (n1 n2 : Nat) (op : RuntimeOp),
      (Std.HashSet.emptyWithCapacity n1 : Std.HashSet RuntimeOp).contains op =
      (Std.HashSet.emptyWithCapacity n2 : Std.HashSet RuntimeOp).contains op :=
    fun _ _ _ => by rw [Std.HashSet.contains_emptyWithCapacity, Std.HashSet.contains_emptyWithCapacity]
  have hP := collectRuntimeOps_foldl_equiv (skelSrc.toList ++ [probeB] ++ newFns.toList)
    ((#[] : Array RuntimeOp), (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + (skelSrc ++ #[{ probeB with body := probeB.body ++ extBlocks }] ++ fr.actual ++ newFns).size) : Std.HashSet RuntimeOp))
    ((#[] : Array RuntimeOp), (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + (skelSrc ++ skelStubs ++ #[probeB] ++ fr.earlier ++ newFns).size) : Std.HashSet RuntimeOp))
    rfl (hEmptyInit _ _)
  have hP1 := hP.1
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil] at hP1
  exact hP1

/-- Helper: mapping a pure `.runtime`-only body rewrite across `pmA.functions` vs `pmB.functions`. -/
theorem extRel_map_rtRewrite (fr : TagCoverage.Frame) (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    (probeB : Function) (newFns : Array Function)
    {lookup : RuntimeOp → Option Name}
    (rwInstr : Instruction → Instruction)
    (hRtMap : IsRuntimeCallMap lookup rwInstr) :
    ((skelSrc ++ #[{ probeB with body := probeB.body ++ extBlocks }] ++ fr.actual ++ newFns).map fun (f : Function) =>
      { f with body := f.body.map rwInstr }) =
      skelSrc ++ #[{ probeB with body := probeB.body.map rwInstr ++ extBlocks }] ++ fr.actual ++
        (newFns.map fun (f : Function) => { f with body := f.body.map rwInstr }) ∧
    ((skelSrc ++ skelStubs ++ #[probeB] ++ fr.earlier ++ newFns).map fun (f : Function) =>
      { f with body := f.body.map rwInstr }) =
      skelSrc ++ skelStubs ++ #[{ probeB with body := probeB.body.map rwInstr }] ++ fr.earlier ++
        (newFns.map fun (f : Function) => { f with body := f.body.map rwInstr }) := by
  have hIdEmpty : ∀ (fs : Array Function), (∀ f ∈ fs.toList, f.body = []) →
      (fs.map fun (f : Function) => { f with body := f.body.map rwInstr }) = fs := by
    intro fs hE; apply Array.ext (by simp)
    intro i h1 h2; simp only [Array.getElem_map]
    have hB : fs[i].body = [] := hE fs[i] (Array.getElem_mem_toList h2)
    have hExtF : ∀ (g : Function), g.body = [] → { g with body := g.body.map rwInstr } = g := by
      intro ⟨n, p, r, l, b⟩ hb; dsimp only at hb; subst hb; rfl
    exact hExtF fs[i] hB
  have hExtId : extBlocks.map rwInstr = extBlocks :=
    noRuntimeOp_map_runtimeCallMap_id lookup rwInstr hRtMap extBlocks hCtx.extBlocksNoRt
  constructor
  · simp only [Array.map_append, fr.inert.map _ (noRuntimeOp_map_runtimeCallMap_id lookup rwInstr hRtMap),
      hIdEmpty skelSrc hCtx.skelSrcEmpty]
    congr 1; congr 1; congr 1
    apply Array.ext'
    simp [List.map_append, hExtId]
  · simp only [Array.map_append, fr.earlierNR.map _ (noRuntimeOp_map_runtimeCallMap_id lookup rwInstr hRtMap), hIdEmpty skelSrc hCtx.skelSrcEmpty, hIdEmpty skelStubs hCtx.skelStubsEmpty]
    congr 1; congr 1; congr 1; apply Array.ext'; simp

/-- Commutation for `ResidentRuntime.internalizeOperationsUnchecked` (used by `.readProjections`,
`.closureProjections`, and `.closureMatches`). -/
theorem extPlan1Rel_rrInternalizeOpsUnchecked
    (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB pmB' : Fir.Wasm.Module}
    (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    (bindings : Array rrRuntimeBinding)
    (hBindPos : ∀ b ∈ bindings.toList, 1 ≤ coreFamilyOfName (rrBNm b))
    (hOkB : rrInternalizeOpsUnchecked bindings pmB = .ok pmB') :
    ∃ pmA', rrInternalizeOpsUnchecked bindings pmA = .ok pmA' ∧
      Nonempty (ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA' pmB') ∧
      (∀ e ∈ pmB'.exports.toList, e ∈ pmB.exports.toList ∨ 1 ≤ coreFamilyOfName e) := by
  unfold rrInternalizeOpsUnchecked at hOkB ⊢
  by_cases hEmpty : bindings.isEmpty = true
  · simp only [hEmpty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hOkB ⊢
    subst hOkB; exact ⟨pmA, rfl, ⟨hRel⟩, fun _ h => Or.inl h⟩
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hOkB ⊢
    -- Step 1: the validation `forIn` over `bindings` agrees on `pmA` and `pmB`!
    obtain ⟨u, hL1B, hOkB⟩ := except_bind_eq_ok hOkB
    rw [except_bind_forIn_congr hL1B (fun b hb _ => by
      have hP := hBindPos b hb
      cases b with | mk op nm fn =>
        dsimp only [rrBNm] at hP ⊢
        rw [hRel.rtEq, extRel_impSet_contains_false_left hCtx hRel pmA.imports.size hP,
          extRel_impSet_contains_false_right hCtx hRel pmB.imports.size hP]
        · intro s imp; cases imp.declaration? <;> rfl
        · intro s imp; cases imp.declaration? <;> rfl)]
    rw [hRel.memEq]
    have hCore : ∀ (mem : MemoryDecl) (names : Std.HashMap RuntimeOp Name),
        let rewB := pmB.functions.map fun function =>
          { function with body := function.body.map (rrRewriteRuntimeInstrBatch names) }
        let rewA := pmA.functions.map fun function =>
          { function with body := function.body.map (rrRewriteRuntimeInstrBatch names) }
        ∀ (outB : Array Function × Std.HashMap Name Function × Array Function)
          (expsOut : Array Name × Std.HashSet Name),
        ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings
          (rewB, rewB.foldl (init := Std.HashMap.emptyWithCapacity (rewB.size + bindings.size))
            fun byName function => byName.insert function.name function, #[])
          (fun binding st =>
            match st.2.1.get? (rrBNm binding) with
            | none => pure (.yield (st.1.push (rrBFn binding), st.2.1.insert (rrBNm binding) (rrBFn binding), st.2.2.push (rrBFn binding)))
            | some existing =>
                if existing == rrBFn binding then pure (.yield st)
                else throw (.reservedDeclaration (rrBNm binding))) = .ok outB →
        ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings
          (pmB.exports, pmB.exports.foldl
            (init := Std.HashSet.emptyWithCapacity (pmB.exports.size + bindings.size)) fun s n => s.insert n)
          (fun b st => if st.2.contains (rrBNm b) then pure (.yield st)
            else pure (.yield (st.1.push (rrBNm b), st.2.insert (rrBNm b)))) = .ok expsOut →
        pmB' = {
          pmB with
          functions := outB.1
          runtimeOperations := updateRuntimeOps pmB.runtimeOperations (bindings.map rrBOp) outB.2.2
          imports := (updateRuntimeOps pmB.runtimeOperations (bindings.map rrBOp) outB.2.2).mapIdx runtimeImport ++
            pmB.imports.filter (·.operation?.isNone)
          exports := expsOut.1
          memory := some mem } →
        ∃ (outA : Array Function × Std.HashMap Name Function × Array Function),
          ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings
            (rewA, rewA.foldl (init := Std.HashMap.emptyWithCapacity (rewA.size + bindings.size))
              fun byName function => byName.insert function.name function, #[])
            (fun binding st =>
              match st.2.1.get? (rrBNm binding) with
              | none => pure (.yield (st.1.push (rrBFn binding), st.2.1.insert (rrBNm binding) (rrBFn binding), st.2.2.push (rrBFn binding)))
              | some existing =>
                  if existing == rrBFn binding then pure (.yield st)
                  else throw (.reservedDeclaration (rrBNm binding))) = .ok outA ∧
          outA.2.2 = outB.2.2 ∧
          Nonempty (ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr {
            pmA with
            functions := outA.1
            runtimeOperations := updateRuntimeOps pmA.runtimeOperations (bindings.map rrBOp) outA.2.2
            imports := (updateRuntimeOps pmA.runtimeOperations (bindings.map rrBOp) outA.2.2).mapIdx runtimeImport ++
              pmA.imports.filter (·.operation?.isNone)
            exports := expsOut.1
            memory := some mem } pmB') ∧
          (∀ e ∈ pmB'.exports.toList, e ∈ pmB.exports.toList ∨ 1 ≤ coreFamilyOfName e) := by
      intro mem names rewB rewA outB expsOut hL2B hExpOut hEqB
      have hMap := extRel_map_rtRewrite fr hCtx hRel.probeB hRel.newFns
        (rrRewriteRuntimeInstrBatch names) (instruction_mapCalls_isRuntimeCallMap names.get?)
      let probeB' : Function := { hRel.probeB with body := hRel.probeB.body.map (rrRewriteRuntimeInstrBatch names) }
      let newFns0 := hRel.newFns.map fun f => { f with body := f.body.map (rrRewriteRuntimeInstrBatch names) }
      have hFnsA0 : rewA = skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0 := by
        dsimp only [rewA]; rw [hRel.fnsA]; exact hMap.1
      have hFnsB0 : rewB = skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0 := by
        dsimp only [rewB]; rw [hRel.fnsB]; exact hMap.2
      have hLoop2' : ∀ (ls : List rrRuntimeBinding)
          (tail : Array Function)
          (mA mB : Std.HashMap Name Function)
          (added : Array Function)
          (outB : Array Function × Std.HashMap Name Function × Array Function),
          (∀ b ∈ ls, 1 ≤ coreFamilyOfName (rrBNm b)) →
          (∀ nm, 1 ≤ coreFamilyOfName nm → mA.get? nm = mB.get? nm) →
          ForIn.forIn (m := Except ResidentRuntime.LinkError) ls
            (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail, mB, added)
            (fun b st =>
              match st.2.1.get? (rrBNm b) with
              | none => pure (.yield (st.1.push (rrBFn b), st.2.1.insert (rrBNm b) (rrBFn b), st.2.2.push (rrBFn b)))
              | some existing =>
                  if existing == rrBFn b then pure (.yield st)
                  else throw (.reservedDeclaration (rrBNm b))) = .ok outB →
          ∃ (tail' : Array Function) (mA' : Std.HashMap Name Function),
            outB.1 = skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail' ∧
            ForIn.forIn (m := Except ResidentRuntime.LinkError) ls
              (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail, mA, added)
              (fun b st =>
                match st.2.1.get? (rrBNm b) with
                | none => pure (.yield (st.1.push (rrBFn b), st.2.1.insert (rrBNm b) (rrBFn b), st.2.2.push (rrBFn b)))
                | some existing =>
                    if existing == rrBFn b then pure (.yield st)
                    else throw (.reservedDeclaration (rrBNm b))) =
              .ok (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail', mA', outB.2.2) := by
        intro ls; induction ls with
        | nil =>
            intro tail mA mB added outB _ _ hB
            simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hB ⊢
            subst hB; exact ⟨tail, mA, rfl, rfl⟩
        | cons b tl ih =>
            intro tail mA mB added outB hPos hMapEq hB
            rw [List.forIn_cons] at hB ⊢
            have hG := hMapEq (rrBNm b) (hPos b List.mem_cons_self)
            rw [hG]
            cases hMb : mB.get? (rrBNm b) with
            | none =>
                rw [hMb] at hB
                simp only [Bind.bind, Except.bind, pure, Except.pure] at hB ⊢
                have hPushB : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail).push (rrBFn b) =
                    skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ (tail.push (rrBFn b)) := by
                  simp only [Array.push_eq_append, Array.append_assoc]
                have hPushA : (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail).push (rrBFn b) =
                    skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ (tail.push (rrBFn b)) := by
                  simp only [Array.push_eq_append, Array.append_assoc]
                rw [hPushB] at hB; rw [hPushA]
                exact ih (tail.push (rrBFn b)) (mA.insert (rrBNm b) (rrBFn b)) (mB.insert (rrBNm b) (rrBFn b))
                  (added.push (rrBFn b)) outB
                  (fun x hx => hPos x (List.mem_cons_of_mem _ hx))
                  (fun nm hnm => by
                    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?,
                      Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
                    cases hE : (rrBNm b == nm)
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [← Std.HashMap.get?_eq_getElem?, ← Std.HashMap.get?_eq_getElem?, hMapEq nm hnm]
                    · simp only [↓reduceIte]) hB
            | some existing =>
                rw [hMb] at hB
                by_cases hEq : (existing == rrBFn b) = true
                · simp only [hEq, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hB ⊢
                  exact ih tail mA mB added outB
                    (fun x hx => hPos x (List.mem_cons_of_mem _ hx)) hMapEq hB
                · simp only [hEq, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hB
                  cases hB
      rw [hFnsB0, ← Array.forIn_toList] at hL2B
      obtain ⟨tail', mA', hOutB1, hL2A⟩ := hLoop2' bindings.toList newFns0 _ _ #[] outB hBindPos
        (fun nm hnm => extRel_fnMap_get_eq fr hCtx probeB' newFns0 hRel.probeName _ _ hnm) hL2B
      have ⟨hExtA, hExtB⟩ := extRel_filter_ext_imps hCtx hRel
      have hRtAll : ∀ imp ∈ ((updateRuntimeOps pmB.runtimeOperations (bindings.map rrBOp) outB.2.2).mapIdx runtimeImport).toList,
          ∃ op, imp.key = .runtime op := rtImpsAllRt_mapIdx _
      have hExpOrig : ∀ e ∈ expsOut.1.toList, e ∈ pmB.exports.toList ∨ 1 ≤ coreFamilyOfName e := by
        have hGo : ∀ (ls : List rrRuntimeBinding) (es : Array Name) (seen : Std.HashSet Name)
            (out : Array Name × Std.HashSet Name) (e : Name),
            (∀ b ∈ ls, 1 ≤ coreFamilyOfName (rrBNm b)) →
            ForIn.forIn (m := Except ResidentRuntime.LinkError) ls (es, seen) (fun b st =>
              if st.2.contains (rrBNm b) then pure (.yield st)
              else pure (.yield (st.1.push (rrBNm b), st.2.insert (rrBNm b)))) = .ok out →
            e ∈ out.1.toList →
            e ∈ es.toList ∨ 1 ≤ coreFamilyOfName e := by
          intro ls; induction ls with
          | nil =>
              intro es seen out e _ hO h
              simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hO
              rw [← hO] at h; exact Or.inl h
          | cons b tl ih =>
              intro es seen out e hP hO h
              rw [List.forIn_cons] at hO
              by_cases hC : seen.contains (rrBNm b) = true
              · simp only [hC, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hO
                exact ih es seen out e (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hO h
              · simp only [hC, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hO
                rcases ih (es.push (rrBNm b)) (seen.insert (rrBNm b)) out e
                    (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hO h with hA | hPos
                · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hA
                  rcases hA with hOld | rfl
                  · exact Or.inl hOld
                  · exact Or.inr (hP b List.mem_cons_self)
                · exact Or.inr hPos
        intro e he; rw [← Array.forIn_toList] at hExpOut
        exact hGo bindings.toList pmB.exports _ expsOut e hBindPos hExpOut he
      refine ⟨(skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail', mA', outB.2.2),
        by rw [hFnsA0, ← Array.forIn_toList]; exact hL2A, rfl,
        ⟨⟨probeB', tail', (updateRuntimeOps pmB.runtimeOperations (bindings.map rrBOp) outB.2.2).mapIdx runtimeImport,
          hRtAll, hRel.probeName,
          hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, hEqB ▸ hExpOrig⟩
      all_goals simp only [hEqB, hOutB1, hRel.rtEq, hRel.globEq, hRel.initEq,
        hRel.dataEq, hRel.cdEq, hRel.cdescEq, hExtA, hExtB, Array.append_empty]
    have hLoopStepEq : ∀ (b : rrRuntimeBinding) (st : Array Function × Std.HashMap Name Function × Array Function),
        (match st.2.1.get? (rrBNm b) with
          | none => pure (ForInStep.yield (st.1.push (rrBFn b), st.2.1.insert (rrBNm b) (rrBFn b), st.2.2.push (rrBFn b)))
          | some existing =>
              if (existing == rrBFn b) = true then pure (ForInStep.yield st)
              else do throw (ResidentRuntime.LinkError.reservedDeclaration (rrBNm b)); pure (ForInStep.yield st) :
          Except ResidentRuntime.LinkError (ForInStep (Array Function × Std.HashMap Name Function × Array Function))) =
        (match st.2.1.get? (rrBNm b) with
          | none => pure (.yield (st.1.push (rrBFn b), st.2.1.insert (rrBNm b) (rrBFn b), st.2.2.push (rrBFn b)))
          | some existing =>
              if existing == rrBFn b then pure (.yield st)
              else throw (.reservedDeclaration (rrBNm b))) := by
      intro b st; cases b with | mk op nm fn =>
        dsimp only [rrBNm, rrBFn]
        cases st.2.1.get? nm with
        | none => rfl
        | some existing => by_cases hE : (existing == fn) = true <;> simp [hE, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    have hLoopStepEq2 : ∀ (b : rrRuntimeBinding) (st : Array Function × Std.HashMap Name Function × Array Function),
        (match st.2.1.get? (rrBNm b) with
          | none => pure (.yield (st.1.push (rrBFn b), st.2.1.insert (rrBNm b) (rrBFn b), st.2.2.push (rrBFn b)))
          | some existing =>
              if existing == rrBFn b then pure (.yield st)
              else throw (.reservedDeclaration (rrBNm b)) :
          Except ResidentRuntime.LinkError (ForInStep (Array Function × Std.HashMap Name Function × Array Function))) =
        (match st.2.1.get? (rrBNm b) with
          | none => pure (ForInStep.yield (st.1.push (rrBFn b), st.2.1.insert (rrBNm b) (rrBFn b), st.2.2.push (rrBFn b)))
          | some existing =>
              if (existing == rrBFn b) = true then pure (ForInStep.yield st)
              else do throw (ResidentRuntime.LinkError.reservedDeclaration (rrBNm b)); pure (ForInStep.yield st)) :=
      fun b st => (hLoopStepEq b st).symm
    cases hMem : pmB.memory with
    | none =>
        rw [hMem] at hOkB; dsimp only at hOkB ⊢
        obtain ⟨mem, hMemEq, hOkB⟩ := except_bind_eq_ok hOkB
        cases hMemEq
        obtain ⟨outB, hL2B0, hOkB⟩ := except_bind_eq_ok hOkB
        obtain ⟨expsOut, hExpOut, hOkB⟩ := except_bind_eq_ok hOkB
        simp only [pure, Except.pure, Except.ok.injEq] at hOkB
        have hL2B := (array_forIn_congr_except (f := fun b st => match st.2.1.get? (rrBNm b) with
          | none => pure (.yield (st.1.push (rrBFn b), st.2.1.insert (rrBNm b) (rrBFn b), st.2.2.push (rrBFn b)))
          | some existing => if existing == rrBFn b then pure (.yield st) else throw (.reservedDeclaration (rrBNm b)))
          fun b _ st => by cases b; exact hLoopStepEq2 _ st).trans hL2B0
        have hExpOut' : ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings
            (pmB.exports, pmB.exports.foldl (init := Std.HashSet.emptyWithCapacity (pmB.exports.size + bindings.size)) fun s n => s.insert n)
            (fun b st => if st.2.contains (rrBNm b) then pure (.yield st) else pure (.yield (st.1.push (rrBNm b), st.2.insert (rrBNm b)))) = .ok expsOut :=
          (array_forIn_congr_except fun b _ _ => by cases b; rfl).trans hExpOut
        obtain ⟨outA, hL2A, hAddedEq, hRel', hExp'⟩ := hCore ResidentRuntime.residentMemory _ outB expsOut hL2B hExpOut' hOkB.symm
        rw [show (pure ResidentRuntime.residentMemory : Except ResidentRuntime.LinkError MemoryDecl) =
          .ok ResidentRuntime.residentMemory from rfl, except_bind_ok]
        rw [except_bind_forIn_congr hL2A (fun b _ st => by cases b with | mk o n f => exact hLoopStepEq (rrRuntimeBindingMk o n f) st)]
        rw [hRel.expEq, hExpOut, except_bind_ok]
        exact ⟨_, rfl, hRel', hExp'⟩
    | some memory =>
        rw [hMem] at hOkB; dsimp only at hOkB ⊢
        by_cases hMEq : (memory == ResidentRuntime.residentMemory) = true
        · simp only [hMEq, ↓reduceIte] at hOkB ⊢
          obtain ⟨mem, hMemEq, hOkB⟩ := except_bind_eq_ok hOkB
          cases hMemEq
          obtain ⟨outB, hL2B0, hOkB⟩ := except_bind_eq_ok hOkB
          obtain ⟨expsOut, hExpOut, hOkB⟩ := except_bind_eq_ok hOkB
          simp only [pure, Except.pure, Except.ok.injEq] at hOkB
          have hL2B := (array_forIn_congr_except (f := fun b st => match st.2.1.get? (rrBNm b) with
            | none => pure (.yield (st.1.push (rrBFn b), st.2.1.insert (rrBNm b) (rrBFn b), st.2.2.push (rrBFn b)))
            | some existing => if existing == rrBFn b then pure (.yield st) else throw (.reservedDeclaration (rrBNm b)))
            fun b _ st => by cases b with | mk o n f => exact hLoopStepEq2 (rrRuntimeBindingMk o n f) st).trans hL2B0
          have hExpOut' : ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings
              (pmB.exports, pmB.exports.foldl (init := Std.HashSet.emptyWithCapacity (pmB.exports.size + bindings.size)) fun s n => s.insert n)
              (fun b st => if st.2.contains (rrBNm b) then pure (.yield st) else pure (.yield (st.1.push (rrBNm b), st.2.insert (rrBNm b)))) = .ok expsOut :=
            (array_forIn_congr_except fun b _ _ => by cases b; rfl).trans hExpOut
          obtain ⟨outA, hL2A, hAddedEq, hRel', hExp'⟩ := hCore memory _ outB expsOut hL2B hExpOut' hOkB.symm
          rw [show (pure memory : Except ResidentRuntime.LinkError MemoryDecl) = .ok memory from rfl, except_bind_ok]
          rw [except_bind_forIn_congr hL2A (fun b _ st => by cases b with | mk o n f => exact hLoopStepEq (rrRuntimeBindingMk o n f) st)]
          rw [hRel.expEq, hExpOut, except_bind_ok]
          exact ⟨_, rfl, hRel', hExp'⟩
        · simp only [hMEq, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOkB
          cases hOkB

/-- Commutation for `ResidentRuntime.internalizeOperationUnchecked` (used by `.getTag` and `.isShared`). -/
theorem extPlan1Rel_rrInternalizeOpUnchecked
    (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB pmB' : Fir.Wasm.Module}
    (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    (op : RuntimeOp) (nm : Name) (fn : Function)
    (hPos : 1 ≤ coreFamilyOfName nm)
    (hOkB : rrInternalizeOpUnchecked op nm fn pmB = .ok pmB') :
    ∃ pmA', rrInternalizeOpUnchecked op nm fn pmA = .ok pmA' ∧
      Nonempty (ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA' pmB') ∧
      (∀ e ∈ pmB'.exports.toList, e ∈ pmB.exports.toList ∨ 1 ≤ coreFamilyOfName e) := by
  unfold rrInternalizeOpUnchecked at hOkB ⊢
  simp only [Bind.bind, Except.bind, pure, Except.pure, hRel.rtEq, hRel.memEq] at hOkB ⊢
  have ⟨hIA, hIB⟩ := extRel_any_imp_eq hCtx hRel hPos
  rw [hIB] at hOkB; rw [hIA]
  cases hHas : pmB.runtimeOperations.contains op with
  | false =>
      simp only [hHas, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hOkB
      cases hOkB
  | true =>
      simp only [hHas, ↓reduceIte] at hOkB ⊢
      cases hMem : pmB.memory with
      | none =>
          rw [hMem] at hOkB
          have hMap := extRel_map_rtRewrite fr hCtx hRel.probeB hRel.newFns
            (rrRewriteRuntimeInstr op nm) (instruction_mapCalls_isRuntimeCallMap _)
          let probeB' : Function := { hRel.probeB with body := hRel.probeB.body.map (rrRewriteRuntimeInstr op nm) }
          let newFns0 := hRel.newFns.map (rrRewriteRuntimeFn op nm)
          have hFnsA0 : pmA.functions.map (rrRewriteRuntimeFn op nm) =
              skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0 := by
            rw [hRel.fnsA]; exact hMap.1
          have hFnsB0 : pmB.functions.map (rrRewriteRuntimeFn op nm) =
              skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0 := by
            rw [hRel.fnsB]; exact hMap.2
          rw [hFnsB0] at hOkB; rw [hFnsA0]
          have hFakeRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
              { pmA with functions := skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0 }
              { pmB with functions := skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0 } :=
            ⟨probeB', newFns0, hRel.rtImps, hRel.rtImpsAllRt, hRel.probeName,
            hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), rfl, rfl, hRel.impsB, hRel.impsA,
              hRel.rtEq, hRel.expEq, hRel.globEq, hRel.initEq, hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩
          have hFindEq := extRel_find_fn_eq hCtx hFakeRel hPos
          rw [hFindEq]
          have ⟨hExtA, hExtB⟩ := extRel_filter_ext_imps hCtx hRel
          cases hF : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0).find? (·.name == nm) with
          | none =>
              rw [hF] at hOkB; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hOkB ⊢; subst hOkB
              have hPushB : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0).push fn =
                  skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ (newFns0.push fn) := by
                simp only [Array.push_eq_append, Array.append_assoc]
              have hPushA : (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0).push fn =
                  skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ (newFns0.push fn) := by
                simp only [Array.push_eq_append, Array.append_assoc]
              have hCol : collectRuntimeOps ((skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0).push fn) =
                  collectRuntimeOps ((skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0).push fn) := by
                rw [hPushA, hPushB]; exact extRel_collectRuntimeOps_eq fr hCtx probeB' _
              refine ⟨_, rfl, ⟨⟨probeB', newFns0.push fn,
                (collectRuntimeOps ((skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0).push fn)).mapIdx runtimeImport,
                rtImpsAllRt_mapIdx _, hRel.probeName,
                hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _),
                hPushB, hPushA, by simp only [hExtB, Array.append_empty], by simp only [hCol, hExtA], hCol,
                by simp only [hRel.expEq], hRel.globEq, hRel.initEq, rfl, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩⟩,
                fun e he => (addUnique_mem_or pmB.exports nm e he).imp_right (fun h => by rw [h]; exact hPos)⟩
          | some existing =>
              rw [hF] at hOkB
              by_cases hEq : (existing == fn) = true
              · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hOkB ⊢; subst hOkB
                have hCol := extRel_collectRuntimeOps_eq fr hCtx probeB' newFns0
                refine ⟨_, rfl, ⟨⟨probeB', newFns0,
                  (collectRuntimeOps (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0)).mapIdx runtimeImport,
                  rtImpsAllRt_mapIdx _, hRel.probeName,
                  hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), rfl, rfl,
                  by simp only [hExtB, Array.append_empty], by simp only [hCol, hExtA], hCol,
                  by simp only [hRel.expEq], hRel.globEq, hRel.initEq, rfl, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩⟩,
                  fun e he => (addUnique_mem_or pmB.exports nm e he).imp_right (fun h => by rw [h]; exact hPos)⟩
              · simp only [hEq, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hOkB; cases hOkB
      | some memory =>
          rw [hMem] at hOkB
          by_cases hMEq : (memory == ResidentRuntime.residentMemory) = true
          · simp only [hMEq, ↓reduceIte] at hOkB ⊢
            have hMap := extRel_map_rtRewrite fr hCtx hRel.probeB hRel.newFns
              (rrRewriteRuntimeInstr op nm) (instruction_mapCalls_isRuntimeCallMap _)
            let probeB' : Function := { hRel.probeB with body := hRel.probeB.body.map (rrRewriteRuntimeInstr op nm) }
            let newFns0 := hRel.newFns.map (rrRewriteRuntimeFn op nm)
            have hFnsA0 : pmA.functions.map (rrRewriteRuntimeFn op nm) =
                skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0 := by
              rw [hRel.fnsA]; exact hMap.1
            have hFnsB0 : pmB.functions.map (rrRewriteRuntimeFn op nm) =
                skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0 := by
              rw [hRel.fnsB]; exact hMap.2
            rw [hFnsB0] at hOkB; rw [hFnsA0]
            have hFakeRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
                { pmA with functions := skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0 }
                { pmB with functions := skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0 } :=
              ⟨probeB', newFns0, hRel.rtImps, hRel.rtImpsAllRt, hRel.probeName,
              hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), rfl, rfl, hRel.impsB, hRel.impsA,
                hRel.rtEq, hRel.expEq, hRel.globEq, hRel.initEq, hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩
            have hFindEq := extRel_find_fn_eq hCtx hFakeRel hPos
            rw [hFindEq]
            have ⟨hExtA, hExtB⟩ := extRel_filter_ext_imps hCtx hRel
            cases hF : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0).find? (·.name == nm) with
            | none =>
                rw [hF] at hOkB; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hOkB ⊢; subst hOkB
                have hPushB : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0).push fn =
                    skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ (newFns0.push fn) := by
                  simp only [Array.push_eq_append, Array.append_assoc]
                have hPushA : (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0).push fn =
                    skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ (newFns0.push fn) := by
                  simp only [Array.push_eq_append, Array.append_assoc]
                have hCol : collectRuntimeOps ((skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0).push fn) =
                    collectRuntimeOps ((skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0).push fn) := by
                  rw [hPushA, hPushB]; exact extRel_collectRuntimeOps_eq fr hCtx probeB' _
                refine ⟨_, rfl, ⟨⟨probeB', newFns0.push fn,
                  (collectRuntimeOps ((skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0).push fn)).mapIdx runtimeImport,
                  rtImpsAllRt_mapIdx _, hRel.probeName,
                  hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _),
                  hPushB, hPushA, by simp only [hExtB, Array.append_empty], by simp only [hCol, hExtA], hCol,
                  by simp only [hRel.expEq], hRel.globEq, hRel.initEq, rfl, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩⟩,
                  fun e he => (addUnique_mem_or pmB.exports nm e he).imp_right (fun h => by rw [h]; exact hPos)⟩
            | some existing =>
                rw [hF] at hOkB
                by_cases hEq : (existing == fn) = true
                · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hOkB ⊢; subst hOkB
                  have hCol := extRel_collectRuntimeOps_eq fr hCtx probeB' newFns0
                  refine ⟨_, rfl, ⟨⟨probeB', newFns0,
                    (collectRuntimeOps (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0)).mapIdx runtimeImport,
                    rtImpsAllRt_mapIdx _, hRel.probeName,
                    hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), rfl, rfl,
                    by simp only [hExtB, Array.append_empty], by simp only [hCol, hExtA], hCol,
                    by simp only [hRel.expEq], hRel.globEq, hRel.initEq, rfl, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩⟩,
                    fun e he => (addUnique_mem_or pmB.exports nm e he).imp_right (fun h => by rw [h]; exact hPos)⟩
                · simp only [hEq, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hOkB; cases hOkB
          · simp only [hMEq, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hOkB; cases hOkB

/-- Commutation for `ResidentMutation.internalizeBindings` (used by `.setters` and `.tagSetters`). -/
theorem extPlan1Rel_rmutInternalizeBindings
    (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB pmB' : Fir.Wasm.Module}
    (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    (bindings : Array rmutBinding)
    (hBindPos : ∀ b ∈ bindings.toList, 1 ≤ coreFamilyOfName (rmutBNm b))
    (hOkB : rmutInternalizeBindings bindings pmB = .ok pmB') :
    ∃ pmA', rmutInternalizeBindings bindings pmA = .ok pmA' ∧
      Nonempty (ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA' pmB') ∧
      (∀ e ∈ pmB'.exports.toList, e ∈ pmB.exports.toList ∨ 1 ≤ coreFamilyOfName e) := by
  unfold rmutInternalizeBindings at hOkB ⊢
  dsimp only at hOkB ⊢
  rw [hRel.fnsB] at hOkB; rw [hRel.fnsA]
  rw [(extRel_map_rtRewrite fr hCtx hRel.probeB hRel.newFns (rmutRewriteInstr _) (instruction_mapCalls_isRuntimeCallMap _)).2] at hOkB
  rw [(extRel_map_rtRewrite fr hCtx hRel.probeB hRel.newFns (rmutRewriteInstr _) (instruction_mapCalls_isRuntimeCallMap _)).1]
  obtain ⟨outB, hLB, hOkB⟩ := except_bind_eq_ok hOkB
  have hMapN : ∀ (names' : Std.HashMap RuntimeOp Name),
      let probeB' : Function := { hRel.probeB with body := hRel.probeB.body.map (rmutRewriteInstr names') }
      let newFns0 := hRel.newFns.map fun f => { f with body := f.body.map (rmutRewriteInstr names') }
      ∀ (hLB' : ForIn.forIn (m := Except ResidentMutation.LinkError) bindings (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0)
          (fun b fns => do
            if fns.any (·.name == rmutBNm b) then throw (.reservedDeclaration (rmutBNm b))
            pure (.yield (fns.push (rmutBFn b)))) = Except.ok outB),
      ∃ tail', outB = skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail' ∧
        ForIn.forIn (m := Except ResidentMutation.LinkError) bindings (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0)
          (fun b fns => do
            if fns.any (·.name == rmutBNm b) then throw (.reservedDeclaration (rmutBNm b))
            pure (.yield (fns.push (rmutBFn b)))) =
          Except.ok (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail') := by
    intro names' probeB' newFns0 hLB'
    have hLoop : ∀ (ls : List rmutBinding) (tail out : Array Function),
        (∀ b ∈ ls, 1 ≤ coreFamilyOfName (rmutBNm b)) →
        ForIn.forIn (m := Except ResidentMutation.LinkError) ls (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail)
          (fun b fns => do
            if fns.any (·.name == rmutBNm b) then throw (.reservedDeclaration (rmutBNm b))
            pure (.yield (fns.push (rmutBFn b)))) = .ok out →
        ∃ tail', out = skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail' ∧
          ForIn.forIn (m := Except ResidentMutation.LinkError) ls (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail)
            (fun b fns => do
              if fns.any (·.name == rmutBNm b) then throw (.reservedDeclaration (rmutBNm b))
              pure (.yield (fns.push (rmutBFn b)))) =
            .ok (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail') := by
      intro ls; induction ls with
      | nil =>
          intro tail out _ hB; simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hB ⊢
          subst hB; exact ⟨tail, rfl, rfl⟩
      | cons b tl ih =>
          intro tail out hP hB; rw [List.forIn_cons] at hB ⊢
          have hFake : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
              { pmA with functions := skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail }
              { pmB with functions := skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail } :=
            ⟨probeB', tail, hRel.rtImps, hRel.rtImpsAllRt, hRel.probeName,
            hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), rfl, rfl, hRel.impsB, hRel.impsA,
              hRel.rtEq, hRel.expEq, hRel.globEq, hRel.initEq, hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩
          rw [extRel_any_fn_eq hCtx hFake (hP b List.mem_cons_self)]
          by_cases hC : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail).any (·.name == rmutBNm b) = true
          · simp only [hC, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hB; cases hB
          · simp only [hC, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hB ⊢
            have hPushB : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail).push (rmutBFn b) =
                skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ (tail.push (rmutBFn b)) := by
              simp only [Array.push_eq_append, Array.append_assoc]
            have hPushA : (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail).push (rmutBFn b) =
                skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ (tail.push (rmutBFn b)) := by
              simp only [Array.push_eq_append, Array.append_assoc]
            rw [hPushB] at hB; rw [hPushA]
            exact ih (tail.push (rmutBFn b)) out (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hB
    rw [← Array.forIn_toList] at hLB' ⊢
    exact hLoop bindings.toList newFns0 outB hBindPos hLB'
  have hLB'' : ForIn.forIn (m := Except ResidentMutation.LinkError) bindings
      (skelSrc ++ skelStubs ++ #[{ hRel.probeB with body := hRel.probeB.body.map (rmutRewriteInstr (bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size) fun names binding => names.insert (rmutBOp binding) (rmutBNm binding))) }] ++ fr.earlier ++
        (hRel.newFns.map fun f => { f with body := f.body.map (rmutRewriteInstr (bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size) fun names binding => names.insert (rmutBOp binding) (rmutBNm binding))) }))
      (fun b fns => do
        if fns.any (·.name == rmutBNm b) then throw (.reservedDeclaration (rmutBNm b))
        pure (.yield (fns.push (rmutBFn b)))) = Except.ok outB := by
    refine Eq.trans (array_forIn_congr_except fun (b : rmutBinding) _ _ => ?_) hLB
    cases b; rfl
  obtain ⟨tail', hOutB, hLA⟩ := hMapN _ hLB''
  dsimp only [rmutBOp, rmutBNm] at hLA
  rw [except_bind_forIn_congr hLA]
  · simp only [pure, Except.pure, Except.ok.injEq] at hOkB ⊢; subst hOkB
    have ⟨hExtA, hExtB⟩ := extRel_filter_ext_imps hCtx hRel
    let namesM := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
      fun names binding => names.insert (rmutBOp binding) (rmutBNm binding)
    have hCol : collectRuntimeOps (skelSrc ++ #[{ hRel.probeB with body := hRel.probeB.body.map (rmutRewriteInstr namesM) ++ extBlocks }] ++ fr.actual ++ tail') =
        collectRuntimeOps outB := by
      rw [hOutB]; exact extRel_collectRuntimeOps_eq fr hCtx { hRel.probeB with body := hRel.probeB.body.map (rmutRewriteInstr namesM) } tail'
    dsimp only [namesM, rmutBOp, rmutBNm] at hCol
    refine ⟨_, rfl, ⟨⟨{ hRel.probeB with body := hRel.probeB.body.map (rmutRewriteInstr namesM) }, tail',
      (collectRuntimeOps outB).mapIdx runtimeImport,
      rtImpsAllRt_mapIdx _, hRel.probeName,
      hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), hOutB, rfl, by simp only [hExtB, Array.append_empty], by simp only [hCol, hExtA], hCol,
      by simp only [hRel.expEq], hRel.globEq, hRel.initEq, hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩⟩, ?_⟩
    intro e he; rw [← Array.foldl_toList] at he
    rcases foldl_addUnique_mem_or bindings.toList rmutBNm pmB.exports e (by simpa [rmutBNm] using he) with hOld | ⟨b, hb, rfl⟩
    · exact Or.inl hOld
    · exact Or.inr (hBindPos b hb)
  · intro b _ _; cases b; rfl

/-- Helper: `ResidentCallSite.rewriteModuleFunctions #[rrGetTagCallSiteRewrite]` commutes with `ExtPlan1Rel`. -/
theorem extPlan1Rel_rewriteModuleFunctions_getTag
    (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {pmA pmB : Fir.Wasm.Module}
    (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    {fnsB' : Array Function}
    (hOkB : ResidentCallSite.rewriteModuleFunctions #[rrGetTagCallSiteRewrite] pmB = .ok fnsB') :
    ∃ probeB' newFns',
      fnsB' = skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns' ∧
      probeB'.name = rlRewriteProbeName ∧
      NumericRefinement.Probe probeB'.body ∧
      ResidentCallSite.rewriteModuleFunctions #[rrGetTagCallSiteRewrite] pmA =
        .ok (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns') := by
  have hNoRef : ∀ f, ResidentCallSite.refineFunctionLocals #[rrGetTagCallSiteRewrite] f = f :=
    fun f => refineFunctionLocals_eq_self_of_no_refinement #[rrGetTagCallSiteRewrite] f (fun r hr => by
      simp only [List.mem_toArray, List.mem_singleton] at hr; rw [hr]; rfl)
  have hExtNoCall : extBlocks.any (rcsInstructionCalls (.runtime .getTag)) = false := by
    rw [List.any_eq_false]
    intro x hx
    rw [rcsInstructionCalls_false_of_noRuntimeOp .getTag x (hCtx.extBlocksNoRt x hx)]; decide
  have hExtRewId : ∀ xs, (∀ x ∈ xs, NoRuntimeOpInstr x) →
      rcsRewriteInstrs #[rrGetTagCallSiteRewrite] xs = xs := by
    intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
    | _ sz ih =>
        subst hSz; intro hNR; cases xs with
        | nil => unfold rcsRewriteInstrs; rfl
        | cons hd tl =>
            have hTl := ih (sizeOf tl) (by simp +arith) tl rfl (fun y hy => hNR y (List.mem_cons_of_mem _ hy))
            have hHd := hNR hd List.mem_cons_self
            unfold rcsRewriteInstrs at hTl ⊢
            rw [List.flatMap_cons, hTl]
            cases hd with
            | call t =>
                cases t with
                | declaration d =>
                    simp [rcsRewriteInstr, rrGetTagCallSiteRewrite]
                | runtime op => simp [NoRuntimeOpInstr] at hHd
            | block l b =>
                simp only [NoRuntimeOpInstr] at hHd
                have hB := ih (sizeOf b) (by simp +arith) b rfl hHd
                simp [rcsRewriteInstr, hB]
            | loop l b =>
                simp only [NoRuntimeOpInstr] at hHd
                have hB := ih (sizeOf b) (by simp +arith) b rfl hHd
                simp [rcsRewriteInstr, hB]
            | ifElse t e =>
                simp only [NoRuntimeOpInstr] at hHd
                have hT := ih (sizeOf t) (by simp +arith) t rfl hHd.1
                have hE := ih (sizeOf e) (by simp +arith) e rfl hHd.2
                simp [rcsRewriteInstr, hT, hE]
            | _ => simp [rcsRewriteInstr]
  have hDist : ∀ (a b : List Instruction),
      rcsRewriteInstrs #[rrGetTagCallSiteRewrite] (a ++ b) =
      rcsRewriteInstrs #[rrGetTagCallSiteRewrite] a ++
        rcsRewriteInstrs #[rrGetTagCallSiteRewrite] b := by
    intro a b; unfold rcsRewriteInstrs; exact List.flatMap_append
  have hEmptyFn : ∀ (f : Function), (∀ i ∈ f.body, NoRuntimeOpInstr i) →
      rcsRewriteFn #[rrGetTagCallSiteRewrite] f = .ok f := by
    intro f hB
    unfold rcsRewriteFn
    rw [hNoRef f]
    have hRes : ResidentCallSite.reserveLocals #[rrGetTagCallSiteRewrite] f = .ok f :=
      rcsReserveLocals_id_of_no_call #[rrGetTagCallSiteRewrite] f (fun r hr => by
        simp only [List.mem_singleton] at hr; rw [hr, List.any_eq_false]
        intro x hx
        change ¬ rcsInstructionCalls (.runtime .getTag) x = true
        rw [rcsInstructionCalls_false_of_noRuntimeOp .getTag x (hB x hx)]
        decide)
    simp only [hRes, hExtRewId f.body hB, Bind.bind, Except.bind, pure, Except.pure]
  have hValEq : ResidentCallSite.validateRewrites #[rrGetTagCallSiteRewrite] pmA =
      ResidentCallSite.validateRewrites #[rrGetTagCallSiteRewrite] pmB := by
    unfold ResidentCallSite.validateRewrites
    have hCSig : pmA.callSignature? (.runtime .getTag) = pmB.callSignature? (.runtime .getTag) := by
      unfold Module.callSignature?; dsimp only
      have hAnyA : (pmA.imports.any fun x => x.key == ImportKey.runtime .getTag) =
          (pmB.imports.any fun x => x.key == ImportKey.runtime .getTag) := by
        rw [hRel.impsA, hRel.impsB, ← Array.any_toList, ← Array.any_toList, Array.toList_append, List.any_append]
        have hExtF : extImps.toList.any (fun x => x.key == ImportKey.runtime .getTag) = false := by
          rw [List.any_eq_false]; intro imp himp hB
          have hNone := hCtx.extValid.allOpNone imp himp
          have hK := LawfulBEq.eq_of_beq hB
          simp [Fir.Wasm.Import.operation?, hK] at hNone
        rw [hExtF, Bool.or_false]
      rw [hAnyA]
    have hT : rrGetTagCallSiteRewrite.target = .runtime .getTag := rfl
    simp [← Array.forIn_toList, hT, hCSig]
  have hProbeRew : ∀ (pB' : Function),
      rcsRewriteFn #[rrGetTagCallSiteRewrite] hRel.probeB = .ok pB' →
      pB'.name = rlRewriteProbeName ∧
      NumericRefinement.Probe pB'.body ∧
      rcsRewriteFn #[rrGetTagCallSiteRewrite] { hRel.probeB with body := hRel.probeB.body ++ extBlocks } =
        .ok { pB' with body := pB'.body ++ extBlocks } := by
    intro pB' hP
    unfold rcsRewriteFn at hP ⊢
    rw [hNoRef] at hP; rw [hNoRef]
    dsimp only at hP ⊢
    have hResComm : ∀ (rB : Function),
        ResidentCallSite.reserveLocals #[rrGetTagCallSiteRewrite] hRel.probeB = .ok rB →
        rB.body = hRel.probeB.body ∧
        rB.name = hRel.probeB.name ∧
        ResidentCallSite.reserveLocals #[rrGetTagCallSiteRewrite] { hRel.probeB with body := hRel.probeB.body ++ extBlocks } =
          .ok { rB with body := hRel.probeB.body ++ extBlocks } := by
      intro rB hR
      unfold ResidentCallSite.reserveLocals at hR ⊢
      simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
        Bind.bind, Except.bind, pure, Except.pure] at hR ⊢
      have hAnyEq : ((hRel.probeB.body ++ extBlocks).any (rcsInstructionCalls rrGetTagCallSiteRewrite.target)) =
          (hRel.probeB.body.any (rcsInstructionCalls rrGetTagCallSiteRewrite.target)) := by
        have hExtNoCall' : extBlocks.any (rcsInstructionCalls rrGetTagCallSiteRewrite.target) = false := hExtNoCall
        rw [List.any_append, hExtNoCall', Bool.or_false]
      have hAnyEq' : ((hRel.probeB.body ++ extBlocks).any fun a => rcsInstructionCalls rrGetTagCallSiteRewrite.target a) =
          (hRel.probeB.body.any fun a => rcsInstructionCalls rrGetTagCallSiteRewrite.target a) := hAnyEq
      rw [hAnyEq']
      cases hCall : (hRel.probeB.body.any fun a => rcsInstructionCalls rrGetTagCallSiteRewrite.target a) with
      | false =>
          simp only [hCall, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hR ⊢
          subst hR; exact ⟨rfl, rfl, rfl⟩
      | true =>
          simp only [hCall, ↓reduceIte] at hR ⊢
          split at hR
          · cases hR
          · rename_i extra hEx
            rw [hEx]
            simp only [Except.ok.injEq] at hR ⊢
            subst hR; exact ⟨rfl, rfl, rfl⟩
    cases hRes : ResidentCallSite.reserveLocals #[rrGetTagCallSiteRewrite] hRel.probeB with
    | error e => rw [hRes] at hP; cases hP
    | ok rB =>
        rw [hRes] at hP
        obtain ⟨hRBBody, hRBNm, hResA⟩ := hResComm rB hRes
        rw [hResA]
        simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hP ⊢
        subst hP
        refine ⟨hRBNm.trans hRel.probeName, ?_, ?_⟩
        · rw [hRBBody]; exact hRel.probeSafe.tagged
        rw [hRBBody, hDist, hExtRewId extBlocks hCtx.extBlocksNoRt]
  unfold ResidentCallSite.rewriteModuleFunctions at hOkB ⊢
  rw [hValEq]
  cases hV : ResidentCallSite.validateRewrites #[rrGetTagCallSiteRewrite] pmB with
  | error e => rw [hV] at hOkB; cases hOkB
  | ok u =>
      rw [hV] at hOkB
      simp only [Bind.bind, Except.bind] at hOkB ⊢
      rw [hRel.fnsB] at hOkB; rw [hRel.fnsA]
      have hMapAppend : ∀ (a b : Array Function),
          (a ++ b).mapM (rcsRewriteFn #[rrGetTagCallSiteRewrite]) =
          (a.mapM (rcsRewriteFn #[rrGetTagCallSiteRewrite]) >>= fun x =>
            b.mapM (rcsRewriteFn #[rrGetTagCallSiteRewrite]) >>= fun y =>
            pure (x ++ y)) := by
        intro a b
        rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList,
          Array.toList_append, List.mapM_append]
        cases a.toList.mapM (rcsRewriteFn #[rrGetTagCallSiteRewrite]) with
        | error e => rfl
        | ok xs =>
            cases b.toList.mapM (rcsRewriteFn #[rrGetTagCallSiteRewrite]) with
            | error e => rfl
            | ok ys => simp [Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      have hMapEmpty : ∀ (fs : Array Function), (∀ f ∈ fs.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i) →
          fs.mapM (rcsRewriteFn #[rrGetTagCallSiteRewrite]) = .ok fs := by
        intro fs hE
        rw [Array.mapM_eq_mapM_toList]
        have go : ∀ (ls : List Function), (∀ f ∈ ls, ∀ i ∈ f.body, NoRuntimeOpInstr i) →
            ls.mapM (rcsRewriteFn #[rrGetTagCallSiteRewrite]) = .ok ls := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro h; rw [List.mapM_cons, hEmptyFn a (h a List.mem_cons_self),
                ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; rfl
        rw [go fs.toList hE]; simp [Functor.map, Except.map]
      have sk := hMapEmpty skelSrc (fun f h => by rw [hCtx.skelSrcEmpty f h]; simp)
      have st := hMapEmpty skelStubs (fun f h => by rw [hCtx.skelStubsEmpty f h]; simp)
      rw [hMapAppend, hMapAppend, hMapAppend, hMapAppend, sk, st,
        hMapEmpty _ fr.earlierNR] at hOkB
      rw [hMapAppend, hMapAppend, hMapAppend, sk, hMapEmpty _ fr.inert]
      simp only [Bind.bind, Except.bind, pure, Except.pure] at hOkB ⊢
      have hSing : ∀ f, (#[f] : Array Function).mapM (rcsRewriteFn #[rrGetTagCallSiteRewrite]) =
          (rcsRewriteFn #[rrGetTagCallSiteRewrite] f).map (#[·]) := by
        intro f; rw [Array.mapM_eq_mapM_toList]; simp [Functor.map, Except.map]
        cases rcsRewriteFn #[rrGetTagCallSiteRewrite] f <;> rfl
      rw [hSing] at hOkB; rw [hSing]
      cases hP : rcsRewriteFn #[rrGetTagCallSiteRewrite] hRel.probeB with
      | error e => rw [hP] at hOkB; cases hOkB
      | ok pB' =>
          rw [hP] at hOkB
          obtain ⟨hPNm, hPSafe, hPA⟩ := hProbeRew pB' hP
          rw [hPA]
          simp only [Except.map] at hOkB ⊢
          cases hN : hRel.newFns.mapM (rcsRewriteFn #[rrGetTagCallSiteRewrite]) with
          | error e => rw [hN] at hOkB; cases hOkB
          | ok newFns' =>
              rw [hN] at hOkB
              simp only [Except.ok.injEq] at hOkB ⊢
              exact ⟨pB', newFns', hOkB.symm, hPNm, hPSafe, rfl⟩

/-- Master Plan 1 step commutation: every step in `batch1` commutes with `ExtPlan1Rel`. -/
theorem extPlan1Rel_step_commutes
    (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    {step : ResidentLinker.Step}
    (hInBatch : step ∈ #[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
      .readProjections, .allocator, .closureProjections, .closureMatches, .constructors,
      .immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters].toList)
    (off : step = .getObjTagNatAvailable → ∀ i ∈ extImps.toList,
      i.declaration? ≠ some ResidentRuntime.getObjTagNatDeclaration)
    {pmA pmB pmB' : Fir.Wasm.Module}
    (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    (hOkB : rlApplyStep false step pmB = .ok pmB') :
    ∃ pmA', rlApplyStep false step pmA = .ok pmA' ∧
      Nonempty (ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA' pmB') ∧
      (∀ e ∈ pmB'.exports.toList, e ∈ pmB.exports.toList ∨ 1 ≤ coreFamilyOfName e) := by
  have hTransf : ∀ {ε : Type} [Repr ε] (lbl : String) (f : Fir.Wasm.Module → Except ε Fir.Wasm.Module)
      {limit : ε → Option Source.CompileError},
      (∀ y, f pmB = .ok y → ∃ x, f pmA = .ok x ∧
        Nonempty (ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr x y) ∧
        (∀ e ∈ y.exports.toList, e ∈ pmB.exports.toList ∨ 1 ≤ coreFamilyOfName e)) →
      rlTransform lbl f pmB limit = .ok pmB' →
      ∃ pmA', rlTransform lbl f pmA limit = .ok pmA' ∧
        Nonempty (ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA' pmB') ∧
        (∀ e ∈ pmB'.exports.toList, e ∈ pmB.exports.toList ∨ 1 ≤ coreFamilyOfName e) := by
    intro ε _ lbl f limit hF hT
    unfold rlTransform at hT ⊢
    cases hB : f pmB with
    | error e => rw [hB] at hT; cases hT
    | ok y =>
        rw [hB] at hT; simp only [Except.mapError, Except.ok.injEq] at hT; subst hT
        obtain ⟨x, hx, hR, hE⟩ := hF y hB
        exact ⟨x, by rw [hx]; rfl, hR, hE⟩
  have hExceptId : ∀ {ε α : Type} (e : Except ε α), (match e with | .error err => .error err | .ok v => .ok v) = e :=
    fun e => by cases e <;> rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hInBatch
  unfold rlApplyStep at hOkB ⊢
  rcases hInBatch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. `.getTag`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentRuntime.internalizeGetTag rrInternalizeOpCS at hy ⊢
    simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
      pure, Except.pure] at hy ⊢
    cases hRewB : ResidentCallSite.rewriteModuleFunctions ResidentRuntime.callSiteRewrites pmB with
    | error e => rw [hRewB] at hy; simp [Except.mapError] at hy
    | ok fnsB' =>
        rw [hRewB] at hy
        have hRewB' : ResidentCallSite.rewriteModuleFunctions #[rrGetTagCallSiteRewrite] pmB = .ok fnsB' := hRewB
        obtain ⟨probeB', newFns', hFnsB', hPNm', hPSafe', hRewA⟩ := extPlan1Rel_rewriteModuleFunctions_getTag hCtx hRel hRewB'
        have hRewA' : ResidentCallSite.rewriteModuleFunctions ResidentRuntime.callSiteRewrites pmA =
            .ok (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns') := hRewA
        rw [hRewA']
        simp only [Except.mapError] at hy ⊢
        have hCol : collectRuntimeOps (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns') =
            collectRuntimeOps fnsB' := by
          rw [hFnsB']; exact extRel_collectRuntimeOps_eq fr hCtx probeB' newFns'
        have hMidRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
            { pmA with
              functions := skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns'
              runtimeOperations := collectRuntimeOps (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns') }
            { pmB with
              functions := fnsB'
              runtimeOperations := collectRuntimeOps fnsB' } :=
          ⟨probeB', newFns', hRel.rtImps, hRel.rtImpsAllRt, hPNm', hPSafe', hFnsB', rfl,
            hRel.impsB, hRel.impsA, hCol, hRel.expEq, hRel.globEq, hRel.initEq,
            hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩
        split at hy
        · cases hy
        · rename_i z hRes
          simp only [Except.ok.injEq] at hy; subst hy
          obtain ⟨x, hx, hR, hE⟩ := extPlan1Rel_rrInternalizeOpUnchecked hCtx hMidRel .getTag ResidentRuntime.getTagName
            ResidentRuntime.getTagFunction (by decide +kernel) hRes
          rw [hx]; exact ⟨x, rfl, hR, hE⟩
  · -- 2. `.isShared`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentRuntime.internalizeIsShared rrInternalizeOp at hy ⊢
    simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
      pure, Except.pure] at hy ⊢
    split at hy
    · cases hy
    · rename_i z hRes
      simp only [Except.ok.injEq] at hy; subst hy
      obtain ⟨x, hx, hR, hE⟩ := extPlan1Rel_rrInternalizeOpUnchecked hCtx hRel .isShared ResidentRuntime.isSharedName
        ResidentRuntime.isSharedFunction (by decide +kernel) hRes
      rw [hx]; exact ⟨x, rfl, hR, hE⟩
  · -- 3. `.getObjTagNatAvailable`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentRuntime.internalizeGetObjTagNat at hy ⊢
    simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hy ⊢
    have hNoneB : pmB.imports.filter (·.declaration? == some ResidentRuntime.getObjTagNatDeclaration) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro imp himp
      rw [hRel.impsB] at himp
      obtain ⟨op, hK⟩ := hRel.rtImpsAllRt imp (Array.mem_toList_iff.mpr himp)
      simp [Fir.Wasm.Import.declaration?, hK]
    have hNoneA : pmA.imports.filter (·.declaration? == some ResidentRuntime.getObjTagNatDeclaration) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro imp himp
      rw [hRel.impsA] at himp; rcases Array.mem_append.mp himp with hRt | hExt
      · obtain ⟨op, hK⟩ := hRel.rtImpsAllRt imp (Array.mem_toList_iff.mpr hRt)
        simp [Fir.Wasm.Import.declaration?, hK]
      · cases hB : (imp.declaration? == some ResidentRuntime.getObjTagNatDeclaration) with
        | false => simp
        | true =>
            exact absurd (beq_iff_eq.mp hB) (off rfl imp (Array.mem_toList_iff.mpr hExt))
    rw [hNoneB] at hy; rw [hNoneA]
    simp only [Array.isEmpty_empty, ↓reduceIte, Except.ok.injEq] at hy ⊢
    subst hy; exact ⟨pmA, rfl, ⟨hRel⟩, fun _ h => Or.inl h⟩
  · -- 4. `.readProjections`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentRuntime.internalizeReadProjections at hy ⊢
    simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte, hRel.rtEq,
      Bind.bind, Except.bind, pure, Except.pure] at hy ⊢
    split at hy
    · cases hy
    · rename_i bindings hBind
      have hPos : ∀ b ∈ bindings.toList, 1 ≤ coreFamilyOfName (rrBNm b) := by
        intro b hb
        have hEx : ∃ op, ResidentRuntime.readProjectionName? op = some (rrBNm b) :=
          array_mapM_all (P := fun x => ∃ op, ResidentRuntime.readProjectionName? op = some (rrBNm x))
            (fun o _ x hx => by
            cases hNm : ResidentRuntime.readProjectionName? o with
            | none => simp [hNm, throw, throwThe, MonadExceptOf.throw] at hx
            | some nm =>
                simp only [hNm] at hx
                cases hFn : rrReadProjectionFn o with
                | error _ => rw [hFn] at hx; cases hx
                | ok fn =>
                    rw [hFn] at hx; simp only [Except.ok.injEq] at hx
                    subst hx; exact ⟨o, hNm⟩) hBind b hb
        obtain ⟨op, hOp⟩ := hEx
        have h3 := coreFamilyOfName_readProj op (rrBNm b) hOp; omega
      split at hy
      · cases hy
      · rename_i z hRes
        simp only [Except.ok.injEq] at hy; subst hy
        obtain ⟨x, hx, hR, hE⟩ := extPlan1Rel_rrInternalizeOpsUnchecked hCtx hRel bindings hPos hRes
        rw [hx]; exact ⟨x, rfl, hR, hE⟩
  · -- 5. `.allocator`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentAllocator.install at hy ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, hRel.memEq, hRel.expEq, hRel.globEq, hRel.initEq] at hy ⊢
    have hAllPos : ∀ nm ∈ ResidentAllocator.installedFunctionNames.toList, 1 ≤ coreFamilyOfName nm := by
      intro nm hnm
      have h4 : coreFamilyOfName nm = 4 := by
        have hA := List.all_eq_true.mp (by decide +kernel :
          (ResidentAllocator.installedFunctionNames.toList.all fun x => coreFamilyOfName x == 4) = true) nm hnm
        exact beq_iff_eq.mp hA
      omega
    have hHelperPos : ∀ nm ∈ ResidentAllocator.helperNames.toList, 1 ≤ coreFamilyOfName nm := by
      intro nm hnm
      have h4 : coreFamilyOfName nm = 4 := by
        have hA := List.all_eq_true.mp (by decide +kernel :
          (ResidentAllocator.helperNames.toList.all fun x => coreFamilyOfName x == 4) = true) nm hnm
        exact beq_iff_eq.mp hA
      omega
    have hCGC : pmA.cacheGlobalCount = pmB.cacheGlobalCount := by
      unfold Module.cacheGlobalCount; rw [hRel.initEq]
    have hFinish : ∀ (mem : MemoryDecl),
        (do
          for name in ResidentAllocator.installedFunctionNames do
            if pmB.imports.any (·.declaration? == some name) ||
                pmB.functions.any (·.name == name) || pmB.exports.contains name then
              throw (ResidentAllocator.LinkError.reservedDeclaration name)
          pure {
            pmB with
            functions := pmB.functions ++ ResidentAllocator.functions (pmB.cacheGlobalCount + pmB.globals.size)
            exports := pmB.exports ++ ResidentAllocator.helperNames
            memory := some mem
            globals := pmB.globals.push { kind := AbiKind.uint32, init := GlobalInit.i32 (UInt32.ofNat Concrete.heapBase) } } : Except ResidentAllocator.LinkError Fir.Wasm.Module) = Except.ok y →
        ∃ x,
          (do
            for name in ResidentAllocator.installedFunctionNames do
              if pmA.imports.any (·.declaration? == some name) ||
                  pmA.functions.any (·.name == name) || pmB.exports.contains name then
                throw (ResidentAllocator.LinkError.reservedDeclaration name)
            pure {
              pmA with
              functions := pmA.functions ++ ResidentAllocator.functions (pmA.cacheGlobalCount + pmB.globals.size)
              exports := pmB.exports ++ ResidentAllocator.helperNames
              initializers := pmB.initializers
              memory := some mem
              globals := pmB.globals.push { kind := AbiKind.uint32, init := GlobalInit.i32 (UInt32.ofNat Concrete.heapBase) } } : Except ResidentAllocator.LinkError Fir.Wasm.Module) = Except.ok x ∧
          Nonempty (ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr x y) ∧
          ∀ e ∈ y.exports.toList, e ∈ pmB.exports.toList ∨ 1 ≤ coreFamilyOfName e := by
      intro mem hY
      obtain ⟨u, hLoopB, hY⟩ := except_bind_eq_ok hY
      rw [except_bind_forIn_congr hLoopB (fun nm hnm _ => by
        have ⟨hIA, hIB⟩ := extRel_any_imp_eq hCtx hRel (hAllPos nm hnm)
        have hFA := extRel_any_fn_eq hCtx hRel (hAllPos nm hnm)
        rw [hIA, hIB, hFA])]
      simp only [pure, Except.pure, Except.ok.injEq] at hY ⊢
      subst hY
      refine ⟨_, rfl, ⟨⟨hRel.probeB, hRel.newFns ++ ResidentAllocator.functions (pmB.cacheGlobalCount + pmB.globals.size),
        hRel.rtImps, hRel.rtImpsAllRt, hRel.probeName,
        hRel.probeSafe,
        by rw [hRel.fnsB]; simp only [Array.append_assoc],
        by rw [hRel.fnsA, hCGC]; simp only [Array.append_assoc],
        hRel.impsB, hRel.impsA, hRel.rtEq, rfl, rfl, rfl, rfl,
        hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩⟩, ?_⟩
      intro e he; rw [Array.toList_append, List.mem_append] at he
      exact he.imp_right (hHelperPos e)
    cases hMem : pmB.memory with
    | none =>
        rw [hMem] at hy; simp only [pure, Except.pure, except_bind_ok] at hy ⊢
        exact hFinish ResidentRuntime.residentMemory hy
    | some memory =>
        rw [hMem] at hy
        by_cases hMEq : (memory == ResidentRuntime.residentMemory) = true
        · simp only [hMEq, ↓reduceIte, pure, Except.pure, except_bind_ok] at hy ⊢
          exact hFinish memory hy
        · simp only [hMEq, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
          cases hy
  · -- 6. `.closureProjections`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentRuntime.internalizeClosureProjections at hy ⊢
    simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte, hRel.rtEq] at hy ⊢
    by_cases hH : pmB.runtimeOperations.any rrIsClosureAppOp = true
    · simp only [hH, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hy ⊢
      have hInstPair : (rrInstallClosureAppGlobals pmA).2 = (rrInstallClosureAppGlobals pmB).2 := by
        unfold rrInstallClosureAppGlobals Module.cacheGlobalCount; simp only [hRel.globEq, hRel.initEq]
      have hRelMid : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
          (rrInstallClosureAppGlobals pmA).1 (rrInstallClosureAppGlobals pmB).1 := by
        unfold rrInstallClosureAppGlobals
        exact ⟨hRel.probeB, hRel.newFns, hRel.rtImps, hRel.rtImpsAllRt, hRel.probeName,
        hRel.probeSafe,
          hRel.fnsB, hRel.fnsA, hRel.impsB, hRel.impsA, hRel.rtEq, hRel.expEq,
          by simp [hRel.globEq], hRel.initEq, hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩
      have hRecEq : (rrInstallClosureAppGlobals pmA).1.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName) =
          (rrInstallClosureAppGlobals pmB).1.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName) :=
        extRel_any_fn_eq hCtx hRelMid (by decide +kernel)
      rw [hInstPair, hRecEq, hRelMid.rtEq]
      split at hy
      · cases hy
      · rename_i bindings hBind
        have hPos : ∀ b ∈ bindings.toList, 1 ≤ coreFamilyOfName (rrBNm b) := by
          intro b hb
          have hEx : ∃ op, ResidentRuntime.closureProjectionName? op = some (rrBNm b) :=
            array_mapM_all (P := fun x => ∃ op, ResidentRuntime.closureProjectionName? op = some (rrBNm x))
              (fun o _ x hx => by
              cases hNm : ResidentRuntime.closureProjectionName? o with
              | none => simp [hNm, throw, throwThe, MonadExceptOf.throw] at hx
              | some nm =>
                  simp only [hNm] at hx
                  cases hCoord : ResidentRuntime.closureProjectionCoordinate? o with
                  | none => simp [hCoord, throw, throwThe, MonadExceptOf.throw] at hx
                  | some ik =>
                      simp only [hCoord] at hx
                      split at hx
                      · cases hx
                      · simp only [Except.ok.injEq] at hx; subst hx; exact ⟨o, hNm⟩) hBind b hb
          obtain ⟨op, hOp⟩ := hEx
          have h5 := coreFamilyOfName_closureProj op (rrBNm b) hOp; omega
        split at hy
        · cases hy
        · rename_i z hRes
          simp only [Except.ok.injEq] at hy; subst hy
          obtain ⟨x, hx, hR, hE⟩ := extPlan1Rel_rrInternalizeOpsUnchecked hCtx hRelMid bindings hPos hRes
          rw [hx]; exact ⟨x, rfl, hR, fun e he => by simpa [rrInstallClosureAppGlobals] using hE e he⟩
    · simp only [hH, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hy ⊢
      have hRecEq : pmA.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName) =
          pmB.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName) :=
        extRel_any_fn_eq hCtx hRel (by decide +kernel)
      rw [hRecEq, hRel.rtEq]
      split at hy
      · cases hy
      · rename_i bindings hBind
        have hPos : ∀ b ∈ bindings.toList, 1 ≤ coreFamilyOfName (rrBNm b) := by
          intro b hb
          have hEx : ∃ op, ResidentRuntime.closureProjectionName? op = some (rrBNm b) :=
            array_mapM_all (P := fun x => ∃ op, ResidentRuntime.closureProjectionName? op = some (rrBNm x))
              (fun o _ x hx => by
              cases hNm : ResidentRuntime.closureProjectionName? o with
              | none => simp [hNm, throw, throwThe, MonadExceptOf.throw] at hx
              | some nm =>
                  simp only [hNm] at hx
                  cases hCoord : ResidentRuntime.closureProjectionCoordinate? o with
                  | none => simp [hCoord, throw, throwThe, MonadExceptOf.throw] at hx
                  | some ik =>
                      simp only [hCoord] at hx
                      split at hx
                      · cases hx
                      · simp only [Except.ok.injEq] at hx; subst hx; exact ⟨o, hNm⟩) hBind b hb
          obtain ⟨op, hOp⟩ := hEx
          have h5 := coreFamilyOfName_closureProj op (rrBNm b) hOp; omega
        split at hy
        · cases hy
        · rename_i z hRes
          simp only [Except.ok.injEq] at hy; subst hy
          obtain ⟨x, hx, hR, hE⟩ := extPlan1Rel_rrInternalizeOpsUnchecked hCtx hRel bindings hPos hRes
          rw [hx]; exact ⟨x, rfl, hR, hE⟩
  · -- 7. `.closureMatches`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentRuntime.internalizeClosureMatches at hy ⊢
    simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
      pure, Except.pure, hRel.rtEq, hRel.cdEq, hRel.cdescEq, hRel.expEq] at hy ⊢
    by_cases hEmpty : (pmB.runtimeOperations.filter ResidentRuntime.isClosureMatch).isEmpty = true
    · simp only [hEmpty, ↓reduceIte, Except.ok.injEq] at hy ⊢
      subst hy; exact ⟨pmA, rfl, ⟨hRel⟩, fun _ h => Or.inl h⟩
    · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hy ⊢
      have hCAG : rrExistingClosureAppGlobals pmA = rrExistingClosureAppGlobals pmB := by
        unfold rrExistingClosureAppGlobals Module.cacheGlobalCount
        simp only [hRel.globEq, hRel.initEq]
      have hRec : pmA.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName) =
          pmB.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName) :=
        extRel_any_fn_eq hCtx hRel (by decide +kernel)
      have ⟨hTakeIA, hTakeIB⟩ := extRel_any_imp_eq hCtx hRel (nm := rrTakeClosureAppName) (by decide +kernel)
      have hTakeFA := extRel_any_fn_eq hCtx hRel (nm := rrTakeClosureAppName) (by decide +kernel)
      rw [hTakeIB] at hy; rw [hCAG, hRec, hTakeIA, hTakeFA]
      cases hG : rrExistingClosureAppGlobals pmB with
      | error e => rw [hG] at hy; cases hy
      | ok globs =>
          rw [hG] at hy; dsimp only at hy ⊢
          by_cases hRes : (false || pmB.functions.any (·.name == rrTakeClosureAppName) ||
              pmB.exports.contains rrTakeClosureAppName) = true
          · simp only [hRes, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hy; cases hy
          · simp only [hRes, Bool.false_eq_true, ↓reduceIte] at hy ⊢
            cases hTakeFn : rrTakeClosureAppFn pmB.closureDescriptors globs
                (pmB.functions.any (·.name == ResidentRuntime.releasedBlockRecyclerName)) with
            | error e => rw [hTakeFn] at hy; cases hy
            | ok appFn =>
                rw [hTakeFn] at hy; dsimp only at hy ⊢
                split at hy
                · cases hy
                · rename_i bindings hBind
                  have hRel1 : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
                      { pmA with
                          functions := pmA.functions.push appFn
                          exports := pmB.exports
                          runtimeOperations := collectRuntimeOpsFrom pmB.runtimeOperations #[appFn]
                          closureDispatch := pmB.closureDispatch
                          closureDescriptors := pmB.closureDescriptors }
                      { pmB with
                          functions := pmB.functions.push appFn
                          runtimeOperations := collectRuntimeOpsFrom pmB.runtimeOperations #[appFn] } :=
                    ⟨hRel.probeB, hRel.newFns.push appFn, hRel.rtImps, hRel.rtImpsAllRt, hRel.probeName,
                    hRel.probeSafe,
                      by rw [hRel.fnsB]; simp only [Array.push_eq_append, Array.append_assoc],
                      by rw [hRel.fnsA]; simp only [Array.push_eq_append, Array.append_assoc],
                      hRel.impsB, hRel.impsA, rfl, rfl, hRel.globEq, hRel.initEq,
                      hRel.memEq, hRel.dataEq, rfl, rfl⟩
                  have hBindPos : ∀ b ∈ bindings.toList, 1 ≤ coreFamilyOfName (rrBNm b) := by
                    intro b hb
                    have hEx : ∃ op, ResidentRuntime.closureMatchName? pmB.closureDispatch op = some (rrBNm b) :=
                      array_mapM_all (P := fun x => ∃ op, ResidentRuntime.closureMatchName? pmB.closureDispatch op = some (rrBNm x))
                        (fun o _ x hx => by
                        cases hNm : ResidentRuntime.closureMatchName? pmB.closureDispatch o with
                        | none =>
                            simp only [hNm] at hx
                            cases hCT : o.closureTarget? <;> (rw [hCT] at hx; simp only [throw, throwThe, MonadExceptOf.throw] at hx; cases hx)
                        | some nm =>
                            simp only [hNm] at hx
                            cases hFn : rrClosureMatchFn pmB.closureDispatch true o with
                            | error _ => rw [hFn] at hx; cases hx
                            | ok fn =>
                                rw [hFn] at hx; simp only [Except.ok.injEq] at hx
                                subst hx; exact ⟨o, hNm⟩) hBind b hb
                    obtain ⟨op, hOp⟩ := hEx
                    have h6 := coreFamilyOfName_closureMatch pmB.closureDispatch op (rrBNm b) hOp; omega
                  split at hy
                  · cases hy
                  · rename_i z hRes
                    simp only [Except.ok.injEq] at hy; subst hy
                    obtain ⟨x, hx, hR, hE⟩ := extPlan1Rel_rrInternalizeOpsUnchecked hCtx hRel1 bindings hBindPos hRes
                    rw [hx]; exact ⟨x, rfl, hR, hE⟩
  · -- 8. `.constructors`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentConstructor.internalizeConstructors at hy ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, hRel.memEq, hRel.rtEq, hRel.expEq] at hy ⊢
    have hAllocEq := extRel_any_fn_eq hCtx hRel (nm := ResidentAllocator.allocateName) (by decide +kernel)
    rw [hAllocEq]
    cases hAlloc : pmB.functions.any (·.name == ResidentAllocator.allocateName) with
    | false =>
        simp only [hAlloc, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
        cases hy
    | true =>
        simp only [hAlloc, ↓reduceIte] at hy ⊢
        cases hMem : (pmB.memory == some ResidentRuntime.residentMemory) with
        | false =>
            simp only [hMem, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
            cases hy
        | true =>
            simp only [hMem, ↓reduceIte] at hy ⊢
            obtain ⟨bindings, hBind, hy⟩ := except_bind_eq_ok hy
            rw [except_bind_mapM_congr hBind (fun ⟨op, ord⟩ _ => by
              have h7 : 1 ≤ coreFamilyOfName (ResidentConstructor.constructorName ord) := by
                have := coreFamilyOfName_ctor ord; omega
              have ⟨hIA, hIB⟩ := extRel_any_imp_eq hCtx hRel h7
              have hFA := extRel_any_fn_eq hCtx hRel h7
              dsimp only; rw [hIA, hIB, hFA])]
            simp only [Bind.bind, Except.bind, pure, Except.pure] at hy ⊢
            rw [hRel.fnsB] at hy; rw [hRel.fnsA]
            have hMapA := (extRel_map_rtRewrite fr hCtx hRel.probeB hRel.newFns
              (rctorRewriteInstr (bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size) fun s b => s.insert (rctorBOp b) (rctorBNm b)))
              (instruction_mapCalls_isRuntimeCallMap _)).1
            have hMapB := (extRel_map_rtRewrite fr hCtx hRel.probeB hRel.newFns
              (rctorRewriteInstr (bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size) fun s b => s.insert (rctorBOp b) (rctorBNm b)))
              (instruction_mapCalls_isRuntimeCallMap _)).2
            have hBindPos : ∀ b ∈ bindings.toList, 1 ≤ coreFamilyOfName (rctorBNm b) := by
              intro b hb
              have hEx : ∃ ord, rctorBNm b = ResidentConstructor.constructorName ord :=
                array_mapM_all (P := fun x => ∃ ord, rctorBNm x = ResidentConstructor.constructorName ord)
                  (fun ⟨op, ord⟩ _ x hx => by
                    split at hx
                    · simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hx; cases hx
                    · obtain ⟨fn, _, hx⟩ := except_bind_eq_ok hx
                      simp only [pure, Except.pure, Except.ok.injEq] at hx; subst hx; exact ⟨ord, rfl⟩) hBind b hb
              obtain ⟨ord, hNm⟩ := hEx; rw [hNm]; have := coreFamilyOfName_ctor ord; omega
            unfold rctorRewriteFn at hy ⊢
            dsimp only [rctorBOp, rctorBNm] at hMapA hMapB
            rw [hMapB] at hy; rw [hMapA]
            rw [← Array.foldlM_toList] at hy ⊢
            have hInstallLoop : ∀ (names' : Std.HashMap RuntimeOp Name),
                let probeB' : Function := { hRel.probeB with body := hRel.probeB.body.map (rctorRewriteInstr names') }
                ∀ (ls : List rctorBinding) (tail outB : Array Function),
                (∀ b ∈ ls, 1 ≤ coreFamilyOfName (rctorBNm b)) →
                ls.foldlM rctorInstallBinding (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail) = .ok outB →
                ∃ tail', outB = skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail' ∧
                  ls.foldlM rctorInstallBinding (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail) =
                    .ok (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail') := by
              intro names' probeB' ls; induction ls with
              | nil =>
                  intro tail outB _ hB; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hB ⊢
                  subst hB; exact ⟨tail, rfl, rfl⟩
              | cons b tl ih =>
                  intro tail outB hP hB
                  rw [List.foldlM_cons] at hB ⊢
                  have hFake : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
                      { pmA with functions := skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail }
                      { pmB with functions := skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail } :=
                    ⟨probeB', tail, hRel.rtImps, hRel.rtImpsAllRt, hRel.probeName,
                    hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), rfl, rfl, hRel.impsB, hRel.impsA,
                      hRel.rtEq, hRel.expEq, hRel.globEq, hRel.initEq, hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩
                  have hAnyEq := extRel_any_fn_eq hCtx hFake (hP b List.mem_cons_self)
                  cases b with | mk op nm fn =>
                  dsimp only [rctorBNm, rctorBFn] at hAnyEq hB ⊢
                  unfold rctorInstallBinding at hB ⊢
                  rw [hAnyEq]
                  by_cases hC : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail).any (·.name == nm) = true
                  · simp only [hC, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hB; cases hB
                  · simp only [hC, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hB ⊢
                    have hPushB : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail).push fn =
                        skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ (tail.push fn) := by
                      simp only [Array.push_eq_append, Array.append_assoc]
                    have hPushA : (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail).push fn =
                        skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ (tail.push fn) := by
                      simp only [Array.push_eq_append, Array.append_assoc]
                    rw [hPushB] at hB; rw [hPushA]
                    exact ih (tail.push fn) outB (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hB
            split at hy
            · cases hy
            · rename_i fnsB' hInstB
              obtain ⟨tail', hOutB, hInstA⟩ := hInstallLoop _ bindings.toList _ fnsB' hBindPos hInstB
              rw [hInstA]; simp only [Except.ok.injEq] at hy ⊢; subst hy
              have ⟨hExtA, hExtB⟩ := extRel_filter_ext_imps hCtx hRel
              refine ⟨_, rfl, ⟨{
                probeB := _, newFns := tail', rtImps := _,
                fnsB := hOutB, fnsA := rfl,
                impsB := by rw [hExtB, Array.append_empty],
                impsA := by rw [hExtA],
                rtImpsAllRt := rtImpsAllRt_mapIdx _,
                probeName := by dsimp only; exact hRel.probeName,
                probeSafe := by dsimp only; exact hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _),
                rtEq := rfl, expEq := rfl, globEq := hRel.globEq, initEq := hRel.initEq,
                memEq := rfl, dataEq := hRel.dataEq, cdEq := hRel.cdEq, cdescEq := hRel.cdescEq }⟩, fun e he => ?_⟩
              rw [← Array.foldl_toList] at he
              rcases foldl_addUnique_mem_or bindings.toList _ pmB.exports e he with hOld | ⟨b, hb, rfl⟩
              · exact Or.inl hOld
              · have hP := hBindPos b hb; cases b; exact Or.inr hP
  · -- 9. `.immediateNaturals`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching at hy ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, hRel.memEq, hRel.rtEq, hRel.expEq] at hy ⊢
    have hAllocEq := extRel_any_fn_eq hCtx hRel (nm := ResidentAllocator.allocateName) (by decide +kernel)
    rw [hAllocEq]
    cases hAlloc : pmB.functions.any (·.name == ResidentAllocator.allocateName) with
    | false =>
        simp only [hAlloc, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
        cases hy
    | true =>
        simp only [hAlloc, ↓reduceIte] at hy ⊢
        cases hMem : (pmB.memory == some ResidentRuntime.residentMemory) with
        | false =>
            simp only [hMem, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
            cases hy
        | true =>
            simp only [hMem, ↓reduceIte] at hy ⊢
            have hLitPos : ∀ ord op, ResidentLiteral.isNaturalLiteral op = true →
                1 ≤ coreFamilyOfName (rlitOpName ord op) := by
              intro ord op hNat
              cases op with
              | literal l r =>
                  cases l with
                  | nat _ =>
                      change 1 ≤ coreFamilyOfName (ResidentLiteral.naturalName ord)
                      have := coreFamilyOfName_natLit ord; omega
                  | _ => simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hNat
              | _ => simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hNat
            obtain ⟨bindings, hBind, hy⟩ := except_bind_eq_ok hy
            rw [except_bind_mapM_congr hBind (fun ⟨op, ord⟩ hp => by
              have hInF := mem_fst_of_mem_zipIdx (by simpa using hp)
              rw [List.mem_filter] at hInF
              have h8 := hLitPos ord op hInF.2
              have ⟨hIA, hIB⟩ := extRel_any_imp_eq hCtx hRel h8
              have hFA := extRel_any_fn_eq hCtx hRel h8
              dsimp only; rw [hIA, hIB, hFA])]
            simp only [Bind.bind, Except.bind, pure, Except.pure] at hy ⊢
            rw [hRel.fnsB] at hy; rw [hRel.fnsA]
            have hMapA := (extRel_map_rtRewrite fr hCtx hRel.probeB hRel.newFns
              (rlitRewriteInstr (bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size) fun s b => s.insert (rlitBOp b) (rlitBNm b)))
              (instruction_mapCalls_isRuntimeCallMap _)).1
            have hMapB := (extRel_map_rtRewrite fr hCtx hRel.probeB hRel.newFns
              (rlitRewriteInstr (bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size) fun s b => s.insert (rlitBOp b) (rlitBNm b)))
              (instruction_mapCalls_isRuntimeCallMap _)).2
            have hBindPos : ∀ b ∈ bindings.toList, 1 ≤ coreFamilyOfName (rlitBNm b) :=
              array_mapM_all (P := fun x => 1 ≤ coreFamilyOfName (rlitBNm x)) (fun ⟨op, ord⟩ hp x hx => by
                have hInF := mem_fst_of_mem_zipIdx (by simpa using hp)
                rw [List.mem_filter] at hInF
                split at hx
                · simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hx; cases hx
                · obtain ⟨fn, _, hx⟩ := except_bind_eq_ok hx
                  simp only [pure, Except.pure, Except.ok.injEq] at hx; subst hx
                  exact hLitPos ord op hInF.2) hBind
            unfold rlitRewriteFn at hy ⊢
            dsimp only [rlitBOp, rlitBNm] at hMapA hMapB
            rw [hMapB] at hy; rw [hMapA]
            rw [← Array.foldlM_toList] at hy ⊢
            have hInstallLoop : ∀ (names' : Std.HashMap RuntimeOp Name),
                let probeB' : Function := { hRel.probeB with body := hRel.probeB.body.map (rlitRewriteInstr names') }
                ∀ (ls : List rlitBinding) (tail outB : Array Function),
                (∀ b ∈ ls, 1 ≤ coreFamilyOfName (rlitBNm b)) →
                ls.foldlM rlitInstallBinding (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail) = .ok outB →
                ∃ tail', outB = skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail' ∧
                  ls.foldlM rlitInstallBinding (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail) =
                    .ok (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail') := by
              intro names' probeB' ls; induction ls with
              | nil =>
                  intro tail outB _ hB; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hB ⊢
                  subst hB; exact ⟨tail, rfl, rfl⟩
              | cons b tl ih =>
                  intro tail outB hP hB
                  rw [List.foldlM_cons] at hB ⊢
                  have hFake : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
                      { pmA with functions := skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail }
                      { pmB with functions := skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail } :=
                    ⟨probeB', tail, hRel.rtImps, hRel.rtImpsAllRt, hRel.probeName,
                    hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), rfl, rfl, hRel.impsB, hRel.impsA,
                      hRel.rtEq, hRel.expEq, hRel.globEq, hRel.initEq, hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩
                  have hAnyEq := extRel_any_fn_eq hCtx hFake (hP b List.mem_cons_self)
                  cases b with | mk op nm fn =>
                  dsimp only [rlitBNm, rlitBFn] at hAnyEq hB ⊢
                  unfold rlitInstallBinding at hB ⊢
                  rw [hAnyEq]
                  by_cases hC : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail).any (·.name == nm) = true
                  · simp only [hC, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hB; cases hB
                  · simp only [hC, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hB ⊢
                    have hPushB : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail).push fn =
                        skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ (tail.push fn) := by
                      simp only [Array.push_eq_append, Array.append_assoc]
                    have hPushA : (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail).push fn =
                        skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ (tail.push fn) := by
                      simp only [Array.push_eq_append, Array.append_assoc]
                    rw [hPushB] at hB; rw [hPushA]
                    exact ih (tail.push fn) outB (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hB
            split at hy
            · cases hy
            · rename_i fnsB' hInstB
              obtain ⟨tail', hOutB, hInstA⟩ := hInstallLoop _ bindings.toList _ fnsB' hBindPos hInstB
              rw [hInstA]; simp only [Except.ok.injEq] at hy ⊢; subst hy
              have ⟨hExtA, hExtB⟩ := extRel_filter_ext_imps hCtx hRel
              refine ⟨_, rfl, ⟨{
                probeB := _, newFns := tail', rtImps := _,
                fnsB := hOutB, fnsA := rfl,
                impsB := by rw [hExtB, Array.append_empty],
                impsA := by rw [hExtA],
                rtImpsAllRt := rtImpsAllRt_mapIdx _,
                probeName := by dsimp only; exact hRel.probeName,
                probeSafe := by dsimp only; exact hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _),
                rtEq := rfl, expEq := rfl, globEq := hRel.globEq, initEq := hRel.initEq,
                memEq := rfl, dataEq := hRel.dataEq, cdEq := hRel.cdEq, cdescEq := hRel.cdescEq }⟩, fun e he => ?_⟩
              rw [← Array.foldl_toList] at he
              rcases foldl_addUnique_mem_or bindings.toList _ pmB.exports e he with hOld | ⟨b, hb, rfl⟩
              · exact Or.inl hOld
              · have hP := hBindPos b hb; cases b; exact Or.inr hP
  · -- 10. `.partialApplications`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentClosureAllocation.internalizePartialApplications at hy ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, hRel.memEq, hRel.rtEq, hRel.cdEq, hRel.cdescEq, hRel.expEq] at hy ⊢
    have hAllocEq := extRel_any_fn_eq hCtx hRel (nm := ResidentAllocator.allocateName) (by decide +kernel)
    rw [hAllocEq]
    cases hAlloc : pmB.functions.any (·.name == ResidentAllocator.allocateName) with
    | false =>
        simp only [hAlloc, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
        cases hy
    | true =>
        simp only [hAlloc, ↓reduceIte] at hy ⊢
        cases hMem : (pmB.memory == some ResidentRuntime.residentMemory) with
        | false =>
            simp only [hMem, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
            cases hy
        | true =>
            simp only [hMem, ↓reduceIte] at hy ⊢
            obtain ⟨bindings, hBind, hy⟩ := except_bind_eq_ok hy
            rw [except_bind_mapIdxM_congr hBind (fun ord _ => by
              have h9 : 1 ≤ coreFamilyOfName (ResidentClosureAllocation.partialApplicationName ord) := by
                have := coreFamilyOfName_pap ord; omega
              have hFA := extRel_fnSet_contains_eq hCtx hRel
                (pmA.functions.size + (pmB.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication).size)
                (pmB.functions.size + (pmB.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication).size) h9
              rw [extRel_impSet_contains_false_left hCtx hRel pmA.imports.size h9,
                extRel_impSet_contains_false_right hCtx hRel pmB.imports.size h9, hFA]
              · intro s imp; cases imp.declaration? <;> rfl
              · intro s imp; cases imp.declaration? <;> rfl)]
            simp only [Bind.bind, Except.bind, pure, Except.pure] at hy ⊢
            obtain ⟨rewrites, hRew, hy⟩ := except_bind_eq_ok hy
            rw [hRew]
            simp only [Except.ok.injEq] at hy ⊢; subst hy
            ·
                have hRcaNil : rcaRewriteInstrs rewrites [] = [] := by rw [rcaRewriteInstrs]; rfl
                have hRcaApp : ∀ a b, rcaRewriteInstrs rewrites (a ++ b) =
                    rcaRewriteInstrs rewrites a ++ rcaRewriteInstrs rewrites b := by
                  intro a b; rw [rcaRewriteInstrs, rcaRewriteInstrs, rcaRewriteInstrs, List.flatMap_append]
                have hRcaNoRt : ∀ xs, (∀ x ∈ xs, NoRuntimeOpInstr x) → rcaRewriteInstrs rewrites xs = xs := by
                  intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
                  | _ sz ih =>
                      subst hSz; intro hNR; cases xs with
                      | nil => exact hRcaNil
                      | cons hd tl =>
                          rw [rcaRewriteInstrs, List.flatMap_cons, ← rcaRewriteInstrs,
                            ih (sizeOf tl) (by simp +arith) tl rfl (fun y hy => hNR y (List.mem_cons_of_mem _ hy))]
                          have hH := hNR hd List.mem_cons_self
                          cases hd with
                          | call t => cases t with | declaration _ => simp [rcloRewriteInstr] | runtime _ => simp [NoRuntimeOpInstr] at hH
                          | block l b =>
                              simp only [NoRuntimeOpInstr] at hH
                              have hB := ih (sizeOf b) (by simp +arith) b rfl hH
                              unfold rcloRewriteInstr; simp only [List.singleton_append]; congr 2
                          | loop l b =>
                              simp only [NoRuntimeOpInstr] at hH
                              have hB := ih (sizeOf b) (by simp +arith) b rfl hH
                              unfold rcloRewriteInstr; simp only [List.singleton_append]; congr 2
                          | ifElse t e =>
                              simp only [NoRuntimeOpInstr] at hH
                              have hT := ih (sizeOf t) (by simp +arith) t rfl hH.1
                              have hE := ih (sizeOf e) (by simp +arith) e rfl hH.2
                              unfold rcloRewriteInstr; simp only [List.singleton_append]; congr 2
                          | _ => simp [rcloRewriteInstr]
                have hIdEmpty : ∀ (fs : Array Function), (∀ f ∈ fs.toList, f.body = []) →
                    (fs.map fun f => { f with body := rcaRewriteInstrs rewrites f.body }) = fs := by
                  intro fs hE; apply Array.ext (by simp)
                  intro i h1 h2; simp only [Array.getElem_map]
                  have hB := hE fs[i] (Array.getElem_mem_toList h2)
                  have hExtF : ∀ (g : Function), g.body = [] → { g with body := rcaRewriteInstrs rewrites g.body } = g := by
                    intro ⟨n, p, r, l, b⟩ hb; dsimp only at hb; subst hb; simp only [hRcaNil]
                  exact hExtF fs[i] hB
                let probeB' : Function := { hRel.probeB with body := rcaRewriteInstrs rewrites hRel.probeB.body }
                let newFns0 := hRel.newFns.map fun f => { f with body := rcaRewriteInstrs rewrites f.body }
                have hFnsA0 : (pmA.functions.map fun f => { f with body := rcaRewriteInstrs rewrites f.body }) =
                    skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0 := by
                  rw [hRel.fnsA]; simp only [Array.map_append, hIdEmpty skelSrc hCtx.skelSrcEmpty, fr.inert.map _ hRcaNoRt]
                  congr 1; congr 1; congr 1; apply Array.ext'
                  simp only [Array.toList_map, List.map_cons, List.map_nil, probeB',
                    hRcaApp, hRcaNoRt extBlocks hCtx.extBlocksNoRt]
                have hFnsB0 : (pmB.functions.map fun f => { f with body := rcaRewriteInstrs rewrites f.body }) =
                    skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0 := by
                  rw [hRel.fnsB]; simp only [Array.map_append, hIdEmpty skelSrc hCtx.skelSrcEmpty, hIdEmpty skelStubs hCtx.skelStubsEmpty, fr.earlierNR.map _ hRcaNoRt]
                  congr 1; congr 1; congr 1; apply Array.ext'; simp only [Array.toList_map, List.map_cons, List.map_nil, probeB']
                have ⟨hExtA, hExtB⟩ := extRel_filter_ext_imps hCtx hRel
                have hBindPapPos : ∀ b ∈ bindings.toList, 1 ≤ coreFamilyOfName (rcaBNm b) := by
                  have hRec : ∀ {α β ε : Type} (xs : Array α) (f : Nat → α → Except ε β)
                      (P : β → Prop) (hStep : ∀ i x y, f i x = .ok y → P y)
                      {out : Array β}, xs.mapIdxM f = .ok out → ∀ b ∈ out.toList, P b := by
                    intro α β ε xs f P hStep out hOk
                    have go : ∀ (k n : Nat) (hkn : n + k = xs.size) (acc : Array β),
                        (∀ b ∈ acc.toList, P b) →
                        Array.mapFinIdxM.map xs (fun i a _ => f i a) k n (by omega) acc = .ok out →
                        ∀ b ∈ out.toList, P b := by
                      intro k; induction k with
                      | zero =>
                          intro n _ acc hAcc h; unfold Array.mapFinIdxM.map at h
                          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact hAcc
                      | succ k ih =>
                          intro n hkn acc hAcc h; unfold Array.mapFinIdxM.map at h
                          simp only [Bind.bind, Except.bind] at h
                          cases hF : f n xs[n] with
                          | error _ => rw [hF] at h; cases h
                          | ok y =>
                              rw [hF] at h
                              exact ih (n + 1) (by omega) (acc.push y) (fun b hb => by
                                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
                                exact hb.elim (hAcc b) (fun hEq => hEq ▸ hStep n xs[n] y hF)) h
                    unfold Array.mapIdxM Array.mapFinIdxM at hOk
                    exact go xs.size 0 (Nat.zero_add _) (Array.emptyWithCapacity xs.size) (fun _ h => by simp at h) hOk
                  exact hRec _ _ (fun b => 1 ≤ coreFamilyOfName (rcaBNm b)) (fun ord key y hy => by
                    split at hy
                    · simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy; cases hy
                    · cases key with | mk fields result =>
                      simp only [Bind.bind, Except.bind, pure, Except.pure] at hy
                      split at hy
                      · cases hy
                      · rename_i fn hFn
                        simp only [Except.ok.injEq] at hy; subst hy
                        have := coreFamilyOfName_pap ord; dsimp only [rcaBNm]; omega) hBind
                refine ⟨_, rfl, ⟨⟨probeB', newFns0 ++ bindings.map rcaBFn,
                  (updateRuntimeOps pmB.runtimeOperations
                    (pmB.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication)
                    (bindings.map rcaBFn)).mapIdx runtimeImport,
                  rtImpsAllRt_mapIdx _, hRel.probeName,
                  hRel.probeSafe.closure rewrites,
                  by rw [hFnsB0]; simp only [Array.append_assoc]; rfl,
                  by rw [hFnsA0]; simp only [Array.append_assoc]; rfl,
                  by simp only [hExtB, Array.append_empty]; rfl,
                  by simp only [hExtA]; rfl, rfl, rfl, hRel.globEq, hRel.initEq,
                  rfl, hRel.dataEq, rfl, rfl⟩⟩, ?_⟩
                intro e he; rw [Array.toList_append, List.mem_append] at he
                rcases he with hOld | hNew
                · exact Or.inl hOld
                · rw [Array.toList_map] at hNew; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
                  exact Or.inr (hBindPapPos b hb)
  · -- 11. `.setters`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentMutation.internalizeSetters at hy ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, hRel.memEq, hRel.rtEq, hRel.expEq] at hy ⊢
    cases hMem : (pmB.memory == some ResidentRuntime.residentMemory) with
    | false =>
        simp only [hMem, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
        cases hy
    | true =>
        simp only [hMem, ↓reduceIte] at hy ⊢
        obtain ⟨bindings, hBind, hy⟩ := except_bind_eq_ok hy
        rw [except_bind_mapM_congr hBind (fun ⟨op, ord⟩ _ => by
          have h10 : 1 ≤ coreFamilyOfName (ResidentMutation.setterName ord) := by
            have := coreFamilyOfName_setter ord; omega
          have ⟨hIA, hIB⟩ := extRel_any_imp_eq hCtx hRel h10
          have hFA := extRel_any_fn_eq hCtx hRel h10
          dsimp only; rw [hIA, hIB, hFA])]
        obtain ⟨res, hRes, hy⟩ := except_bind_eq_ok hy
        simp only [pure, Except.pure, Except.ok.injEq] at hy; subst hy
        obtain ⟨x, hx, hR, hE⟩ := extPlan1Rel_rmutInternalizeBindings hCtx hRel bindings (fun b hb =>
          array_mapM_all (P := fun x => 1 ≤ coreFamilyOfName (rmutBNm x)) (fun ⟨op, ord⟩ _ bb hbb => by
            split at hbb
            · simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hbb; cases hbb
            · obtain ⟨fn, hFn, hbb⟩ := except_bind_eq_ok hbb
              simp only [pure, Except.pure, Except.ok.injEq] at hbb; subst hbb
              have := coreFamilyOfName_setter ord; dsimp only [rmutBNm]; omega) hBind b hb) hRes
        rw [hx, except_bind_ok]; exact ⟨x, rfl, hR, hE⟩
  · -- 12. `.increments`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentReferenceCount.internalizeIncrements at hy ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, hRel.memEq, hRel.rtEq, hRel.expEq] at hy ⊢
    cases hMem : (pmB.memory == some ResidentRuntime.residentMemory) with
    | false =>
        simp only [hMem, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
        cases hy
    | true =>
        simp only [hMem, ↓reduceIte] at hy ⊢
        have ⟨hIncIA, hIncIB⟩ := extRel_any_imp_eq hCtx hRel (nm := ResidentReferenceCount.incrementOnceName) (by decide +kernel)
        have hIncFA := extRel_any_fn_eq hCtx hRel (nm := ResidentReferenceCount.incrementOnceName) (by decide +kernel)
        rw [hIncIB] at hy; rw [hIncIA, hIncFA]
        by_cases hResOnce : (false || pmB.functions.any (·.name == ResidentReferenceCount.incrementOnceName) ||
            pmB.exports.contains ResidentReferenceCount.incrementOnceName) = true
        · simp only [hResOnce, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy; cases hy
        · simp only [hResOnce, Bool.false_eq_true, ↓reduceIte] at hy ⊢
          obtain ⟨bindings, hBind, hy⟩ := except_bind_eq_ok hy
          rw [except_bind_mapM_congr hBind (fun ⟨op, ord⟩ _ => by
            have h11 : 1 ≤ coreFamilyOfName (ResidentReferenceCount.incrementName ord) := by
              have := coreFamilyOfName_inc ord; omega
            have ⟨hIA, hIB⟩ := extRel_any_imp_eq hCtx hRel h11
            have hFA := extRel_any_fn_eq hCtx hRel h11
            dsimp only; rw [hIA, hIB]; simp only [Array.any_push, hFA])]
          have hBindIncPos : ∀ b ∈ bindings.toList, 1 ≤ coreFamilyOfName (rrcBNm b) :=
            array_mapM_all (fun ⟨op, ord⟩ _ bb hbb => by
              dsimp only at hbb
              split at hbb
              · simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hbb; cases hbb
              · cases op with
                | inc amount check =>
                    obtain ⟨fn, hFn, hbb⟩ := except_bind_eq_ok hbb
                    simp only [pure, Except.pure, Except.ok.injEq] at hbb; subst hbb
                    have := coreFamilyOfName_inc ord; dsimp only [rrcBNm]; omega
                | _ =>
                    simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hbb; cases hbb) hBind
          have hPushA0 : pmA.functions.push rrcIncOnceFn =
              skelSrc ++ #[{ hRel.probeB with body := hRel.probeB.body ++ extBlocks }] ++ fr.actual ++ (hRel.newFns.push rrcIncOnceFn) := by
            rw [hRel.fnsA]; simp only [Array.push_eq_append, Array.append_assoc]
          have hPushB0 : pmB.functions.push rrcIncOnceFn =
              skelSrc ++ skelStubs ++ #[hRel.probeB] ++ fr.earlier ++ (hRel.newFns.push rrcIncOnceFn) := by
            rw [hRel.fnsB]; simp only [Array.push_eq_append, Array.append_assoc]
          rw [hPushB0] at hy; rw [hPushA0]
          rw [(extRel_map_rtRewrite fr hCtx hRel.probeB (hRel.newFns.push rrcIncOnceFn) (rrcRewriteInstr _) (instruction_mapCalls_isRuntimeCallMap _)).2] at hy
          rw [(extRel_map_rtRewrite fr hCtx hRel.probeB (hRel.newFns.push rrcIncOnceFn) (rrcRewriteInstr _) (instruction_mapCalls_isRuntimeCallMap _)).1]
          obtain ⟨outB, hLB, hy⟩ := except_bind_eq_ok hy
          have hMapN : ∀ (names' : Std.HashMap RuntimeOp Name),
              let probeB' : Function := { hRel.probeB with body := hRel.probeB.body.map (rrcRewriteInstr names') }
              let newFns0 := (hRel.newFns.push rrcIncOnceFn).map fun f => { f with body := f.body.map (rrcRewriteInstr names') }
              ∀ (hLB' : ForIn.forIn (m := Except ResidentReferenceCount.LinkError) bindings (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0)
                  (fun b fns => do
                    if fns.any (·.name == rrcBNm b) then throw (.reservedDeclaration (rrcBNm b))
                    pure (.yield (fns.push (rrcBFn b)))) = Except.ok outB),
              ∃ (probeB'' : Function) (tail' : Array Function),
                probeB'' = probeB' ∧
                probeB''.name = hRel.probeB.name ∧
                outB = skelSrc ++ skelStubs ++ #[probeB''] ++ fr.earlier ++ tail' ∧
                ForIn.forIn (m := Except ResidentReferenceCount.LinkError) bindings (skelSrc ++ #[{ probeB'' with body := probeB''.body ++ extBlocks }] ++ fr.actual ++ newFns0)
                  (fun b fns => do
                    if fns.any (·.name == rrcBNm b) then throw (.reservedDeclaration (rrcBNm b))
                    pure (.yield (fns.push (rrcBFn b)))) =
                  Except.ok (skelSrc ++ #[{ probeB'' with body := probeB''.body ++ extBlocks }] ++ fr.actual ++ tail') := by
            intro names' probeB' newFns0 hLB'
            have hLoop : ∀ (ls : List rrcBinding) (tail out : Array Function),
                (∀ b ∈ ls, 1 ≤ coreFamilyOfName (rrcBNm b)) →
                ForIn.forIn (m := Except ResidentReferenceCount.LinkError) ls (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail)
                  (fun b fns => do
                    if fns.any (·.name == rrcBNm b) then throw (.reservedDeclaration (rrcBNm b))
                    pure (.yield (fns.push (rrcBFn b)))) = .ok out →
                ∃ tail', out = skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail' ∧
                  ForIn.forIn (m := Except ResidentReferenceCount.LinkError) ls (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail)
                    (fun b fns => do
                      if fns.any (·.name == rrcBNm b) then throw (.reservedDeclaration (rrcBNm b))
                      pure (.yield (fns.push (rrcBFn b)))) =
                    .ok (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail') := by
              intro ls; induction ls with
              | nil =>
                  intro tail out _ hB; simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hB ⊢
                  subst hB; exact ⟨tail, rfl, rfl⟩
              | cons b tl ih =>
                  intro tail out hP hB; rw [List.forIn_cons] at hB ⊢
                  have hFake : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
                      { pmA with functions := skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail }
                      { pmB with functions := skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail } :=
                    ⟨probeB', tail, hRel.rtImps, hRel.rtImpsAllRt, hRel.probeName,
                    hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), rfl, rfl, hRel.impsB, hRel.impsA,
                      hRel.rtEq, hRel.expEq, hRel.globEq, hRel.initEq, hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩
                  rw [extRel_any_fn_eq hCtx hFake (hP b List.mem_cons_self)]
                  by_cases hC : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail).any (·.name == rrcBNm b) = true
                  · simp only [hC, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hB; cases hB
                  · simp only [hC, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hB ⊢
                    have hPushB : (skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ tail).push (rrcBFn b) =
                        skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ (tail.push (rrcBFn b)) := by
                      simp only [Array.push_eq_append, Array.append_assoc]
                    have hPushA : (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail).push (rrcBFn b) =
                        skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ (tail.push (rrcBFn b)) := by
                      simp only [Array.push_eq_append, Array.append_assoc]
                    rw [hPushB] at hB; rw [hPushA]
                    exact ih (tail.push (rrcBFn b)) out (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hB
            rw [← Array.forIn_toList] at hLB'
            obtain ⟨tail', h1, h2⟩ := hLoop bindings.toList newFns0 outB hBindIncPos hLB'
            exact ⟨probeB', tail', rfl, rfl, h1, by rw [← Array.forIn_toList]; exact h2⟩
          have hLB'' : ForIn.forIn (m := Except ResidentReferenceCount.LinkError) bindings _
              (fun b fns => do
                if fns.any (·.name == rrcBNm b) then throw (.reservedDeclaration (rrcBNm b))
                pure (.yield (fns.push (rrcBFn b)))) = Except.ok outB :=
            Eq.trans (array_forIn_congr_except fun b _ _ => by cases b; rfl) hLB
          obtain ⟨probeB', tail', hPB'Eq, hPB'Nm, hOutB, hLA⟩ := hMapN _ hLB''
          rw [array_forIn_congr_except (g := fun b fns => do
            if fns.any (·.name == rrcBNm b) then throw (.reservedDeclaration (rrcBNm b))
            pure (.yield (fns.push (rrcBFn b)))) (fun b _ _ => by cases b; rfl)]
          conv at hLA => lhs; rw [hPB'Eq]
          rw [hLA, except_bind_ok]
          simp only [pure, Except.pure, Except.ok.injEq] at hy ⊢; subst hy
          have ⟨hExtA, hExtB⟩ := extRel_filter_ext_imps hCtx hRel
          have hCol : collectRuntimeOps (skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ tail') =
              collectRuntimeOps outB := by
            rw [hOutB]; exact extRel_collectRuntimeOps_eq fr hCtx probeB' tail'
          refine ⟨_, rfl, ⟨⟨probeB', tail',
            (collectRuntimeOps outB).mapIdx runtimeImport,
            rtImpsAllRt_mapIdx _, hPB'Nm.trans hRel.probeName,
            by rw [hPB'Eq]; exact hRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _), hOutB, rfl,
            by simp only [hExtB, Array.append_empty], by simp only [hCol, hExtA], hCol,
            rfl, hRel.globEq, hRel.initEq, rfl, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩⟩, ?_⟩
          intro e he; rw [← Array.foldl_toList] at he
          rcases foldl_addUnique_mem_or bindings.toList rrcBNm pmB.exports e (by simpa [rrcBNm] using he) with hOld | ⟨b, hb, rfl⟩
          · exact Or.inl hOld
          · exact Or.inr (hBindIncPos b hb)
  · -- 13. `.releases`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentRelease.internalizeReleases at hy ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
      hRel.memEq, hRel.expEq, hRel.cdescEq] at hy ⊢
    cases hMem : (pmB.memory == some ResidentRuntime.residentMemory) with
    | false => simp [hMem] at hy
    | true =>
        simp only [hMem, ↓reduceIte] at hy ⊢
        -- `specializeCheckedDecrements` is identity on `functions` (droppableKinds = #[]) and preserves `ExtPlan1Rel`!
        have hSpecId : ∀ (fs : Array Function), fs.map ResidentRelease.specializeCheckedDecrementFunction = fs := by
          intro fs; apply Array.ext (by simp)
          intro i _ _; simp [ResidentRelease.specializeCheckedDecrementFunction_eq]
        have hSpecCol : collectRuntimeOps pmA.functions = collectRuntimeOps pmB.functions := by
          rw [hRel.fnsA, hRel.fnsB]; exact extRel_collectRuntimeOps_eq fr hCtx hRel.probeB hRel.newFns
        have ⟨hExtA, hExtB⟩ := extRel_filter_ext_imps hCtx hRel
        have hSpecRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
            (ResidentRelease.specializeCheckedDecrements pmA)
            (ResidentRelease.specializeCheckedDecrements pmB) :=
          ⟨hRel.probeB, hRel.newFns, (collectRuntimeOps pmB.functions).mapIdx runtimeImport,
            rtImpsAllRt_mapIdx _, hRel.probeName,
            hRel.probeSafe,
            by simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, hRel.fnsB],
            by simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, hRel.fnsA],
            by simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, hExtB, Array.append_empty],
            by simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, hSpecCol, hExtA],
            by simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, hSpecCol],
            hRel.expEq, hRel.globEq, hRel.initEq, hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩
        let sA := ResidentRelease.specializeCheckedDecrements pmA
        let sB := ResidentRelease.specializeCheckedDecrements pmB
        -- Compare reservedNames check on `pmA` vs `pmB` (`internalizeReleases` checks `reserved module`!)
        have hResEq : ∀ nm, 1 ≤ coreFamilyOfName nm → rrelReserved pmA nm = rrelReserved pmB nm := by
          intro nm hPos
          unfold rrelReserved
          have ⟨hIA, hIB⟩ := extRel_any_imp_eq hCtx hRel hPos
          have hFA := extRel_any_fn_eq hCtx hRel hPos
          rw [hIA, hIB, hFA, hRel.expEq]
        have hFindRes : ∀ (ls : List Name), (∀ nm ∈ ls, 1 ≤ coreFamilyOfName nm) →
            ls.find? (rrelReserved pmA) = ls.find? (rrelReserved pmB) := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro hP; rw [List.find?_cons, List.find?_cons, hResEq a (hP a List.mem_cons_self)]
              cases rrelReserved pmB a with
              | true => rfl
              | false => exact ih fun x hx => hP x (List.mem_cons_of_mem _ hx)
        have hRecEq := extRel_any_fn_eq hCtx hSpecRel (nm := ResidentAllocator.recycleName) (by decide +kernel)
        rw [hSpecRel.rtEq]
        rw [hFindRes _ (fun nm hnm => by
          rcases List.mem_cons.mp hnm with rfl | hnm
          · have h12 : coreFamilyOfName ResidentRelease.releaseHeaderName = 12 := by decide +kernel
            omega
          · rcases List.mem_cons.mp hnm with rfl | hnm
            · have h12 : coreFamilyOfName ResidentRelease.decrementOnceName = 12 := by decide +kernel
              omega
            · rw [List.map_map] at hnm; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hnm
              dsimp only [Function.comp_def]; have := coreFamilyOfName_release p.2; omega), hRecEq]
        cases hF : ((ResidentRelease.releaseHeaderName :: ResidentRelease.decrementOnceName :: _).find? (rrelReserved pmB)) with
        | some nm => rw [hF] at hy; cases hy
        | none =>
            rw [hF] at hy; dsimp only at hy ⊢
            cases hDec : ResidentRelease.decrementOnceFunction pmB.closureDescriptors
                (sB.functions.any (·.name == ResidentAllocator.recycleName)) with
            | error e => rw [hDec] at hy; cases hy
            | ok decOnce =>
                rw [hDec] at hy; dsimp only at hy ⊢
                split at hy
                · cases hy
                · rename_i wraps hWraps
                  simp only [Except.ok.injEq] at hy ⊢; subst hy
                  let rews := ((sB.runtimeOperations.filter ResidentRelease.isRelease).foldl
                    Fir.Wasm.addUnique (sB.runtimeOperations.filter fun op =>
                      ResidentRelease.isRelease op && (sB.runtimeOperations.filter ResidentRelease.isRelease).contains op)).toList.zipIdx.map fun p => (p.1, ResidentRelease.releaseName p.2)
                  have hMap := extRel_map_rtRewrite fr hCtx hSpecRel.probeB hSpecRel.newFns
                    (rrelRewriteInstr rews) (instruction_mapCalls_isRuntimeCallMap _)
                  let probeB' : Function := { hSpecRel.probeB with body := hSpecRel.probeB.body.map (rrelRewriteInstr rews) }
                  let newFns0 := hSpecRel.newFns.map (rrelRewriteFn rews)
                  have hFnsA0 : sA.functions.map (rrelRewriteFn rews) =
                      skelSrc ++ #[{ probeB' with body := probeB'.body ++ extBlocks }] ++ fr.actual ++ newFns0 := by
                    rw [hSpecRel.fnsA]; exact hMap.1
                  have hFnsB0 : sB.functions.map (rrelRewriteFn rews) =
                      skelSrc ++ skelStubs ++ #[probeB'] ++ fr.earlier ++ newFns0 := by
                    rw [hSpecRel.fnsB]; exact hMap.2
                  have hCol : collectRuntimeOps (sA.functions.map (rrelRewriteFn rews) ++ #[ResidentRelease.releaseHeaderFunction, decOnce] ++ wraps.toArray) =
                      collectRuntimeOps (sB.functions.map (rrelRewriteFn rews) ++ #[ResidentRelease.releaseHeaderFunction, decOnce] ++ wraps.toArray) := by
                    rw [hFnsA0, hFnsB0]
                    simpa [Array.append_assoc] using extRel_collectRuntimeOps_eq fr hCtx probeB' (newFns0 ++ #[ResidentRelease.releaseHeaderFunction, decOnce] ++ wraps.toArray)
                  have ⟨hExtSA, hExtSB⟩ := extRel_filter_ext_imps hCtx hSpecRel
                  refine ⟨_, rfl, ⟨⟨probeB', newFns0 ++ #[ResidentRelease.releaseHeaderFunction, decOnce] ++ wraps.toArray,
                    (collectRuntimeOps (sB.functions.map (rrelRewriteFn rews) ++ #[ResidentRelease.releaseHeaderFunction, decOnce] ++ wraps.toArray)).mapIdx runtimeImport,
                    rtImpsAllRt_mapIdx _, hSpecRel.probeName,
                    hSpecRel.probeSafe.map (instruction_mapCalls_isRuntimeCallMap _),
                    by rw [hFnsB0]; simp only [Array.append_assoc],
                    by rw [hFnsA0]; simp only [Array.append_assoc],
                    by simp only [sB, rews, hExtSB, Array.append_empty],
                    by simp only [sA, sB, rews, hCol, hExtSA], hCol,
                    rfl, hSpecRel.globEq, hSpecRel.initEq, hSpecRel.memEq, hSpecRel.dataEq, hSpecRel.cdEq, hSpecRel.cdescEq⟩⟩, ?_⟩
                  intro e he
                  rcases foldl_addUnique_mem_or rews Prod.snd pmB.exports e he with hOld | ⟨p, hp, rfl⟩
                  · exact Or.inl hOld
                  · obtain ⟨q, _, hEq⟩ := List.mem_map.mp hp
                    have h12 : coreFamilyOfName p.2 = 12 := by rw [← hEq]; exact coreFamilyOfName_release q.2
                    exact Or.inr (by omega)
  · -- 14. `.tagSetters`
    refine hTransf _ _ (fun y hy => ?_) hOkB
    unfold ResidentMutation.internalizeTagSetters at hy ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, hRel.memEq, hRel.rtEq, hRel.expEq] at hy ⊢
    cases hMem : (pmB.memory == some ResidentRuntime.residentMemory) with
    | false =>
        simp only [hMem, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
        cases hy
    | true =>
        simp only [hMem, ↓reduceIte] at hy ⊢
        obtain ⟨bindings, hBind, hy⟩ := except_bind_eq_ok hy
        rw [except_bind_mapM_congr hBind (fun ⟨op, ord⟩ _ => by
          have h13 : 1 ≤ coreFamilyOfName (ResidentMutation.tagSetterName ord) := by
            have := coreFamilyOfName_tagSetter ord; omega
          have ⟨hIA, hIB⟩ := extRel_any_imp_eq hCtx hRel h13
          have hFA := extRel_any_fn_eq hCtx hRel h13
          dsimp only; rw [hIA, hIB, hFA])]
        obtain ⟨res, hRes, hy⟩ := except_bind_eq_ok hy
        simp only [pure, Except.pure, Except.ok.injEq] at hy; subst hy
        obtain ⟨x, hx, hR, hE⟩ := extPlan1Rel_rmutInternalizeBindings hCtx hRel bindings (fun b hb =>
          array_mapM_all (P := fun x => 1 ≤ coreFamilyOfName (rmutBNm x)) (fun ⟨op, ord⟩ _ bb hbb => by
            split at hbb
            · simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hbb; cases hbb
            · obtain ⟨fn, hFn, hbb⟩ := except_bind_eq_ok hbb
              simp only [pure, Except.pure, Except.ok.injEq] at hbb; subst hbb
              have := coreFamilyOfName_tagSetter ord; dsimp only [rmutBNm]; omega) hBind b hb) hRes
        rw [hx, except_bind_ok]; exact ⟨x, rfl, hR, hE⟩

/-- Induction over a list of Plan 1 steps. -/
theorem extPlan1Rel_steps_commutes
    (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
    (steps : List ResidentLinker.Step)
    (hSub : ∀ s ∈ steps, s ∈ #[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
      .readProjections, .allocator, .closureProjections, .closureMatches, .constructors,
      .immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters].toList)
    (off : .getObjTagNatAvailable ∈ steps → ∀ i ∈ extImps.toList,
      i.declaration? ≠ some ResidentRuntime.getObjTagNatDeclaration)
    {pmA pmB pmB' : Fir.Wasm.Module}
    (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)
    (hOkB : rlApplySteps false steps pmB = .ok pmB') :
    ∃ pmA', rlApplySteps false steps pmA = .ok pmA' ∧
      Nonempty (ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA' pmB') ∧
      (∀ e ∈ pmB'.exports.toList, e ∈ pmB.exports.toList ∨ 1 ≤ coreFamilyOfName e) := by
  induction steps generalizing pmA pmB with
  | nil =>
      simp only [rlApplySteps, pure, Except.pure, Except.ok.injEq] at hOkB ⊢
      subst hOkB; exact ⟨pmA, rfl, ⟨hRel⟩, fun _ h => Or.inl h⟩
  | cons s tl ih =>
      unfold rlApplySteps at hOkB ⊢
      simp only [Bind.bind, Except.bind] at hOkB ⊢
      cases hStepB : rlApplyStep false s pmB with
      | error e => rw [hStepB] at hOkB; cases hOkB
      | ok midB =>
          rw [hStepB] at hOkB
          obtain ⟨midA, hStepA, ⟨hMidRel⟩, hExp1⟩ := extPlan1Rel_step_commutes hCtx (hSub s List.mem_cons_self) (fun eq => off (eq ▸ List.mem_cons_self)) hRel hStepB
          rw [hStepA]
          obtain ⟨finA, hFinA, hFinRel, hExp2⟩ := ih (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) (fun h => off (List.mem_cons_of_mem _ h)) hMidRel hOkB
          exact ⟨finA, hFinA, hFinRel, fun e he => (hExp2 e he).elim (hExp1 e) Or.inr⟩

end ExtRelHelpers

end Fir.Compiler.LinkCoverageGeneral

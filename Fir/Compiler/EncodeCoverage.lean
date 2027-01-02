module

public import Lean.Elab.Command
meta import Lean.Elab.Command
public import Fir.Compiler.RoutedCoverage
public import Fir.Wasm.Emit.Binary
public import Fir.Wasm.Emit.BinaryNames
public import Fir.Wasm.Emit.ResidentLinker
public import Fir.Wasm.RuntimeOpLaws
public import Fir.Wasm.ValidateLaws
public import Std.Data.HashSet.Lemmas
public import Std.Data.HashMap.Lemmas
import Fir.LeanIR.CoreBodies
import all Fir.LeanIR.FloatPrimitives
import all Fir.Compiler.RoutedCoverage
import all Fir.Wasm.Emit.Binary
import all Fir.Wasm.Emit.BinaryNames
import all Fir.Wasm.Emit.CachedExport
import all Fir.Wasm.Symbol
import all Fir.Wasm.Validate

/-!
# Stage 3 of `Covers (binaryBackend)`: Binary Encoding & Name-Preparation Coverage

This module proves the pure-`Fir/` encoding and pre-link name-preparation stages
of `Fir.Compiler.Contract.compileBinaryArtifact`:

1. **Part 1 — Binary encoder coverage (`encode_ok_of_validateModule`,
   `encode_ok_of_validated_closed`):**
   Every symbolically validated `Fir.Wasm.Module` (`validateModule m = .ok ()`)
   encodes cleanly via both `Fir.Wasm.Emit.encode` and
   `Fir.Wasm.Emit.encodeValidated` with **zero** additional side conditions
   (neither `imports = #[]` nor `memory.isSome` is required for encoding).
2. **Part 2 — Pre-link name-preparation coverage (`prepare_preserves_validateModule`,
   `prepare_preserves_cacheGuard`, `prepare_ok_of_routed`):**
   Under `PrepareSafe m` (no non-defined referenced name uses the `#fir$.` escape
   prefix, and `memory.exportName` does not collide with renamed exports),
   `Fir.Wasm.Emit.BinaryNames.prepare` preserves `validateModule = .ok ()`,
   `AllInitializersHaveCacheGuard`, export readiness, and `encode` success.
   For `binaryBackend.Supported`, `residentImplements_not_escaped` discharges
   the non-escaped external invariant automatically by kernel reduction over
   `ResidentLinker.residentFamilies`.
3. **Part 3 — Composition with `RoutedCoverage` (`routed_then_prepared_ok_of_accepted`,
   `prepared_then_routed_ok_of_accepted`, `compileBinaryArtifact_of_linked_valid`):**
   Composes Stages 1–3 unconditionally for every `Accepted` +
   `binaryBackend.Supported` module, both in the `routed → prepare` order and in
   `compileBinaryArtifact`'s exact
   `lowerWithTailCalls → BinaryNames.prepare → CachedExport.route → encode` order.
-/

@[expose] public section

namespace Fir.Compiler.EncodeCoverage

open Lean
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage

/-! ## Local private-declaration aliases (no extra axioms, no edits to `Fir/Wasm/*`) -/

section PrivateAliases

open Lean Elab Command in
local elab "open_priv " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let hidden := mkPrivateNameCore mod.getId decl.getId
  let full := if env.contains hidden then hidden else decl.getId
  unless env.contains full do
    throwError "declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

namespace Internal

-- `Fir.Wasm.Emit.Binary` private helpers
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.encodeCore as binEncodeCore
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.encodeFunctionBody as binEncodeFunctionBody
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.encodeInstruction as binEncodeInstruction
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.encodeInstructions as binEncodeInstructions
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.encodeInstruction_unfold as binEncodeInstructionUnfold
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.encodeInstructions_unfold as binEncodeInstructionsUnfold
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.encodeExport as binEncodeExport
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.buildEncodeIndex as binBuildEncodeIndex
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.buildLocalIndex as binBuildLocalIndex
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.findLabelIndex? as binFindLabelIndex?
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.importCallTarget as binImportCallTarget
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.insertCallTarget as binInsertCallTarget
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.EncodeIndex as BinEncodeIndex
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.EncodeIndex.callTargets as binIdxCallTargets
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.EncodeIndex.functionTargets as binIdxFunctionTargets
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.Context as BinContext
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.Context.mk as binCtxMk
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.Context.module as binCtxModule
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.Context.index as binCtxIndex
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.Context.function as binCtxFunction
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.Context.localIndices as binCtxLocalIndices
open_priv Fir.Wasm.Emit.Binary Fir.Wasm.Emit.Context.labels as binCtxLabels

-- `Fir.Wasm.Validate` private helpers
open_priv Fir.Wasm.Validate Fir.Wasm.validateModuleShapeWithIndex as valModuleShapeWithIndex
open_priv Fir.Wasm.Validate Fir.Wasm.validateLazyCacheInitializers as valLazyCacheInitializers
open_priv Fir.Wasm.Validate Fir.Wasm.validateFunctionWithIndex as valFunctionWithIndex
open_priv Fir.Wasm.Validate Fir.Wasm.firstDuplicateIndexed? as valFirstDup?
open_priv Fir.Wasm.Validate Fir.Wasm.hashSetOfArray as valHashSetOfArray
open_priv Fir.Wasm.Validate Fir.Wasm.insertDeclarationCall as valInsertDeclCall
open_priv Fir.Wasm.Validate Fir.Wasm.firstDuplicateIndexed?_none_nodup as valFirstDupNoneNodup

-- `CachedExport` & `RoutedCoverage` private helpers
open_priv Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.CachedExport.routeOne as ceRouteOne
open_priv Fir.Compiler.RoutedCoverage Fir.Compiler.RoutedCoverage.allInitializersHaveCacheGuard_of_lower as rcAllInitGuardOfLower
open_priv Fir.Wasm.Validate Fir.Wasm.duplicateScan as valDuplicateScan
open_priv Fir.Wasm.Validate Fir.Wasm.duplicatePassStep as valDuplicatePassStep
open_priv Fir.Wasm.Validate Fir.Wasm.duplicatePass_absent_of_nodup as valDuplicatePassAbsent
open_priv Fir.Wasm.Validate Fir.Wasm.checkUnaryPhysical as valCheckUnaryPhysical
open_priv Fir.Wasm.Validate Fir.Wasm.checkBinaryPhysical as valCheckBinaryPhysical
open_priv Fir.Wasm.Validate Fir.Wasm.checkLoadPhysical as valCheckLoadPhysical
open_priv Fir.Wasm.Validate Fir.Wasm.checkStorePhysical as valCheckStorePhysical

open_priv Fir.Wasm.Symbol Fir.Wasm.Symbol.escapedName as symEscapedName

-- `Fir.Wasm.Emit.BinaryNames` private helpers
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.operation as bnOperation
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.instructions as bnInstructions
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.rewrite as bnRewrite
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.register as bnRegister
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.table as bnTable
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.table_reference as bnTableReference

end Internal

end PrivateAliases

open Internal

/-! ## Local lawfulness instances -/

local instance : ReflBEq FVarId :=
  Fir.LeanIR.CoreBodies.fvarId_lawfulBEq.toReflBEq

local instance : LawfulBEq FVarId :=
  Fir.LeanIR.CoreBodies.fvarId_lawfulBEq

local instance : LawfulHashable FVarId where
  hash_eq _ _ h := by cases LawfulBEq.eq_of_beq h; rfl

local instance : LawfulHashable AbiKind where
  hash_eq _ _ h := by cases LawfulBEq.eq_of_beq h; rfl

local instance : LawfulHashable (Array AbiKind) where
  hash_eq _ _ h := by cases LawfulBEq.eq_of_beq h; rfl

local instance : LawfulHashable CallTarget where
  hash_eq _ _ h := by cases LawfulBEq.eq_of_beq h; rfl

local instance : LawfulBEq ImportKey where
  rfl := by
    intro a
    cases a with
    | runtime op =>
        change Fir.Wasm.instBEqImportKey.beq (.runtime op) (.runtime op) = true
        unfold Fir.Wasm.instBEqImportKey.beq
        exact beq_self_eq_true op
    | external n =>
        change Fir.Wasm.instBEqImportKey.beq (.external n) (.external n) = true
        unfold Fir.Wasm.instBEqImportKey.beq
        exact beq_self_eq_true n
  eq_of_beq := by
    intro a b h
    cases a with
    | runtime op1 =>
        cases b with
        | runtime op2 =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h
            exact congrArg ImportKey.runtime (LawfulBEq.eq_of_beq h)
        | external _ =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h
            cases h
    | external n1 =>
        cases b with
        | runtime _ =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h
            cases h
        | external n2 =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h
            exact congrArg ImportKey.external (beq_iff_eq.mp h)

local instance : LawfulHashable ImportKey where
  hash_eq _ _ h := by cases LawfulBEq.eq_of_beq h; rfl

/-! ## Shared collection / monad / validator helpers -/

private theorem ite_except_ok {ε α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then (Except.ok a : Except ε α) else Except.ok b) =
      Except.ok (if p then a else b) := by
  split <;> rfl

private theorem except_bind_ok_iff {ε α β : Type} {x : Except ε α} {k : α → Except ε β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem match_option_except_ok {ε α γ : Type} (o : Option γ) (a : α) (f : γ → α) :
    (match o with | none => (Except.ok a : Except ε α) | some x => Except.ok (f x)) =
      Except.ok (match o with | none => a | some x => f x) := by
  cases o <;> rfl

private theorem list_mapM_ok_of_forall {α β ε : Type} {f : α → Except ε β}
    (xs : List α) (h : ∀ x ∈ xs, ∃ y, f x = .ok y) :
    ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
      obtain ⟨y, hy⟩ := h x List.mem_cons_self
      obtain ⟨ys, hys⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys, Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem array_forM_ok_of_all {α ε : Type} (xs : Array α) {f : α → Except ε Unit}
    (hAll : ∀ x ∈ xs, f x = .ok ()) :
    xs.forM f = .ok () := by
  have go : ∀ (ys : List α), (∀ x ∈ ys, f x = .ok ()) → ys.forM f = .ok () := by
    intro ys h
    induction ys with
    | nil => rfl
    | cons y ys ih =>
        change f y >>= (fun _ => ys.forM f) = .ok ()
        rw [h y List.mem_cons_self]
        exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  rw [← Array.toArray_toList (xs := xs)]
  simp only [Array.forM_eq_forM, List.forM_toArray]
  exact go xs.toList fun x hx => hAll x (Array.mem_toList_iff.mp hx)

private theorem forIn_array_except_mono {α ε : Type} (xs : Array α)
    {body : α → Unit → Except ε (ForInStep Unit)}
    (hAll : ∀ x ∈ xs, body x () = .ok (.yield ())) :
    forIn xs () body = .ok () := by
  have go : ∀ (ys : List α),
      (∀ x ∈ ys, body x () = .ok (.yield ())) →
      forIn ys () body = .ok () := by
    intro ys h
    induction ys with
    | nil => rfl
    | cons y ys ih =>
        simp only [List.forIn_cons, h y List.mem_cons_self, Bind.bind, Except.bind]
        exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  rw [← Array.forIn_toList]
  exact go xs.toList fun x hx => hAll x (Array.mem_toList_iff.mp hx)

private theorem forIn_array_except_all {α ε : Type} (xs : Array α)
    {p : α → Prop} [DecidablePred p] {err : α → ε}
    (hRun : forIn xs PUnit.unit (fun x _ =>
      if p x then (Except.ok (ForInStep.yield PUnit.unit) : Except ε (ForInStep PUnit))
      else Except.error (err x)) = .ok PUnit.unit) :
    ∀ x ∈ xs, p x := by
  have go : ∀ (ys : List α),
      forIn ys PUnit.unit (fun x _ =>
        if p x then (Except.ok (ForInStep.yield PUnit.unit) : Except ε (ForInStep PUnit))
        else Except.error (err x)) = .ok PUnit.unit →
      ∀ x ∈ ys, p x := by
    intro ys h
    induction ys with
    | nil => intro x hx; cases hx
    | cons y ys ih =>
        intro x hx
        simp only [List.forIn_cons, Bind.bind, Except.bind, pure, Except.pure] at h
        by_cases hp : p y
        · simp only [hp, ↓reduceIte] at h
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hp
          · exact ih h x hx
        · simp only [hp, ↓reduceIte] at h; cases h
  intro x hx
  rw [← Array.forIn_toList] at hRun
  exact go xs.toList hRun x (Array.mem_toList_iff.mpr hx)

private theorem forIn_list_except_mono {α ε : Type} (xs : List α)
    {body : α → Unit → Except ε (ForInStep Unit)}
    (hAll : ∀ x ∈ xs, body x () = .ok (.yield ())) :
    forIn xs () body = .ok () := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.forIn_cons, hAll y List.mem_cons_self, Bind.bind, Except.bind]
      exact ih fun x hx => hAll x (List.mem_cons_of_mem _ hx)

private theorem valHashSetOfArray_contains_iff [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (values : Array α) (q : α) :
    (valHashSetOfArray values).contains q = true ↔ q ∈ values := by
  have go : ∀ (xs : List α) (s : Std.HashSet α),
      (xs.foldl (fun acc v => acc.insert v) s).contains q = true ↔
        s.contains q = true ∨ q ∈ xs := by
    intro xs
    induction xs with
    | nil => intro s; simp
    | cons x xs ih =>
        intro s
        rw [List.foldl_cons, ih]
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
        constructor
        · rintro ((h1 | h2) | h3)
          · exact Or.inr (Or.inl h1.symm)
          · exact Or.inl h2
          · exact Or.inr (Or.inr h3)
        · rintro (h1 | (h2 | h3))
          · exact Or.inl (Or.inr h1)
          · exact Or.inl (Or.inl h2.symm)
          · exact Or.inr h3
  unfold valHashSetOfArray
  rw [← Array.foldl_toList, go]
  simp [Array.mem_toList_iff]

private theorem valFirstDup_none_of_nodup {α : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (values : Array α)
    (unique : values.toList.Nodup) : valFirstDup? values = none := by
  let initial : Std.HashSet α := Std.HashSet.emptyWithCapacity values.size
  let duplicates := (values.toList.foldl valDuplicatePassStep (initial, initial)).2
  have passAbsent : ∀ query,
      (values.toList.foldl valDuplicatePassStep (initial, initial)).2.contains query = false :=
    valDuplicatePassAbsent values.toList initial initial unique
      (by
        intro query _
        change (Std.HashSet.emptyWithCapacity values.size : Std.HashSet α).contains query = false
        simp only [Std.HashSet.contains_emptyWithCapacity])
      (by
        intro query
        change (Std.HashSet.emptyWithCapacity values.size : Std.HashSet α).contains query = false
        simp only [Std.HashSet.contains_emptyWithCapacity])
  have noMatch : ∀ query ∈ values.toList, duplicates.contains query = false :=
    fun query _ => passAbsent query
  simpa [valDuplicateScan, initial, duplicates, Array.foldl_toList, Array.find?_eq_none]
    using noMatch

private theorem valFirstDup_none_iff_nodup {α : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (values : Array α) :
    valFirstDup? values = none ↔ values.toList.Nodup :=
  ⟨valFirstDupNoneNodup values, valFirstDup_none_of_nodup values⟩

private theorem hashMap_contains_eq_isSome_get? [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] {β : Type} (m : Std.HashMap α β) (k : α) :
    m.contains k = (m.get? k).isSome := by
  change m.contains k = (m[k]?).isSome
  cases h : m[k]? with
  | none =>
      have hF : m.contains k = false := by
        cases hc : m.contains k with
        | false => rfl
        | true =>
            have hSome := Std.HashMap.getElem?_eq_some_getElem (m := m) (a := k) hc
            rw [h] at hSome; cases hSome
      simp [hF]
  | some v =>
      have hT : m.contains k = true := by
        cases hc : m.contains k with
        | true => rfl
        | false =>
            have hNotMem : ¬ (k ∈ m) := by
              rw [← Std.HashMap.contains_iff_mem, hc]; decide
            have hNone : m[k]? = none := Std.HashMap.getElem?_eq_none hNotMem
            rw [h] at hNone; cases hNone
      simp [hT]

private theorem foldl_insertDeclCall_fns_contains
    (fns : List Fir.Wasm.Function) (init : Std.HashMap Name Signature) (q : Name) :
    (fns.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) init).contains q = true ↔
      init.contains q = true ∨ q ∈ fns.map (·.name) := by
  induction fns generalizing init with
  | nil => simp
  | cons fn rest ih =>
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.mem_cons]
      have hStep : (valInsertDeclCall init fn.name fn.signature).contains q = true ↔
          init.contains q = true ∨ q = fn.name := by
        unfold valInsertDeclCall
        cases hc : init.contains fn.name with
        | true =>
            simp only [↓reduceIte]
            exact ⟨Or.inl, fun h => h.elim id fun hEq => hEq ▸ hc⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert,
              Bool.or_eq_true, beq_iff_eq]
            exact ⟨fun h => by rcases h with rfl | h; exact Or.inr rfl; exact Or.inl h,
                   fun h => by rcases h with h | rfl; exact Or.inr h; exact Or.inl rfl⟩
      rw [hStep]
      exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
             fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩

private theorem foldl_insertDeclCall_imports_contains
    (imps : List Fir.Wasm.Import) (init : Std.HashMap Name Signature) (q : Name) :
    (imps.foldl (fun calls imp =>
      match imp.declaration? with
      | some name => valInsertDeclCall calls name imp.signature
      | none => calls) init).contains q = true ↔
      init.contains q = true ∨ ∃ imp ∈ imps, imp.declaration? = some q := by
  induction imps generalizing init with
  | nil => simp
  | cons imp rest ih =>
      rw [List.foldl_cons, ih]
      cases hD : imp.declaration? with
      | none =>
          constructor
          · rintro (h | ⟨i, hi, hid⟩)
            · exact Or.inl h
            · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, hid⟩
          · rintro (h | ⟨i, hi, hid⟩)
            · exact Or.inl h
            · rcases List.mem_cons.mp hi with rfl | hi
              · rw [hD] at hid; cases hid
              · exact Or.inr ⟨i, hi, hid⟩
      | some name =>
          have hStep : (valInsertDeclCall init name imp.signature).contains q = true ↔
              init.contains q = true ∨ q = name := by
            unfold valInsertDeclCall
            cases hc : init.contains name with
            | true =>
                simp only [↓reduceIte]
                exact ⟨Or.inl, fun h => h.elim id fun hEq => hEq ▸ hc⟩
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert,
                  Bool.or_eq_true, beq_iff_eq]
                exact ⟨fun h => by rcases h with rfl | h; exact Or.inr rfl; exact Or.inl h,
                       fun h => by rcases h with h | rfl; exact Or.inr h; exact Or.inl rfl⟩
          rw [hStep]
          constructor
          · rintro ((h1 | rfl) | ⟨i, hi, hid⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨imp, List.mem_cons_self, hD⟩
            · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, hid⟩
          · rintro (h1 | ⟨i, hi, hid⟩)
            · exact Or.inl (Or.inl h1)
            · rcases List.mem_cons.mp hi with rfl | hi
              · rw [hD] at hid; cases hid; exact Or.inl (Or.inr rfl)
              · exact Or.inr ⟨i, hi, hid⟩

private theorem foldl_runtimeCalls_contains
    (imps : List Fir.Wasm.Import) (init : Std.HashSet RuntimeOp) (op : RuntimeOp) :
    (imps.foldl (fun calls imp =>
      match imp.operation? with
      | some o => calls.insert o
      | none => calls) init).contains op = true ↔
      init.contains op = true ∨ ∃ imp ∈ imps, imp.operation? = some op := by
  induction imps generalizing init with
  | nil => simp
  | cons imp rest ih =>
      rw [List.foldl_cons, ih]
      cases hO : imp.operation? with
      | none =>
          constructor
          · rintro (h | ⟨i, hi, hio⟩)
            · exact Or.inl h
            · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, hio⟩
          · rintro (h | ⟨i, hi, hio⟩)
            · exact Or.inl h
            · rcases List.mem_cons.mp hi with rfl | hi
              · rw [hO] at hio; cases hio
              · exact Or.inr ⟨i, hi, hio⟩
      | some o =>
          simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro ((rfl | h) | ⟨i, hi, hio⟩)
            · exact Or.inr ⟨imp, List.mem_cons_self, hO⟩
            · exact Or.inl h
            · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, hio⟩
          · rintro (h | ⟨i, hi, hio⟩)
            · exact Or.inl (Or.inr h)
            · rcases List.mem_cons.mp hi with rfl | hi
              · rw [hO] at hio; cases hio; exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨i, hi, hio⟩

private theorem validateModule_parts {m : Fir.Wasm.Module}
    (hValid : validateModule m = .ok ()) :
    validateModuleShape m = .ok () ∧
    m.lazyCacheInitializersValid = true ∧
    ∀ f ∈ m.functions, validateFunction m f = .ok () := by
  have hFns : ∀ f ∈ m.functions, validateFunction m f = .ok () := fun f hf =>
    validateFunction_ok_of_validateModule m f hValid (Array.mem_toList_iff.mpr hf)
  unfold validateModule at hValid
  simp only [Bind.bind, Except.bind] at hValid
  cases hShape : valModuleShapeWithIndex m.checkIndex m with
  | error _ => simp [hShape] at hValid
  | ok _ =>
      simp only [hShape] at hValid
      cases hLazy : valLazyCacheInitializers m with
      | error _ => simp [hLazy] at hValid
      | ok _ =>
          have hLazyB : m.lazyCacheInitializersValid = true := by
            unfold valLazyCacheInitializers at hLazy
            cases hB : m.lazyCacheInitializersValid with
            | true => rfl
            | false => simp [hB, throw, throwThe, MonadExceptOf.throw] at hLazy
          exact ⟨hShape, hLazyB, hFns⟩

private theorem validateModule_of_parts {m : Fir.Wasm.Module}
    (hShape : validateModuleShape m = .ok ())
    (hLazy : m.lazyCacheInitializersValid = true)
    (hFns : ∀ f ∈ m.functions, validateFunction m f = .ok ()) :
    validateModule m = .ok () := by
  unfold validateModule
  have hS : valModuleShapeWithIndex m.checkIndex m = .ok () := hShape
  have hL : valLazyCacheInitializers m = .ok () := by
    unfold valLazyCacheInitializers
    simp [hLazy, pure, Except.pure]
  simp only [Bind.bind, Except.bind, hS, hL]
  exact array_forM_ok_of_all m.functions hFns

/-! ## Part 1: Binary Encoder Coverage (`Fir.Wasm.Emit.encode` & `encodeValidated`) -/

private theorem binBuildLocalIndex_contains_iff (fn : Fir.Wasm.Function) (q : Name) :
    (binBuildLocalIndex fn).contains q = true ↔
      q ∈ (fn.params ++ fn.locals).toList.map (·.fst.name) := by
  have go : ∀ (xs : List (FVarId × AbiKind)) (m : Std.HashMap Name Nat) (next : Nat),
      (xs.foldl (fun (acc : Std.HashMap Name Nat × Nat) (p : FVarId × AbiKind) =>
        (if acc.1.contains p.1.name then acc.1 else acc.1.insert p.1.name acc.2, acc.2 + 1))
        (m, next)).1.contains q = true ↔
      m.contains q = true ∨ q ∈ xs.map (·.fst.name) := by
    intro xs
    induction xs with
    | nil => intro m next; simp
    | cons p rest ih =>
        intro m next
        rw [List.foldl_cons, ih]
        simp only [List.map_cons, List.mem_cons]
        have hStep : (if m.contains p.1.name then m else m.insert p.1.name next).contains q = true ↔
            m.contains q = true ∨ q = p.1.name := by
          cases hC : m.contains p.1.name with
          | true =>
              simp only [↓reduceIte]
              exact ⟨Or.inl, fun h => h.elim id fun hEq => hEq ▸ hC⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert,
                Bool.or_eq_true, beq_iff_eq]
              exact ⟨fun h => by rcases h with rfl | h; exact Or.inr rfl; exact Or.inl h,
                     fun h => by rcases h with h | rfl; exact Or.inr h; exact Or.inl rfl⟩
        rw [hStep]
        exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
               fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩
  unfold binBuildLocalIndex
  dsimp only
  rw [← Array.foldl_toList, go]
  simp

private theorem checkerLocalIndex_contains_iff (locals : Array (FVarId × AbiKind)) (q : Name) :
    (locals.foldl (init := Std.HashMap.emptyWithCapacity locals.size)
      (fun m (fv, k) => m.insert fv.name k)).contains q = true ↔
      q ∈ locals.toList.map (·.fst.name) := by
  have go : ∀ (xs : List (FVarId × AbiKind)) (m : Std.HashMap Name AbiKind),
      (xs.foldl (fun acc (p : FVarId × AbiKind) => acc.insert p.1.name p.2) m).contains q = true ↔
        m.contains q = true ∨ q ∈ xs.map (·.fst.name) := by
    intro xs
    induction xs with
    | nil => intro m; simp
    | cons p rest ih =>
        intro m
        rw [List.foldl_cons, ih]
        simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq,
          List.map_cons, List.mem_cons]
        exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inr (Or.inl h1.symm); exact Or.inl h2; exact Or.inr (Or.inr h3),
               fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inr h1); exact Or.inl (Or.inl h2.symm); exact Or.inr h3⟩
  rw [← Array.foldl_toList, go]
  simp

private theorem binBuildEncodeIndex_contains_iff (m : Fir.Wasm.Module) :
    (∀ name, (binIdxFunctionTargets (binBuildEncodeIndex m)).contains name = true ↔
      name ∈ m.functions.toList.map (·.name)) ∧
    (∀ target, (binIdxCallTargets (binBuildEncodeIndex m)).contains target = true ↔
      target ∈ m.imports.toList.map binImportCallTarget ∨
      ∃ fn ∈ m.functions.toList, target = .declaration fn.name) := by
  have goImp : ∀ (imps : List Fir.Wasm.Import) (init : Std.HashMap CallTarget Nat) (t : CallTarget),
      (imps.foldl (fun targets imp => binInsertCallTarget targets (binImportCallTarget imp) targets.size)
        init).contains t = true ↔
      init.contains t = true ∨ t ∈ imps.map binImportCallTarget := by
    intro imps
    induction imps with
    | nil => intro init t; simp
    | cons imp rest ih =>
        intro init t
        rw [List.foldl_cons, ih]
        simp only [List.map_cons, List.mem_cons]
        have hStep : (binInsertCallTarget init (binImportCallTarget imp) init.size).contains t = true ↔
            init.contains t = true ∨ t = binImportCallTarget imp := by
          unfold binInsertCallTarget
          cases hC : init.contains (binImportCallTarget imp) with
          | true =>
              simp only [↓reduceIte]
              exact ⟨Or.inl, fun h => h.elim id fun hEq => hEq ▸ hC⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert,
                Bool.or_eq_true, beq_iff_eq]
              exact ⟨fun h => by rcases h with rfl | h; exact Or.inr rfl; exact Or.inl h,
                     fun h => by rcases h with h | rfl; exact Or.inr h; exact Or.inl rfl⟩
        rw [hStep]
        exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
               fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩
  have goFn : ∀ (fns : List Fir.Wasm.Function)
      (calls : Std.HashMap CallTarget Nat) (functions : Std.HashMap Name Nat),
      let res := fns.foldl (fun (cs, fs) fn =>
        let idx := m.imports.size + fs.size
        (binInsertCallTarget cs (.declaration fn.name) idx,
          if fs.contains fn.name then fs else fs.insert fn.name idx)) (calls, functions)
      (∀ name, res.2.contains name = true ↔
        functions.contains name = true ∨ name ∈ fns.map (·.name)) ∧
      (∀ t, res.1.contains t = true ↔
        calls.contains t = true ∨ ∃ fn ∈ fns, t = .declaration fn.name) := by
    intro fns
    induction fns with
    | nil => intro calls functions; simp
    | cons fn rest ih =>
        intro calls functions
        dsimp only
        rw [List.foldl_cons]
        have ⟨hF, hC⟩ := ih
          (binInsertCallTarget calls (.declaration fn.name) (m.imports.size + functions.size))
          (if functions.contains fn.name then functions
            else functions.insert fn.name (m.imports.size + functions.size))
        constructor
        · intro name
          rw [hF]
          simp only [List.map_cons, List.mem_cons]
          have hStep : (if functions.contains fn.name then functions
              else functions.insert fn.name (m.imports.size + functions.size)).contains name = true ↔
              functions.contains name = true ∨ name = fn.name := by
            cases hc : functions.contains fn.name with
            | true =>
                simp only [↓reduceIte]
                exact ⟨Or.inl, fun h => h.elim id fun hEq => hEq ▸ hc⟩
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert,
                  Bool.or_eq_true, beq_iff_eq]
                exact ⟨fun h => by rcases h with rfl | h; exact Or.inr rfl; exact Or.inl h,
                       fun h => by rcases h with h | rfl; exact Or.inr h; exact Or.inl rfl⟩
          rw [hStep]
          exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
                 fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩
        · intro t
          rw [hC]
          have hStep : (binInsertCallTarget calls (.declaration fn.name)
              (m.imports.size + functions.size)).contains t = true ↔
              calls.contains t = true ∨ t = .declaration fn.name := by
            unfold binInsertCallTarget
            cases hc : calls.contains (.declaration fn.name) with
            | true =>
                simp only [↓reduceIte]
                exact ⟨Or.inl, fun h => h.elim id fun hEq => hEq ▸ hc⟩
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert,
                  Bool.or_eq_true, beq_iff_eq]
                exact ⟨fun h => by rcases h with rfl | h; exact Or.inr rfl; exact Or.inl h,
                       fun h => by rcases h with h | rfl; exact Or.inr h; exact Or.inl rfl⟩
          rw [hStep]
          constructor
          · rintro ((h1 | h2) | ⟨g, hg, rfl⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨fn, List.mem_cons_self, h2⟩
            · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, rfl⟩
          · rintro (h1 | ⟨g, hg, rfl⟩)
            · exact Or.inl (Or.inl h1)
            · rcases List.mem_cons.mp hg with rfl | hg
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr ⟨g, hg, rfl⟩
  unfold binBuildEncodeIndex
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have ⟨hF, hC⟩ := goFn m.functions.toList
    (m.imports.toList.foldl
      (fun targets imp => binInsertCallTarget targets (binImportCallTarget imp) targets.size) {})
    {}
  constructor
  · intro name
    rw [hF]
    simp
  · intro target
    rw [hC, goImp]
    simp

private theorem binBuildEncodeIndex_callTargets_get?_of_checkIndex
    {m : Fir.Wasm.Module} {target : CallTarget} {sig : Signature}
    (hSig : m.checkIndex.callSignature? target = some sig) :
    ∃ idx, (binIdxCallTargets (binBuildEncodeIndex m)).get? target = some idx := by
  have hCont : (binIdxCallTargets (binBuildEncodeIndex m)).contains target = true := by
    rw [(binBuildEncodeIndex_contains_iff m).2 target]
    cases target with
    | runtime op =>
        simp only [CheckIndex.callSignature?] at hSig
        cases hR : m.checkIndex.runtimeCalls.contains op with
        | false => simp [hR] at hSig
        | true =>
            have hRC : (m.imports.toList.foldl (fun calls imp =>
                match imp.operation? with
                | some o => calls.insert o
                | none => calls)
              (Std.HashSet.emptyWithCapacity m.runtimeOperations.size)).contains op = true := by
              rw [Array.foldl_toList]; exact hR
            rw [foldl_runtimeCalls_contains] at hRC
            rcases hRC with hEmp | ⟨imp, hImpMem, hImpOp⟩
            · simp at hEmp
            · left
              refine List.mem_map.mpr ⟨imp, hImpMem, ?_⟩
              unfold Import.operation? at hImpOp
              unfold binImportCallTarget
              cases hK : imp.key with
              | runtime o => rw [hK] at hImpOp; cases hImpOp; rfl
              | external _ => rw [hK] at hImpOp; cases hImpOp
    | declaration name =>
        have hC : m.checkIndex.declarationCalls.contains name = true := by
          rw [hashMap_contains_eq_isSome_get?]
          change (m.checkIndex.callSignature? (.declaration name)).isSome = true
          rw [hSig]; rfl
        have hDC : (m.functions.toList.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature)
            (m.imports.toList.foldl (fun calls imp =>
              match imp.declaration? with
              | some n => valInsertDeclCall calls n imp.signature
              | none => calls)
              (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size)))).contains name = true := by
          rw [Array.foldl_toList, Array.foldl_toList]; exact hC
        rw [foldl_insertDeclCall_fns_contains, foldl_insertDeclCall_imports_contains] at hDC
        rcases hDC with (hEmp | ⟨imp, hImpMem, hImpDecl⟩) | hFnMem
        · simp at hEmp
        · left
          refine List.mem_map.mpr ⟨imp, hImpMem, ?_⟩
          unfold Import.declaration? at hImpDecl
          unfold binImportCallTarget
          cases hK : imp.key with
          | external n => rw [hK] at hImpDecl; cases hImpDecl; rfl
          | runtime _ => rw [hK] at hImpDecl; cases hImpDecl
        · right
          obtain ⟨fn, hFn, hName⟩ := List.mem_map.mp hFnMem
          exact ⟨fn, hFn, congrArg CallTarget.declaration hName.symm⟩
  rw [hashMap_contains_eq_isSome_get?] at hCont
  cases hG : (binIdxCallTargets (binBuildEncodeIndex m)).get? target with
  | none => rw [hG] at hCont; cases hCont
  | some idx => exact ⟨idx, rfl⟩

private def LabelsAligned (chkLabels : List LabelTarget) (encLabels : List (Option FVarId)) : Prop :=
  ∀ label, (chkLabels.find? (·.fvarId.name == label.name)).isSome = true →
    (binFindLabelIndex? encLabels label).isSome = true

private theorem labelsAligned_nil : LabelsAligned [] [] := by
  intro label h; simp at h

private theorem labelsAligned_push_named {chkLabels encLabels}
    (h : LabelsAligned chkLabels encLabels) (lbl : FVarId) (s? : Option OperandStack) :
    LabelsAligned ({ fvarId := lbl, stack? := s? } :: chkLabels) (some lbl :: encLabels) := by
  intro label hFind
  unfold binFindLabelIndex?
  simp only [List.find?_cons] at hFind
  cases hEq : (lbl.name == label.name) with
  | true => simp
  | false =>
      simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hFind ⊢
      have hRec := h label hFind
      cases hIdx : binFindLabelIndex? encLabels label with
      | none => rw [hIdx] at hRec; cases hRec
      | some idx => simp

private theorem labelsAligned_push_none {chkLabels encLabels}
    (h : LabelsAligned chkLabels encLabels) :
    LabelsAligned chkLabels (none :: encLabels) := by
  intro label hFind
  unfold binFindLabelIndex?
  have hRec := h label hFind
  cases hIdx : binFindLabelIndex? encLabels label with
  | none => rw [hIdx] at hRec; cases hRec
  | some idx => simp

private structure EncodeCheckCompat (chkCtx : CheckContext) (encCtx : BinContext) : Prop where
  localsOk : ∀ fv kind, chkCtx.localKind? fv = some kind →
    ∃ idx, (binCtxLocalIndices encCtx).get? fv.name = some idx
  callsOk : ∀ target sig, chkCtx.callSignature? target = some sig →
    ∃ idx, (binIdxCallTargets (binCtxIndex encCtx)).get? target = some idx
  labelsOk : LabelsAligned chkCtx.labels (binCtxLabels encCtx)

mutual

private theorem binEncodeInstruction_ok_of_checkInstruction
    {chkCtx : CheckContext} {encCtx : BinContext}
    {stack? : Option OperandStack} {instr : Instruction} {flow : Flow}
    (hCompat : EncodeCheckCompat chkCtx encCtx)
    (hChk : checkInstruction chkCtx stack? instr = .ok flow) :
    ∃ bs, binEncodeInstruction encCtx instr = .ok bs := by
  cases instr with
  | localGet fvarId =>
      rw [symbolicValidatorLocalGet] at hChk
      cases hL : chkCtx.localKind? fvarId with
      | none => simp [hL] at hChk
      | some kind =>
          obtain ⟨idx, hIdx⟩ := hCompat.localsOk fvarId kind hL
          exact ⟨_, by rw [binEncodeInstructionUnfold]; dsimp only; simp only [hIdx, pure, Except.pure]; rfl⟩
  | localGetObject fvarId =>
      simp only [checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk
      cases hL : chkCtx.localKind? fvarId with
      | none => simp [hL] at hChk
      | some kind =>
          obtain ⟨idx, hIdx⟩ := hCompat.localsOk fvarId kind hL
          exact ⟨_, by rw [binEncodeInstructionUnfold]; dsimp only; simp only [hIdx, pure, Except.pure]; rfl⟩
  | localSet fvarId =>
      rw [symbolicValidatorLocalSet] at hChk
      cases hL : chkCtx.localKind? fvarId with
      | none => simp [hL] at hChk
      | some kind =>
          obtain ⟨idx, hIdx⟩ := hCompat.localsOk fvarId kind hL
          exact ⟨_, by rw [binEncodeInstructionUnfold]; dsimp only; simp only [hIdx, pure, Except.pure]; rfl⟩
  | call target =>
      rw [symbolicValidatorCall] at hChk
      cases hC : chkCtx.callSignature? target with
      | none => simp [hC] at hChk
      | some sig =>
          obtain ⟨idx, hIdx⟩ := hCompat.callsOk target sig hC
          exact ⟨_, by rw [binEncodeInstructionUnfold]; dsimp only; simp only [hIdx, pure, Except.pure]; rfl⟩
  | br label =>
      simp only [checkInstruction_unfold, CheckContext.findLabel?, Bind.bind, Except.bind,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hChk
      cases hF : chkCtx.labels.find? (·.fvarId.name == label.name) with
      | none => simp [hF] at hChk
      | some _ =>
          have hSome := hCompat.labelsOk label (by simp [hF])
          cases hIdx : binFindLabelIndex? (binCtxLabels encCtx) label with
          | none => rw [hIdx] at hSome; cases hSome
          | some idx =>
              exact ⟨_, by rw [binEncodeInstructionUnfold]; dsimp only; simp only [hIdx, pure, Except.pure]; rfl⟩
  | block label body =>
      simp only [checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk
      cases hB : checkInstructions
          { chkCtx with labels := { fvarId := label, stack? } :: chkCtx.labels } stack? body with
      | error _ => simp [hB] at hChk
      | ok bFlow =>
          have hCompat' : EncodeCheckCompat
              { chkCtx with labels := { fvarId := label, stack? } :: chkCtx.labels }
              (binCtxMk (binCtxModule encCtx) (binCtxIndex encCtx) (binCtxFunction encCtx)
                (binCtxLocalIndices encCtx) (some label :: binCtxLabels encCtx)) :=
            ⟨hCompat.localsOk, hCompat.callsOk,
              labelsAligned_push_named hCompat.labelsOk label stack?⟩
          obtain ⟨bs, hbs⟩ := binEncodeInstructions_ok_of_checkInstructions hCompat' #[] hB
          exact ⟨_, by rw [binEncodeInstructionUnfold]; dsimp only; simp only [hbs, Bind.bind, Except.bind, pure, Except.pure]; rfl⟩
  | loop label body =>
      simp only [checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk
      cases hB : checkInstructions
          { chkCtx with labels := { fvarId := label, stack? } :: chkCtx.labels } stack? body with
      | error _ => simp [hB] at hChk
      | ok bFlow =>
          have hCompat' : EncodeCheckCompat
              { chkCtx with labels := { fvarId := label, stack? } :: chkCtx.labels }
              (binCtxMk (binCtxModule encCtx) (binCtxIndex encCtx) (binCtxFunction encCtx)
                (binCtxLocalIndices encCtx) (some label :: binCtxLabels encCtx)) :=
            ⟨hCompat.localsOk, hCompat.callsOk,
              labelsAligned_push_named hCompat.labelsOk label stack?⟩
          obtain ⟨bs, hbs⟩ := binEncodeInstructions_ok_of_checkInstructions hCompat' #[] hB
          exact ⟨_, by rw [binEncodeInstructionUnfold]; dsimp only; simp only [hbs, Bind.bind, Except.bind, pure, Except.pure]; rfl⟩
  | ifElse thenBody elseBody =>
      simp only [checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk
      cases hIn : stack?.mapM (fun s => popKinds chkCtx.function.name s [.uint32]) with
      | error _ => simp [hIn] at hChk
      | ok brIn =>
          simp only [hIn] at hChk
          cases hT : checkInstructions chkCtx brIn thenBody with
          | error _ => simp [hT] at hChk
          | ok tFlow =>
              simp only [hT] at hChk
              cases hE : checkInstructions chkCtx brIn elseBody with
              | error _ => simp [hE] at hChk
              | ok eFlow =>
                  have hCompat' : EncodeCheckCompat chkCtx
                      (binCtxMk (binCtxModule encCtx) (binCtxIndex encCtx) (binCtxFunction encCtx)
                        (binCtxLocalIndices encCtx) (none :: binCtxLabels encCtx)) :=
                    ⟨hCompat.localsOk, hCompat.callsOk, labelsAligned_push_none hCompat.labelsOk⟩
                  obtain ⟨tb, htb⟩ := binEncodeInstructions_ok_of_checkInstructions hCompat' #[] hT
                  obtain ⟨eb, heb⟩ := binEncodeInstructions_ok_of_checkInstructions hCompat' #[] hE
                  exact ⟨_, by rw [binEncodeInstructionUnfold]; dsimp only; simp only [htb, heb, Bind.bind, Except.bind,
                    pure, Except.pure]; rfl⟩
  | _ => exact ⟨_, by rw [binEncodeInstructionUnfold]; dsimp only; rfl⟩
termination_by sizeOf instr

private theorem binEncodeInstructions_ok_of_checkInstructions
    {chkCtx : CheckContext} {encCtx : BinContext}
    {stack? : Option OperandStack} {instrs : List Instruction} {flow : Flow}
    (hCompat : EncodeCheckCompat chkCtx encCtx) (acc : Bytes)
    (hChk : checkInstructions chkCtx stack? instrs = .ok flow) :
    ∃ bs, binEncodeInstructions encCtx acc instrs = .ok bs := by
  cases instrs with
  | nil => exact ⟨acc, by rw [binEncodeInstructionsUnfold]; dsimp only; rfl⟩
  | cons instr rest =>
      simp only [checkInstructions, Bind.bind, Except.bind, pure, Except.pure] at hChk
      cases h1 : checkInstruction chkCtx stack? instr with
      | error _ => simp [h1] at hChk
      | ok f1 =>
          simp only [h1] at hChk
          cases h2 : checkInstructions chkCtx f1.fallthrough rest with
          | error _ => simp [h2] at hChk
          | ok f2 =>
              obtain ⟨b1, hb1⟩ := binEncodeInstruction_ok_of_checkInstruction hCompat h1
              obtain ⟨b2, hb2⟩ := binEncodeInstructions_ok_of_checkInstructions hCompat (acc ++ b1) h2
              exact ⟨b2, by rw [binEncodeInstructionsUnfold]; dsimp only; simp only [hb1, hb2, Bind.bind, Except.bind]⟩
termination_by sizeOf instrs

end

private theorem exports_in_functions_of_validateModuleShape
    {m : Fir.Wasm.Module} (hShape : validateModuleShape m = .ok ()) :
    ∀ name ∈ m.exports, name ∈ m.functions.map (·.name) := by
  unfold validateModuleShape valModuleShapeWithIndex at hShape
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hShape
  cases h1 : valFirstDup? (m.functions.map (·.name)) with
  | some _ => simp only [h1] at hShape; cases hShape
  | none =>
      simp only [h1] at hShape
      cases h2 : valFirstDup? m.closureDispatch with
      | some _ => simp only [h2] at hShape; cases hShape
      | none =>
          simp only [h2] at hShape
          cases h3 : valFirstDup? m.closureDescriptors with
          | some _ => simp only [h3] at hShape; cases hShape
          | none =>
              simp only [h3] at hShape
              split at hShape; · cases hShape
              cases hCov : runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) with
              | false => simp only [hCov, Bool.false_eq_true, ↓reduceIte] at hShape; cases hShape
              | true =>
                  simp only [hCov, ↓reduceIte] at hShape
                  cases h4 : validateOperations m.runtimeOperations.toList 0 with
                  | error _ => simp only [h4] at hShape; cases hShape
                  | ok _ =>
                      simp only [h4] at hShape
                      split at hShape; · cases hShape
                      cases hIK : valFirstDup? (m.imports.map (·.key)) with
                          | some _ => simp only [hIK, Option.isSome_some, ↓reduceIte] at hShape; cases hShape
                          | none =>
                              simp only [hIK, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hShape
                              cases h6 : valFirstDup? (m.imports.map fun i => (i.moduleName, i.itemName)) with
                              | some _ => simp only [h6] at hShape; cases hShape
                              | none =>
                                  simp only [h6] at hShape
                                  cases h7 : valFirstDup? (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) with
                                  | some _ => simp only [h7] at hShape; cases hShape
                                  | none =>
                                      simp only [h7] at hShape
                                      cases h8 : valFirstDup? m.exports with
                                      | some _ => simp only [h8] at hShape; cases hShape
                                      | none =>
                                          simp only [h8] at hShape
                                          split at hShape
                                          · cases hShape
                                          · rename_i v hExpLoop
                                            clear hShape
                                            cases v
                                            have go : ∀ (s : Std.HashSet Name) (xs : List Name),
                                                forIn (m := Except SymbolicError) xs PUnit.unit (fun name _ =>
                                                  if s.contains name = true then
                                                    Except.ok (ForInStep.yield PUnit.unit)
                                                  else Except.error (SymbolicError.unknownExport name)) = Except.ok PUnit.unit →
                                                ∀ name ∈ xs, s.contains name = true := by
                                              intro s xs h
                                              induction xs with
                                              | nil => intro _ hx; cases hx
                                              | cons x rest ih =>
                                                  intro name hMem
                                                  simp only [List.forIn_cons, Bind.bind, Except.bind] at h
                                                  cases hc : s.contains x with
                                                  | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
                                                  | true =>
                                                      simp only [hc, ↓reduceIte] at h
                                                      rcases List.mem_cons.mp hMem with rfl | hMem
                                                      · exact hc
                                                      · exact ih h name hMem
                                            rw [← Array.forIn_toList] at hExpLoop
                                            intro name hMem
                                            have hC : (valHashSetOfArray (m.functions.map (·.name))).contains name = true :=
                                              go _ m.exports.toList hExpLoop name (Array.mem_toList_iff.mpr hMem)
                                            rw [valHashSetOfArray_contains_iff] at hC
                                            exact hC

/-- **Part 1 (General Binary Encoder Coverage):**
Every symbolically validated `Fir.Wasm.Module` (`validateModule m = .ok ()`)
encodes cleanly via both `Fir.Wasm.Emit.encode` and
`Fir.Wasm.Emit.encodeValidated` with zero additional side conditions. -/
theorem encode_ok_of_validateModule {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    ∃ bytes, Fir.Wasm.Emit.encode m = .ok bytes ∧
      Fir.Wasm.Emit.encodeValidated m = .ok bytes := by
  have ⟨hShape, _, hFns⟩ := validateModule_parts hValid
  have hExportsIn := exports_in_functions_of_validateModuleShape hShape
  have hEncExp : ∃ exps,
      m.exports.toList.mapM (binEncodeExport (binBuildEncodeIndex m)) = .ok exps := by
    apply list_mapM_ok_of_forall
    intro name hMem
    have hInFn : name ∈ m.functions.map (·.name) :=
      hExportsIn name (Array.mem_toList_iff.mp hMem)
    have hCont : (binIdxFunctionTargets (binBuildEncodeIndex m)).contains name = true :=
      (binBuildEncodeIndex_contains_iff m).1 name |>.mpr
        (by simpa [Array.toList_map] using Array.mem_toList_iff.mpr hInFn)
    rw [hashMap_contains_eq_isSome_get?] at hCont
    cases hG : (binIdxFunctionTargets (binBuildEncodeIndex m)).get? name with
    | none => rw [hG] at hCont; cases hCont
    | some idx =>
        exact ⟨_, by unfold binEncodeExport; simp only [hG, pure, Except.pure]; rfl⟩
  have hEncFns : ∃ bodies,
      m.functions.toList.mapM (binEncodeFunctionBody m m.checkIndex (binBuildEncodeIndex m)) =
        .ok bodies := by
    apply list_mapM_ok_of_forall
    intro fn hFnMem
    have hValFn := hFns fn (Array.mem_toList_iff.mp hFnMem)
    obtain ⟨flow, hChk⟩ := checkInstructions_ok_of_validateFunction m fn hValFn
    have hCompat : EncodeCheckCompat (validationContext m.checkIndex m fn)
        (binCtxMk m (binBuildEncodeIndex m) fn (binBuildLocalIndex fn) []) := by
      refine ⟨?_, ?_, labelsAligned_nil⟩
      · intro fv kind hL
        simp only [validationContext, CheckContext.localKind?] at hL
        have hContChk : ((fn.params ++ fn.locals).foldl
            (init := Std.HashMap.emptyWithCapacity (fn.params ++ fn.locals).size)
            fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind).contains fv.name = true := by
          rw [hashMap_contains_eq_isSome_get?, hL]; rfl
        have hMem := (checkerLocalIndex_contains_iff (fn.params ++ fn.locals) fv.name).mp hContChk
        have hContEnc := (binBuildLocalIndex_contains_iff fn fv.name).mpr hMem
        rw [hashMap_contains_eq_isSome_get?] at hContEnc
        cases hG : (binBuildLocalIndex fn).get? fv.name with
        | none => rw [hG] at hContEnc; cases hContEnc
        | some idx => exact ⟨idx, rfl⟩
      · intro target sig hC
        simp only [validationContext, CheckContext.callSignature?] at hC
        exact binBuildEncodeIndex_callTargets_get?_of_checkIndex hC
    obtain ⟨bodyBytes, hBody⟩ := binEncodeInstructions_ok_of_checkInstructions hCompat #[] hChk
    have hChk' : checkInstructions
        { module := m
          function := fn
          locals := (fn.params ++ fn.locals).toList
          localIndex? := some <| (fn.params ++ fn.locals).foldl
            (init := Std.HashMap.emptyWithCapacity (fn.params ++ fn.locals).size)
            fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
          index? := some m.checkIndex }
        (some []) fn.body = .ok flow := hChk
    cases hFB : binEncodeFunctionBody m m.checkIndex (binBuildEncodeIndex m) fn with
    | ok bs => exact ⟨bs, rfl⟩
    | error err =>
        exfalso
        unfold binEncodeFunctionBody at hFB
        dsimp only at hFB
        rw [hBody] at hFB
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hFB
        rw [hChk'] at hFB
        cases hFB
  obtain ⟨exps, hExps⟩ := hEncExp
  obtain ⟨bodies, hBodies⟩ := hEncFns
  have hCoreFalse : ∃ bytes, binEncodeCore m false = .ok bytes := by
    unfold binEncodeCore
    cases hMem : m.memory with
    | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, hExps, hBodies,
          Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure, ite_except_ok]
        exact ⟨_, rfl⟩
    | some mem =>
        simp only [Bool.false_eq_true, ↓reduceIte, hExps, hBodies,
          Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure, ite_except_ok]
        exact ⟨_, rfl⟩
  obtain ⟨bytes, hBytes⟩ := hCoreFalse
  have hCoreTrue : binEncodeCore m true = .ok bytes := by
    rw [← hBytes]
    unfold binEncodeCore
    simp only [↓reduceIte, Bool.false_eq_true, hValid, Bind.bind, Except.bind, pure, Except.pure]
  exact ⟨bytes, hCoreTrue, hBytes⟩

/-- **Part 1 (Closed Validated Module Specialization):**
Any validated closed module with linear memory encodes cleanly via both
`Fir.Wasm.Emit.encode` and `Fir.Wasm.Emit.encodeValidated`. -/
theorem encode_ok_of_validated_closed {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (_hClosed : m.imports = #[])
    (_hMem : m.memory.isSome = true) :
    ∃ bytes, Fir.Wasm.Emit.encode m = .ok bytes ∧
      Fir.Wasm.Emit.encodeValidated m = .ok bytes :=
  encode_ok_of_validateModule hValid

/-! ## Part 2: Pre-Link Name Preparation Coverage (`Fir.Wasm.Emit.BinaryNames.prepare`) -/

/-- Structural predicate identifying the `#fir$.*` escaped name form produced
by `Fir.Wasm.Symbol.binaryName` on non-plain source names. -/
def isEscapedBinaryName : Name → Bool
  | .str (.str .anonymous "#fir$") _ => true
  | _ => false

private theorem isEscapedBinaryName_of_non_plain {n : Name}
    (hNotPlain : binaryPlain n = false) :
    isEscapedBinaryName (binaryName n) = true := by
  unfold binaryName
  simp only [hNotPlain, Bool.false_eq_true, ↓reduceIte]
  unfold symEscapedName
  rfl

private theorem binaryName_eq_self_of_plain {n : Name}
    (hPlain : binaryPlain n = true) :
    binaryName n = n := by
  unfold binaryName
  simp [hPlain]

/-- Name referenced inside a `RuntimeOp`, if any. -/
def runtimeOpRefName? : RuntimeOp → Option Name
  | .cacheSet n _ => some n
  | .partialApply n _ _ _ _ => some n
  | .closureMatches n _ _ => some n
  | .closureProj n _ _ _ _ => some n
  | _ => none

/-- Pre-link name-safety condition ensuring `BinaryNames.prepare` introduces no
name collisions with external declarations, closure targets, runtime-operation
keys, or `memory.exportName`. On `binaryBackend.Supported` modules lowered by
`lowerWithTailCalls`, every condition holds automatically. -/
structure PrepareSafe (m : Fir.Wasm.Module) : Prop where
  externalSafe : ∀ imp ∈ m.imports, ∀ n, imp.declaration? = some n →
    isEscapedBinaryName n = false
  closureDispatchSafe : ∀ n ∈ m.closureDispatch,
    n ∈ m.functions.map (·.name) ∨ isEscapedBinaryName n = false
  runtimeOpSafe : ∀ op ∈ m.runtimeOperations, ∀ n, runtimeOpRefName? op = some n →
    n ∈ m.functions.map (·.name) ∨ isEscapedBinaryName n = false
  memoryExportSafe : ∀ mem, m.memory = some mem → ∀ expName, mem.exportName = some expName →
    ∀ e ∈ m.exports, (BinaryNames.reference m e).toString ≠ expName

private theorem residentFamilies_none_escaped :
    (ResidentLinker.residentFamilies.all fun (names, _) =>
      names.toList.all fun n => !isEscapedBinaryName n) = true := by
  decide

/-- Every resident-linker-implemented external declaration name is guaranteed
not to use the `#fir$.` binary-escape prefix. -/
theorem residentImplements_not_escaped {n : Name} {sig : Signature}
    (hImpl : ResidentLinker.implements n sig = true) :
    isEscapedBinaryName n = false := by
  have hMem : ∃ family ∈ ResidentLinker.residentFamilies, n ∈ family.1.toList := by
    unfold ResidentLinker.implements at hImpl
    cases hRS : ResidentLinker.residentSignature? n with
    | none => rw [hRS] at hImpl; cases hImpl
    | some s =>
        unfold ResidentLinker.residentSignature? at hRS
        cases hMath : ExternalRuntime.mathDeclarations.contains n with
        | true => rw [hMath] at hRS; cases hRS
        | false =>
            rw [hMath] at hRS
            simp only [Bool.false_eq_true, ↓reduceIte] at hRS
            have hFind : ∃ x ∈ ResidentLinker.residentFamilies,
                (if x.1.contains n then x.2 n else none) = some s := by
              have go : ∀ (xs : List (Array Name × (Name → Option Signature))),
                  (xs.findSome? fun (names, signature?) =>
                    if names.contains n then signature? n else none) = some s →
                  ∃ x ∈ xs, (if x.1.contains n then x.2 n else none) = some s := by
                intro xs
                induction xs with
                | nil => intro h; cases h
                | cons x rest ih =>
                    intro h
                    simp only [List.findSome?_cons] at h
                    cases hx : (if x.1.contains n then x.2 n else none) with
                    | some s' =>
                        rw [hx] at h; cases h
                        exact ⟨x, List.mem_cons_self, hx⟩
                    | none =>
                        rw [hx] at h
                        obtain ⟨y, hy, hys⟩ := ih h
                        exact ⟨y, List.mem_cons_of_mem _ hy, hys⟩
              exact go ResidentLinker.residentFamilies hRS
            obtain ⟨fam, hFamMem, hFamSig⟩ := hFind
            cases hc : fam.1.contains n with
            | false => rw [hc] at hFamSig; cases hFamSig
            | true => exact ⟨fam, hFamMem, Array.mem_toList_iff.mpr (Array.mem_of_contains_eq_true hc)⟩
  obtain ⟨⟨names, _⟩, hFamMem, hNMem⟩ := hMem
  have hAllFam := List.all_eq_true.mp residentFamilies_none_escaped _ hFamMem
  have hNotEsc := List.all_eq_true.mp hAllFam n hNMem
  cases hE : isEscapedBinaryName n with
  | false => rfl
  | true => simp [hE] at hNotEsc

private theorem prepare_eq_self_or_rewrite (m : Fir.Wasm.Module) :
    BinaryNames.prepare m = m ∨
    BinaryNames.prepare m = bnRewrite m (BinaryNames.reference m) := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact Or.inl rfl
  · right
    have hFun : (fun n => ((bnTable m)[n]?).getD n) = BinaryNames.reference m :=
      funext (bnTableReference m)
    rw [hFun]

private def SafeRefName (m : Fir.Wasm.Module) (n : Name) : Prop :=
  n ∈ m.functions.map (·.name) ∨ isEscapedBinaryName n = false

private theorem reference_inj_on_safe {m : Fir.Wasm.Module} {a b : Name}
    (ha : SafeRefName m a) (hb : SafeRefName m b)
    (hEq : BinaryNames.reference m a = BinaryNames.reference m b) : a = b := by
  unfold BinaryNames.reference at hEq
  by_cases hA : a ∈ m.functions.toList.map Function.name
  · by_cases hB : b ∈ m.functions.toList.map Function.name
    · simp only [hA, hB, ↓reduceIte] at hEq
      exact binaryName_inj (congrArg Name.toString hEq)
    · simp only [hA, hB, ↓reduceIte] at hEq
      have hbNotDef : b ∉ m.functions.map (·.name) := fun h =>
        hB (by simpa [Array.toList_map] using Array.mem_toList_iff.mpr h)
      have hbNotEsc : isEscapedBinaryName b = false := by
        rcases hb with hbDef | hbEsc
        · exact False.elim (hbNotDef hbDef)
        · exact hbEsc
      cases hPlain : binaryPlain a with
      | true =>
          rw [binaryName_eq_self_of_plain hPlain] at hEq
          subst hEq
          exact False.elim (hB hA)
      | false =>
          have hEsc := isEscapedBinaryName_of_non_plain hPlain
          rw [hEq, hbNotEsc] at hEsc
          cases hEsc
  · by_cases hB : b ∈ m.functions.toList.map Function.name
    · simp only [hA, hB, ↓reduceIte] at hEq
      have haNotDef : a ∉ m.functions.map (·.name) := fun h =>
        hA (by simpa [Array.toList_map] using Array.mem_toList_iff.mpr h)
      have haNotEsc : isEscapedBinaryName a = false := by
        rcases ha with haDef | haEsc
        · exact False.elim (haNotDef haDef)
        · exact haEsc
      cases hPlain : binaryPlain b with
      | true =>
          rw [binaryName_eq_self_of_plain hPlain] at hEq
          subst hEq
          exact False.elim (hA hB)
      | false =>
          have hEsc := isEscapedBinaryName_of_non_plain hPlain
          rw [← hEq, haNotEsc] at hEsc
          cases hEsc
    · simp only [hA, hB, ↓reduceIte] at hEq
      exact hEq

private theorem bnOperation_inj_on_safe {m : Fir.Wasm.Module} {op1 op2 : RuntimeOp}
    (h1 : ∀ n, runtimeOpRefName? op1 = some n → SafeRefName m n)
    (h2 : ∀ n, runtimeOpRefName? op2 = some n → SafeRefName m n)
    (hEq : bnOperation (BinaryNames.reference m) op1 =
           bnOperation (BinaryNames.reference m) op2) :
    op1 = op2 := by
  cases op1 <;> cases op2 <;> simp only [bnOperation] at hEq
  all_goals first | (cases hEq; done) | (cases hEq; rfl) | skip
  · injection hEq with hN hV; subst hV
    exact congrArg (fun x => RuntimeOp.cacheSet x _) (reference_inj_on_safe (h1 _ rfl) (h2 _ rfl) hN)
  · injection hEq with hN hA hF hFi hR; subst hA; subst hF; subst hFi; subst hR
    exact congrArg (fun x => RuntimeOp.partialApply x _ _ _ _) (reference_inj_on_safe (h1 _ rfl) (h2 _ rfl) hN)
  · injection hEq with hN hA hF; subst hA; subst hF
    exact congrArg (fun x => RuntimeOp.closureMatches x _ _) (reference_inj_on_safe (h1 _ rfl) (h2 _ rfl) hN)
  · injection hEq with hN hA hF hI hR; subst hA; subst hF; subst hI; subst hR
    exact congrArg (fun x => RuntimeOp.closureProj x _ _ _ _) (reference_inj_on_safe (h1 _ rfl) (h2 _ rfl) hN)

/-! ### 2B. Preservation of `validateModule` and `AllInitializersHaveCacheGuard` under `bnRewrite` -/

private theorem bnOperation_signature (r : Name → Name) (op : RuntimeOp) :
    (bnOperation r op).signature = op.signature := by
  cases op <;> rfl

private theorem bnOperation_stem (r : Name → Name) (op : RuntimeOp) :
    (bnOperation r op).stem = op.stem := by
  cases op <;> rfl

private theorem bnOperation_abiWellFormed (r : Name → Name) (op : RuntimeOp) :
    (bnOperation r op).abiWellFormed = op.abiWellFormed := by
  cases op <;> rfl

private theorem bnOperation_isClosure (r : Name → Name) (op : RuntimeOp) :
    (bnOperation r op).isClosure = op.isClosure := by
  cases op <;> rfl

private theorem bnOperation_closureTarget? (r : Name → Name) (op : RuntimeOp) :
    (bnOperation r op).closureTarget? = op.closureTarget?.map r := by
  cases op <;> rfl

private theorem bnOperation_closureDescriptor? (r : Name → Name) (op : RuntimeOp) :
    (bnOperation r op).closureDescriptor? = op.closureDescriptor? := by
  cases op <;> rfl

private theorem runtimeImport_bnOperation (r : Name → Name) (idx : Nat) (op : RuntimeOp) :
    runtimeImport idx (bnOperation r op) =
      { runtimeImport idx op with key := .runtime (bnOperation r op) } := by
  unfold runtimeImport
  simp only [bnOperation_stem, bnOperation_signature]

private theorem list_nodup_map_on {α β : Type} {f : α → β} {xs : List α}
    (hNd : xs.Nodup)
    (hInj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
      rw [List.nodup_cons] at hNd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hNd.2 fun a ha b hb => hInj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
      intro hMem
      obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hMem
      have hxy := hInj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hEq
      subst hxy
      exact hNd.1 hy

private def bnFun (r : Name → Name) (f : Fir.Wasm.Function) : Fir.Wasm.Function :=
  { f with
    name := r f.name
    params := f.params.map fun p => (binaryLocalName p.1, p.2)
    locals := f.locals.map fun l => (binaryLocalName l.1, l.2)
    body := bnInstructions r f.body }

private theorem bnFun_signature (r : Name → Name) (f : Fir.Wasm.Function) :
    (bnFun r f).signature = f.signature := by
  simp [bnFun, Function.signature, Array.map_map, Function.comp_def]

private def bnInstr (r : Name → Name) : Instruction → Instruction
  | .localGet v => .localGet (binaryLocalName v)
  | .localGetObject v => .localGetObject (binaryLocalName v)
  | .localSet v => .localSet (binaryLocalName v)
  | .call (.declaration n) => .call (.declaration (r n))
  | .call (.runtime op) => .call (.runtime (bnOperation r op))
  | .block label body => .block label (bnInstructions r body)
  | .loop label body => .loop label (bnInstructions r body)
  | .ifElse t e => .ifElse (bnInstructions r t) (bnInstructions r e)
  | i => i

private theorem bnInstructions_cons (r : Name → Name) (i : Instruction) (rest : List Instruction) :
    bnInstructions r (i :: rest) = bnInstr r i :: bnInstructions r rest := by
  cases i with
  | localGet _ => rw [bnInstructions]; rfl
  | localGetObject _ => rw [bnInstructions]; rfl
  | localSet _ => rw [bnInstructions]; rfl
  | call target =>
      cases target <;> rw [bnInstructions] <;> rfl
  | block _ _ => rw [bnInstructions]; rfl
  | loop _ _ => rw [bnInstructions]; rfl
  | ifElse _ _ => rw [bnInstructions]; rfl
  | _ =>
      rw [bnInstructions]
      · rfl
      all_goals intros; contradiction

private theorem collectLabels_bnInstructions (r : Name → Name) (body : List Instruction) :
    collectLabels (bnInstructions r body) = collectLabels body := by
  cases body with
  | nil => rw [bnInstructions]
  | cons instr rest =>
      rw [bnInstructions_cons, collectLabels_eq_flatMap, collectLabels_eq_flatMap,
        List.flatMap_cons, List.flatMap_cons,
        ← collectLabels_eq_flatMap, ← collectLabels_eq_flatMap,
        collectLabels_bnInstructions r rest]
      congr 1
      cases instr with
      | localGet _ | localGetObject _ | localSet _ => simp only [bnInstr, collectLabelsInstruction]
      | block lbl inner =>
          simp only [bnInstr, collectLabelsInstruction, collectLabels_bnInstructions r inner]
      | loop lbl inner =>
          simp only [bnInstr, collectLabelsInstruction, collectLabels_bnInstructions r inner]
      | ifElse t e =>
          simp only [bnInstr, collectLabelsInstruction, collectLabels_bnInstructions r t,
            collectLabels_bnInstructions r e]
      | call target => cases target <;> simp only [bnInstr, collectLabelsInstruction]
      | _ => rfl
termination_by sizeOf body
decreasing_by all_goals simp_wf <;> omega

private theorem collectRuntimeOps_bnRewrite (r : Name → Name) (fns : Array Fir.Wasm.Function) :
    ∀ op', op' ∈ collectRuntimeOps (fns.map (bnFun r)) ↔
      ∃ op ∈ collectRuntimeOps fns, op' = bnOperation r op := by
  have hStep : ∀ (instr : Instruction)
      (st st' : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ q, st.2.contains q = true ↔ q ∈ st.1) →
      (∀ q', st'.2.contains q' = true ↔ q' ∈ st'.1) →
      (∀ q', q' ∈ st'.1 ↔ ∃ q ∈ st.1, q' = bnOperation r q) →
      let res := collectRuntimeOpsFrom.collectInstruction st instr
      let res' := collectRuntimeOpsFrom.collectInstruction st' (bnInstr r instr)
      (∀ q, res.2.contains q = true ↔ q ∈ res.1) ∧
      (∀ q', res'.2.contains q' = true ↔ q' ∈ res'.1) ∧
      (∀ q', q' ∈ res'.1 ↔ ∃ q ∈ res.1, q' = bnOperation r q) := by
    intro instr
    have hRec : ∀ (n : Nat) (instr : Instruction), sizeOf instr ≤ n →
        ∀ (st st' : Array RuntimeOp × Std.HashSet RuntimeOp),
          (∀ q, st.2.contains q = true ↔ q ∈ st.1) →
          (∀ q', st'.2.contains q' = true ↔ q' ∈ st'.1) →
          (∀ q', q' ∈ st'.1 ↔ ∃ q ∈ st.1, q' = bnOperation r q) →
          let res := collectRuntimeOpsFrom.collectInstruction st instr
          let res' := collectRuntimeOpsFrom.collectInstruction st' (bnInstr r instr)
          (∀ q, res.2.contains q = true ↔ q ∈ res.1) ∧
          (∀ q', res'.2.contains q' = true ↔ q' ∈ res'.1) ∧
          (∀ q', q' ∈ res'.1 ↔ ∃ q ∈ res.1, q' = bnOperation r q) := by
      intro n
      induction n with
      | zero => intro instr hSz; cases instr <;> simp at hSz
      | succ m ih =>
          have hList : ∀ (xs : List Instruction), sizeOf xs ≤ m →
              ∀ (st st' : Array RuntimeOp × Std.HashSet RuntimeOp),
                (∀ q, st.2.contains q = true ↔ q ∈ st.1) →
                (∀ q', st'.2.contains q' = true ↔ q' ∈ st'.1) →
                (∀ q', q' ∈ st'.1 ↔ ∃ q ∈ st.1, q' = bnOperation r q) →
                let res := xs.foldl collectRuntimeOpsFrom.collectInstruction st
                let res' := (bnInstructions r xs).foldl collectRuntimeOpsFrom.collectInstruction st'
                (∀ q, res.2.contains q = true ↔ q ∈ res.1) ∧
                (∀ q', res'.2.contains q' = true ↔ q' ∈ res'.1) ∧
                (∀ q', q' ∈ res'.1 ↔ ∃ q ∈ res.1, q' = bnOperation r q) := by
            intro xs
            induction xs with
            | nil =>
                intro _ st st' h1 h2 h3
                rw [bnInstructions]
                exact ⟨h1, h2, h3⟩
            | cons x rest ihL =>
                intro hSz st st' h1 h2 h3
                rw [bnInstructions_cons, List.foldl_cons, List.foldl_cons]
                have hSz' : 1 + sizeOf x + sizeOf rest ≤ m := by
                  simpa only [List.cons.sizeOf_spec] using hSz
                have hX := ih x (by omega) st st' h1 h2 h3
                exact ihL (by omega) _ _ hX.1 hX.2.1 hX.2.2
          intro instr hSz st st' h1 h2 h3
          cases instr with
          | call target =>
              cases target with
              | declaration name =>
                  simp only [bnInstr, collectRuntimeOpsFrom.collectInstruction]
                  exact ⟨h1, h2, h3⟩
              | runtime op =>
                  simp only [bnInstr, collectRuntimeOpsFrom.collectInstruction]
                  have hAdd : ∀ (s : Array RuntimeOp × Std.HashSet RuntimeOp) (o : RuntimeOp),
                      (∀ q, s.2.contains q = true ↔ q ∈ s.1) →
                      let s1 := if s.2.contains o then s else (s.1.push o, s.2.insert o)
                      (∀ q, s1.2.contains q = true ↔ q ∈ s1.1) ∧
                      (∀ q, q ∈ s1.1 ↔ q ∈ s.1 ∨ q = o) := by
                    intro s o hs
                    cases hc : s.2.contains o with
                    | true =>
                        simp only [↓reduceIte]
                        have ho : o ∈ s.1 := (hs o).mp hc
                        exact ⟨hs, fun q => ⟨Or.inl, fun h => h.elim id fun hEq => hEq ▸ ho⟩⟩
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_push,
                          Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
                        refine ⟨fun q => ?_, fun _ => trivial⟩
                        rw [hs q]
                        exact ⟨fun h => h.elim (fun e => Or.inr e.symm) Or.inl,
                               fun h => h.elim Or.inr (fun e => Or.inl e.symm)⟩
                  have ⟨hA1, hA2⟩ := hAdd st op h1
                  have ⟨hB1, hB2⟩ := hAdd st' (bnOperation r op) h2
                  refine ⟨hA1, hB1, fun q' => ?_⟩
                  rw [hB2 q']
                  constructor
                  · rintro (hq' | rfl)
                    · obtain ⟨q, hq, rfl⟩ := (h3 q').mp hq'
                      exact ⟨q, (hA2 q).mpr (Or.inl hq), rfl⟩
                    · exact ⟨op, (hA2 op).mpr (Or.inr rfl), rfl⟩
                  · rintro ⟨q, hq, rfl⟩
                    rcases (hA2 q).mp hq with hIn | rfl
                    · exact Or.inl ((h3 _).mpr ⟨q, hIn, rfl⟩)
                    · exact Or.inr rfl
          | block lbl inner =>
              simp only [bnInstr, collectRuntimeOpsFrom.collectInstruction]
              have hSz' : 1 + sizeOf lbl + sizeOf inner ≤ m + 1 := by
                simpa only [Instruction.block.sizeOf_spec] using hSz
              exact hList inner (by omega) st st' h1 h2 h3
          | loop lbl inner =>
              simp only [bnInstr, collectRuntimeOpsFrom.collectInstruction]
              have hSz' : 1 + sizeOf lbl + sizeOf inner ≤ m + 1 := by
                simpa only [Instruction.loop.sizeOf_spec] using hSz
              exact hList inner (by omega) st st' h1 h2 h3
          | ifElse t e =>
              simp only [bnInstr, collectRuntimeOpsFrom.collectInstruction]
              have hSz' : 1 + sizeOf t + sizeOf e ≤ m + 1 := by
                simpa only [Instruction.ifElse.sizeOf_spec] using hSz
              have hT := hList t (by omega) st st' h1 h2 h3
              exact hList e (by omega) _ _ hT.1 hT.2.1 hT.2.2
          | _ =>
              simp only [bnInstr, collectRuntimeOpsFrom.collectInstruction]
              exact ⟨h1, h2, h3⟩
    exact hRec (sizeOf instr) instr (Nat.le_refl _)
  have hBody : ∀ (body : List Instruction) (st st' : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ q, st.2.contains q = true ↔ q ∈ st.1) →
      (∀ q', st'.2.contains q' = true ↔ q' ∈ st'.1) →
      (∀ q', q' ∈ st'.1 ↔ ∃ q ∈ st.1, q' = bnOperation r q) →
      let res := body.foldl collectRuntimeOpsFrom.collectInstruction st
      let res' := (bnInstructions r body).foldl collectRuntimeOpsFrom.collectInstruction st'
      (∀ q, res.2.contains q = true ↔ q ∈ res.1) ∧
      (∀ q', res'.2.contains q' = true ↔ q' ∈ res'.1) ∧
      (∀ q', q' ∈ res'.1 ↔ ∃ q ∈ res.1, q' = bnOperation r q) := by
    intro body
    induction body with
    | nil => intro st st' h1 h2 h3; rw [bnInstructions]; exact ⟨h1, h2, h3⟩
    | cons i rest ih =>
        intro st st' h1 h2 h3
        rw [bnInstructions_cons, List.foldl_cons, List.foldl_cons]
        have hI := hStep i st st' h1 h2 h3
        exact ih _ _ hI.1 hI.2.1 hI.2.2
  have hFns : ∀ (fs : List Fir.Wasm.Function) (st st' : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ q, st.2.contains q = true ↔ q ∈ st.1) →
      (∀ q', st'.2.contains q' = true ↔ q' ∈ st'.1) →
      (∀ q', q' ∈ st'.1 ↔ ∃ q ∈ st.1, q' = bnOperation r q) →
      let res := fs.foldl (fun s f => f.body.foldl collectRuntimeOpsFrom.collectInstruction s) st
      let res' := (fs.map (bnFun r)).foldl
        (fun s f => f.body.foldl collectRuntimeOpsFrom.collectInstruction s) st'
      (∀ q, res.2.contains q = true ↔ q ∈ res.1) ∧
      (∀ q', res'.2.contains q' = true ↔ q' ∈ res'.1) ∧
      (∀ q', q' ∈ res'.1 ↔ ∃ q ∈ res.1, q' = bnOperation r q) := by
    intro fs
    induction fs with
    | nil => intro st st' h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons f rest ih =>
        intro st st' h1 h2 h3
        simp only [List.map_cons, List.foldl_cons, bnFun]
        have hB := hBody f.body st st' h1 h2 h3
        exact ih _ _ hB.1 hB.2.1 hB.2.2
  intro op'
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  simp only [Array.foldl_empty]
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  have hRes := hFns fns.toList
    (#[], Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + fns.size))
    (#[], Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + (fns.map (bnFun r)).size))
    (by intro q; simp) (by intro q'; simp) (by intro q'; simp)
  exact hRes.2.2 op'

private theorem validateOperations_bnOperation (r : Name → Name)
    (ops : List RuntimeOp) (idx : Nat)
    (hOk : validateOperations ops idx = .ok ()) :
    validateOperations (ops.map (bnOperation r)) idx = .ok () := by
  induction ops generalizing idx with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.map_cons]
      unfold validateOperations at hOk ⊢
      simp only [bnOperation_abiWellFormed, bnOperation_isClosure,
        Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk ⊢
      cases hW : op.abiWellFormed with
      | false => simp [hW] at hOk
      | true =>
          simp only [hW, ↓reduceIte] at hOk ⊢
          cases hC : op.isClosure with
          | true => simp [hC] at hOk
          | false =>
              simp only [hC, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
              exact ih (idx + 1) hOk

private theorem import_beq_map (r : Name → Name) {a e : Fir.Wasm.Import}
    (hEq : (a == e) = true) :
    let mapImp : Fir.Wasm.Import → Fir.Wasm.Import := fun i =>
      match i.key with
      | .runtime op => { i with key := .runtime (bnOperation r op) }
      | .external _ => i
    (mapImp a == mapImp e) = true := by
  intro mapImp
  cases a with
  | mk ka ma ia sa ea =>
      cases e with
      | mk ke me ie se ee =>
          simp only [BEq.beq, Fir.Wasm.instBEqImport.beq, Bool.and_eq_true] at hEq
          rcases hEq with ⟨h1, h2, h3, h4, h5⟩
          have hkae : ka = ke := LawfulBEq.eq_of_beq h1
          subst hkae
          cases ka with
          | runtime op =>
              simp only [mapImp, BEq.beq, Fir.Wasm.instBEqImport.beq, Bool.and_eq_true]
              exact ⟨beq_self_eq_true _, h2, h3, h4, h5⟩
          | external n =>
              simp only [mapImp, BEq.beq, Fir.Wasm.instBEqImport.beq, Bool.and_eq_true]
              exact ⟨beq_self_eq_true _, h2, h3, h4, h5⟩

private theorem validateImportPrefix_bnRewrite (r : Name → Name)
    (expected : List Fir.Wasm.Import) (actual : List Fir.Wasm.Import) (idx : Nat)
    (hOk : validateImportPrefix expected actual idx = .ok ()) :
    let mapImp : Fir.Wasm.Import → Fir.Wasm.Import := fun i =>
      match i.key with
      | .runtime op => { i with key := .runtime (bnOperation r op) }
      | .external _ => i
    validateImportPrefix (expected.map mapImp) (actual.map mapImp) idx = .ok () := by
  intro mapImp
  induction expected generalizing actual idx with
  | nil =>
      simp only [List.map_nil]
      have go : ∀ (xs : List Fir.Wasm.Import) (k : Nat),
          validateImportPrefix [] xs k = .ok () →
          validateImportPrefix [] (xs.map mapImp) k = .ok () := by
        intro xs
        induction xs with
        | nil => intro k _; rfl
        | cons imp rest ih =>
            intro k h
            simp only [List.map_cons]
            unfold validateImportPrefix at h ⊢
            rw [validateImportPrefix.go] at h ⊢
            cases hK : imp.key with
            | runtime op =>
                rw [hK] at h
                simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
                cases h
            | external name =>
                have hMap : mapImp imp = imp := by
                  show (match imp.key with
                    | .runtime op => { imp with key := .runtime (bnOperation r op) }
                    | .external _ => imp) = imp
                  rw [hK]
                rw [hMap]
                rw [hK] at h ⊢
                simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h ⊢
                cases hT : imp.externalTypes? with
                | none => simp only [hT] at h; cases h
                | some types =>
                    simp only [hT] at h ⊢
                    cases hSig : types.signature with
                    | error _ => simp only [hSig] at h; cases h
                    | ok sig =>
                        simp only [hSig] at h ⊢
                        cases hEq : (sig == imp.signature) with
                        | false => simp only [hEq] at h; cases h
                        | true =>
                            simp only [hEq, ↓reduceIte] at h ⊢
                            exact ih (k + 1) h
      exact go actual idx hOk
  | cons e eRest ih =>
      cases actual with
      | nil =>
          unfold validateImportPrefix at hOk
          simp [throw, throwThe, MonadExceptOf.throw] at hOk
      | cons a aRest =>
          simp only [List.map_cons]
          unfold validateImportPrefix at hOk ⊢
          simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk ⊢
          cases hEq : (a == e) with
          | false => rw [hEq] at hOk; cases hOk
          | true =>
              rw [hEq] at hOk
              have hEq' : (mapImp a == mapImp e) = true := import_beq_map r hEq
              rw [hEq']
              exact ih aRest (idx + 1) hOk

private theorem bnRewrite_imports_map_runtimeImport (r : Name → Name)
    (ops : Array RuntimeOp) :
    let mapImp : Fir.Wasm.Import → Fir.Wasm.Import := fun i =>
      match i.key with
      | .runtime op => { i with key := .runtime (bnOperation r op) }
      | .external _ => i
    ((ops.map (bnOperation r)).mapIdx runtimeImport).toList =
      (ops.mapIdx runtimeImport).toList.map mapImp := by
  intro mapImp
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [Array.getElem_toList, Array.getElem_mapIdx, Array.getElem_map,
      List.getElem_map, mapImp]
    rw [runtimeImport_bnOperation]
    rfl

private theorem bnRewrite_externalNames {m : Fir.Wasm.Module}
    (hValid : validateModuleShape m = .ok ()) :
    let r := BinaryNames.reference m
    let m' := bnRewrite m r
    m'.imports.filterMap (·.declaration?) = m.imports.filterMap (·.declaration?) ∧
    ∀ n ∈ m.imports.filterMap (·.declaration?), r n = n := by
  intro r m'
  have hExtEq : m'.imports.filterMap (·.declaration?) = m.imports.filterMap (·.declaration?) := by
    apply Array.ext'
    simp only [m', bnRewrite, Array.toList_filterMap, Array.toList_map, List.filterMap_map]
    congr 1
    funext imp
    cases hK : imp.key <;> simp only [Function.comp_def, Import.declaration?, hK]
  refine ⟨hExtEq, ?_⟩
  -- From `validateModuleShape m`, `externalNames ++ functionNames` is Nodup.
  unfold validateModuleShape valModuleShapeWithIndex at hValid
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hValid
  cases h1 : valFirstDup? (m.functions.map (·.name)) with
  | some _ => rw [h1] at hValid; cases hValid
  | none =>
      simp only [h1] at hValid
      cases h2 : valFirstDup? m.closureDispatch with
      | some _ => rw [h2] at hValid; cases hValid
      | none =>
          simp only [h2] at hValid
          cases h3 : valFirstDup? m.closureDescriptors with
          | some _ => rw [h3] at hValid; cases hValid
          | none =>
              simp only [h3] at hValid
              split at hValid; · cases hValid
              cases hCov : runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) with
              | false => rw [hCov] at hValid; cases hValid
              | true =>
                  simp only [hCov, ↓reduceIte] at hValid
                  cases h4 : validateOperations m.runtimeOperations.toList 0 with
                  | error _ => rw [h4] at hValid; cases hValid
                  | ok _ =>
                      simp only [h4] at hValid
                      cases h5 : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 with
                      | error _ => rw [h5] at hValid; cases hValid
                      | ok _ =>
                          simp only [h5] at hValid
                          cases hIK : valFirstDup? (m.imports.map (·.key)) with
                          | some _ => rw [hIK] at hValid; cases hValid
                          | none =>
                              simp only [hIK, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hValid
                              cases h6 : valFirstDup? (m.imports.map fun i => (i.moduleName, i.itemName)) with
                              | some _ => rw [h6] at hValid; cases hValid
                              | none =>
                                  simp only [h6] at hValid
                                  cases hDeclDup : valFirstDup? (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) with
                                  | some _ => rw [hDeclDup] at hValid; cases hValid
                                  | none =>
                                      have hNd := (valFirstDup_none_iff_nodup _).mp hDeclDup
                                      rw [Array.toList_append] at hNd
                                      have hDisj := List.nodup_append.mp hNd |>.2.2
                                      intro n hn
                                      have hNotFn : n ∉ m.functions.toList.map Function.name := by
                                        intro hInFn
                                        have hInArr : n ∈ (m.functions.map (·.name)).toList := by
                                          simpa [Array.toList_map] using hInFn
                                        exact hDisj n (Array.mem_toList_iff.mpr hn) n hInArr rfl
                                      simp [r, BinaryNames.reference, hNotFn]

private theorem bnRewrite_callSignature?_decl {m : Fir.Wasm.Module}
    (hShape : validateModuleShape m = .ok ())
    (hSafe : PrepareSafe m)
    {name : Name} (hNameSafe : SafeRefName m name) :
    (bnRewrite m (BinaryNames.reference m)).callSignature?
        (.declaration (BinaryNames.reference m name)) =
      m.callSignature? (.declaration name) := by
  let r := BinaryNames.reference m
  have ⟨_, hExtFix⟩ := bnRewrite_externalNames hShape
  unfold Module.callSignature?
  -- First compare external import lookup
  have hImpFind :
      ((bnRewrite m r).imports.find? (·.declaration? == some (r name))).map (·.signature) =
      (m.imports.find? (·.declaration? == some name)).map (·.signature) := by
    have go : ∀ (imps : List Fir.Wasm.Import),
        (∀ imp ∈ imps, ∀ n, imp.declaration? = some n → SafeRefName m n ∧ r n = n) →
        ((imps.map fun i => match i.key with
            | .runtime op => { i with key := .runtime (bnOperation r op) }
            | .external _ => i).find? (·.declaration? == some (r name))).map (·.signature) =
        (imps.find? (·.declaration? == some name)).map (·.signature) := by
      intro imps
      induction imps with
      | nil => intro _; rfl
      | cons imp rest ih =>
          intro hAll
          simp only [List.map_cons, List.find?_cons]
          cases hK : imp.key with
          | runtime op =>
              simp only [Import.declaration?, hK]
              exact ih fun i hi => hAll i (List.mem_cons_of_mem _ hi)
          | external extName =>
              have hDecl : imp.declaration? = some extName := by simp [Import.declaration?, hK]
              have ⟨hExtSafe, hExtId⟩ := hAll imp List.mem_cons_self extName hDecl
              simp only [hDecl]
              have hBeq : (some extName == some (r name)) = (some extName == some name) := by
                apply Bool.eq_iff_iff.mpr
                simp only [beq_iff_eq, Option.some.injEq]
                constructor
                · intro hEq
                  have hEq' : r extName = r name := by rw [hExtId]; exact hEq
                  exact reference_inj_on_safe hExtSafe hNameSafe hEq'
                · intro hEq; subst hEq; exact hExtId.symm
              rw [hBeq]
              cases (some extName == some name) with
              | true => rfl
              | false => exact ih fun i hi => hAll i (List.mem_cons_of_mem _ hi)
    simp only [bnRewrite, ← Array.find?_toList, Array.toList_map]
    apply go m.imports.toList
    intro imp hImp n hDecl
    have hArr : imp ∈ m.imports := Array.mem_toList_iff.mp hImp
    refine ⟨Or.inr (hSafe.externalSafe imp hArr n hDecl), ?_⟩
    exact hExtFix n (Array.mem_filterMap.mpr ⟨imp, hArr, hDecl⟩)
  -- Next compare defined function lookup
  have hFnFind :
      ((bnRewrite m r).functions.find? (·.name == r name)).map Function.signature =
      (m.functions.find? (·.name == name)).map Function.signature := by
    have go : ∀ (fns : List Fir.Wasm.Function),
        (∀ f ∈ fns, f.name ∈ m.functions.map (·.name)) →
        ((fns.map (bnFun r)).find? (·.name == r name)).map Function.signature =
        (fns.find? (·.name == name)).map Function.signature := by
      intro fns
      induction fns with
      | nil => intro _; rfl
      | cons fn rest ih =>
          intro hAll
          simp only [List.map_cons, List.find?_cons]
          have hFnSafe : SafeRefName m fn.name := Or.inl (hAll fn List.mem_cons_self)
          have hBeq : ((bnFun r fn).name == r name) = (fn.name == name) := by
            apply Bool.eq_iff_iff.mpr
            simp only [bnFun, beq_iff_eq]
            exact ⟨reference_inj_on_safe hFnSafe hNameSafe, congrArg r⟩
          rw [hBeq]
          cases (fn.name == name) with
          | true => exact congrArg some (bnFun_signature r fn)
          | false => exact ih fun f hf => hAll f (List.mem_cons_of_mem _ hf)
    simp only [bnRewrite, ← Array.find?_toList, Array.toList_map]
    apply go m.functions.toList
    intro f hf
    exact Array.mem_map.mpr ⟨f, Array.mem_toList_iff.mp hf, rfl⟩
  -- Combine both lookups
  dsimp only
  cases hI : m.imports.find? (·.declaration? == some name) with
  | some imp =>
      cases hI' : (bnRewrite m r).imports.find? (·.declaration? == some (r name)) with
      | none => simp [hI, hI'] at hImpFind
      | some imp' =>
          simp only [hI, hI', Option.map_some] at hImpFind
          exact hImpFind
  | none =>
      cases hI' : (bnRewrite m r).imports.find? (·.declaration? == some (r name)) with
      | some imp' => simp [hI, hI'] at hImpFind
      | none => exact hFnFind

private theorem bnRewrite_checkIndex_decl {m : Fir.Wasm.Module}
    (hShape : validateModuleShape m = .ok ())
    (hSafe : PrepareSafe m)
    {name : Name} (hNameSafe : SafeRefName m name) :
    (bnRewrite m (BinaryNames.reference m)).checkIndex.callSignature?
        (.declaration (BinaryNames.reference m name)) =
      m.checkIndex.callSignature? (.declaration name) := by
  let r := BinaryNames.reference m
  have ⟨_, hExtFix⟩ := bnRewrite_externalNames hShape
  -- Show both foldls agree on `get? (r name)` vs `get? name`.
  have hImpAgree : ∀ (imps : List Fir.Wasm.Import)
      (c1 c2 : Std.HashMap Name Signature),
      (∀ imp ∈ imps, ∀ n, imp.declaration? = some n → SafeRefName m n ∧ r n = n) →
      c2.get? (r name) = c1.get? name →
      (∀ n, SafeRefName m n → c2.contains (r n) = c1.contains n) →
      ((imps.map fun i => match i.key with
          | .runtime op => { i with key := .runtime (bnOperation r op) }
          | .external _ => i).foldl (fun calls imp =>
        match imp.declaration? with
        | some n => valInsertDeclCall calls n imp.signature
        | none => calls) c2).get? (r name) =
      (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some n => valInsertDeclCall calls n imp.signature
        | none => calls) c1).get? name := by
    intro imps
    induction imps with
    | nil => intro c1 c2 _ hG _; exact hG
    | cons imp rest ih =>
        intro c1 c2 hAll hG hCont
        simp only [List.map_cons, List.foldl_cons]
        cases hK : imp.key with
        | runtime op =>
            simp only [Import.declaration?, hK]
            exact ih c1 c2 (fun i hi => hAll i (List.mem_cons_of_mem _ hi)) hG hCont
        | external extName =>
            have hDecl : imp.declaration? = some extName := by simp [Import.declaration?, hK]
            have ⟨hExtSafe, hExtId⟩ := hAll imp List.mem_cons_self extName hDecl
            simp only [hDecl]
            apply ih _ _ (fun i hi => hAll i (List.mem_cons_of_mem _ hi))
            · unfold valInsertDeclCall
              have hCEq : c2.contains extName = c1.contains extName := by
                simpa [hExtId] using hCont extName hExtSafe
              rw [hCEq]
              cases hc : c1.contains extName with
              | true => simp only [↓reduceIte]; exact hG
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  change (c2.insert extName imp.signature)[r name]? = (c1.insert extName imp.signature)[name]?
                  rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
                  have hBeq : (extName == r name) = (extName == name) := by
                    apply Bool.eq_iff_iff.mpr
                    simp only [beq_iff_eq]
                    constructor
                    · intro hEq
                      exact reference_inj_on_safe hExtSafe hNameSafe (by change r extName = r name; rw [hExtId]; exact hEq)
                    · intro hEq; subst hEq; exact hExtId.symm
                  rw [hBeq]
                  cases (extName == name) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact hG
            · intro q hq
              unfold valInsertDeclCall
              have hCEq : c2.contains extName = c1.contains extName := by
                simpa [hExtId] using hCont extName hExtSafe
              rw [hCEq]
              cases hc : c1.contains extName with
              | true => simp only [↓reduceIte]; exact hCont q hq
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert]
                  have hBeq : (extName == r q) = (extName == q) := by
                    apply Bool.eq_iff_iff.mpr
                    simp only [beq_iff_eq]
                    constructor
                    · intro hEq
                      exact reference_inj_on_safe hExtSafe hq (by change r extName = r q; rw [hExtId]; exact hEq)
                    · intro hEq; subst hEq; exact hExtId.symm
                  rw [hBeq, hCont q hq]
  have hImpCont : ∀ (imps : List Fir.Wasm.Import)
      (c1 c2 : Std.HashMap Name Signature),
      (∀ imp ∈ imps, ∀ n, imp.declaration? = some n → SafeRefName m n ∧ r n = n) →
      (∀ n, SafeRefName m n → c2.contains (r n) = c1.contains n) →
      ∀ q, SafeRefName m q →
      ((imps.map fun i => match i.key with
          | .runtime op => { i with key := .runtime (bnOperation r op) }
          | .external _ => i).foldl (fun calls imp =>
        match imp.declaration? with
        | some n => valInsertDeclCall calls n imp.signature
        | none => calls) c2).contains (r q) =
      (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some n => valInsertDeclCall calls n imp.signature
        | none => calls) c1).contains q := by
    intro imps
    induction imps with
    | nil => intro c1 c2 _ hCont q hq; exact hCont q hq
    | cons imp rest ih =>
        intro c1 c2 hAll hCont q hq
        simp only [List.map_cons, List.foldl_cons]
        cases hK : imp.key with
        | runtime op =>
            simp only [Import.declaration?, hK]
            exact ih c1 c2 (fun i hi => hAll i (List.mem_cons_of_mem _ hi)) hCont q hq
        | external extName =>
            have hDecl : imp.declaration? = some extName := by simp [Import.declaration?, hK]
            have ⟨hExtSafe, hExtId⟩ := hAll imp List.mem_cons_self extName hDecl
            simp only [hDecl]
            apply ih _ _ (fun i hi => hAll i (List.mem_cons_of_mem _ hi)) _ q hq
            intro z hz
            unfold valInsertDeclCall
            have hCEq : c2.contains extName = c1.contains extName := by
              simpa [hExtId] using hCont extName hExtSafe
            rw [hCEq]
            cases hc : c1.contains extName with
            | true => simp only [↓reduceIte]; exact hCont z hz
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert]
                have hBeq : (extName == r z) = (extName == z) := by
                  apply Bool.eq_iff_iff.mpr
                  simp only [beq_iff_eq]
                  constructor
                  · intro hEq
                    exact reference_inj_on_safe hExtSafe hz (by change r extName = r z; rw [hExtId]; exact hEq)
                  · intro hEq; subst hEq; exact hExtId.symm
                rw [hBeq, hCont z hz]
  have hFnAgree : ∀ (fns : List Fir.Wasm.Function)
      (c1 c2 : Std.HashMap Name Signature),
      (∀ f ∈ fns, f.name ∈ m.functions.map (·.name)) →
      c2.get? (r name) = c1.get? name →
      (∀ n, SafeRefName m n → c2.contains (r n) = c1.contains n) →
      ((fns.map (bnFun r)).foldl
        (fun calls fn => valInsertDeclCall calls fn.name fn.signature) c2).get? (r name) =
      (fns.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) c1).get? name := by
    intro fns
    induction fns with
    | nil => intro c1 c2 _ hG _; exact hG
    | cons fn rest ih =>
        intro c1 c2 hAll hG hCont
        simp only [List.map_cons, List.foldl_cons]
        have hFnSafe : SafeRefName m fn.name := Or.inl (hAll fn List.mem_cons_self)
        have hSigEq : (bnFun r fn).signature = fn.signature := bnFun_signature r fn
        have hNmEq : (bnFun r fn).name = r fn.name := rfl
        rw [hSigEq, hNmEq]
        apply ih _ _ (fun f hf => hAll f (List.mem_cons_of_mem _ hf))
        · unfold valInsertDeclCall
          rw [hCont fn.name hFnSafe]
          cases hc : c1.contains fn.name with
          | true => simp only [↓reduceIte]; exact hG
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              change (c2.insert (r fn.name) fn.signature)[r name]? =
                (c1.insert fn.name fn.signature)[name]?
              rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
              have hBeq : (r fn.name == r name) = (fn.name == name) := by
                apply Bool.eq_iff_iff.mpr
                simp only [beq_iff_eq]
                exact ⟨reference_inj_on_safe hFnSafe hNameSafe, congrArg r⟩
              rw [hBeq]
              cases (fn.name == name) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact hG
        · intro q hq
          unfold valInsertDeclCall
          rw [hCont fn.name hFnSafe]
          cases hc : c1.contains fn.name with
          | true => simp only [↓reduceIte]; exact hCont q hq
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert]
              have hBeq : (r fn.name == r q) = (fn.name == q) := by
                apply Bool.eq_iff_iff.mpr
                simp only [beq_iff_eq]
                exact ⟨reference_inj_on_safe hFnSafe hq, congrArg r⟩
              rw [hBeq, hCont q hq]
  have hImpOk : ∀ imp ∈ m.imports.toList, ∀ n, imp.declaration? = some n → SafeRefName m n ∧ r n = n := by
    intro imp hImp n hDecl
    have hArr := Array.mem_toList_iff.mp hImp
    exact ⟨Or.inr (hSafe.externalSafe imp hArr n hDecl),
      hExtFix n (Array.mem_filterMap.mpr ⟨imp, hArr, hDecl⟩)⟩
  simp only [CheckIndex.callSignature?, Module.checkIndex, bnRewrite,
    ← Array.foldl_toList, Array.toList_map]
  apply hFnAgree m.functions.toList _ _ (fun f hf => Array.mem_map.mpr ⟨f, Array.mem_toList_iff.mp hf, rfl⟩)
  · exact hImpAgree m.imports.toList _ _ hImpOk (by simp) (by intro _ _; simp)
  · exact hImpCont m.imports.toList _ _ hImpOk (by intro _ _; simp)

private theorem bnRewrite_checkIndex_runtime {m : Fir.Wasm.Module}
    {op : RuntimeOp} {sig : Signature}
    (hSig : m.checkIndex.callSignature? (.runtime op) = some sig) :
    (bnRewrite m (BinaryNames.reference m)).checkIndex.callSignature?
        (.runtime (bnOperation (BinaryNames.reference m) op)) = some sig := by
  let r := BinaryNames.reference m
  simp only [CheckIndex.callSignature?] at hSig ⊢
  cases hC : m.checkIndex.runtimeCalls.contains op with
  | false => simp [hC] at hSig
  | true =>
      simp only [hC, ↓reduceIte, Option.some.injEq] at hSig
      subst hSig
      have hRC : (m.imports.toList.foldl (fun calls imp =>
          match imp.operation? with
          | some o => calls.insert o
          | none => calls)
        (Std.HashSet.emptyWithCapacity m.runtimeOperations.size)).contains op = true := by
        rw [Array.foldl_toList]; exact hC
      rw [foldl_runtimeCalls_contains] at hRC
      rcases hRC with hEmp | ⟨imp, hImpMem, hImpOp⟩
      · simp at hEmp
      · have hC' : (bnRewrite m r).checkIndex.runtimeCalls.contains (bnOperation r op) = true := by
          unfold Module.checkIndex bnRewrite
          dsimp only
          rw [← Array.foldl_toList, Array.toList_map]
          apply (foldl_runtimeCalls_contains _ _ _).mpr
          right
          refine ⟨match imp.key with
              | .runtime o => { imp with key := .runtime (bnOperation r o) }
              | .external _ => imp,
            List.mem_map.mpr ⟨imp, hImpMem, rfl⟩, ?_⟩
          unfold Import.operation? at hImpOp ⊢
          cases hK : imp.key with
          | runtime o => rw [hK] at hImpOp; cases hImpOp; rfl
          | external _ => rw [hK] at hImpOp; cases hImpOp
        change (if (bnRewrite m r).checkIndex.runtimeCalls.contains (bnOperation r op) = true
          then some (bnOperation r op).signature else none) = some op.signature
        rw [hC', bnOperation_signature]
        rfl

private theorem bnRewrite_globalKinds_and_lazy {m : Fir.Wasm.Module}
    (hShape : validateModuleShape m = .ok ())
    (hLazy : m.lazyCacheInitializersValid = true)
    (hSafe : PrepareSafe m) :
    let r := BinaryNames.reference m
    (bnRewrite m r).cacheGlobalKinds = m.cacheGlobalKinds ∧
    (bnRewrite m r).globalKinds = m.globalKinds ∧
    (bnRewrite m r).lazyCacheInitializersValid = true := by
  let r := BinaryNames.reference m
  have hInitSafe : ∀ n ∈ m.initializers, SafeRefName m n := by
    intro n hn
    simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true, Array.all_eq_true'] at hLazy
    have hD := hLazy.2 n hn
    unfold Module.callSignature? at hD
    cases hI : m.imports.find? (·.declaration? == some n) with
    | some imp =>
        have hP := (Array.find?_eq_some_iff_getElem.mp hI).1
        exact Or.inr (hSafe.externalSafe imp (Array.mem_of_find?_eq_some hI) n (beq_iff_eq.mp hP))
    | none =>
        cases hF : m.functions.find? (·.name == n) with
        | some fn =>
            have hP := (Array.find?_eq_some_iff_getElem.mp hF).1
            exact Or.inl (Array.mem_map.mpr ⟨fn, Array.mem_of_find?_eq_some hF, beq_iff_eq.mp hP⟩)
        | none => simp [hI, hF] at hD
  have hCache : (bnRewrite m r).cacheGlobalKinds = m.cacheGlobalKinds := by
    have go : ∀ (inits : List Name) (acc : Array AbiKind),
        (∀ n ∈ inits, SafeRefName m n) →
        (inits.map r).foldl (fun kinds name =>
          match (bnRewrite m r).callSignature? (.declaration name) with
          | some sig => match sig.results[0]? with
            | some res => (kinds.push .uint32).push res
            | none => kinds
          | none => kinds) acc =
        inits.foldl (fun kinds name =>
          match m.callSignature? (.declaration name) with
          | some sig => match sig.results[0]? with
            | some res => (kinds.push .uint32).push res
            | none => kinds
          | none => kinds) acc := by
      intro inits
      induction inits with
      | nil => intro acc _; rfl
      | cons n rest ih =>
          intro acc hAll
          simp only [List.map_cons, List.foldl_cons]
          rw [bnRewrite_callSignature?_decl hShape hSafe (hAll n List.mem_cons_self)]
          exact ih _ fun x hx => hAll x (List.mem_cons_of_mem _ hx)
    unfold Module.cacheGlobalKinds
    simp only [bnRewrite, ← Array.foldl_toList, Array.toList_map]
    exact go m.initializers.toList #[] fun n hn => hInitSafe n (Array.mem_toList_iff.mp hn)
  have hGlobals : (bnRewrite m r).globalKinds = m.globalKinds := by
    unfold Module.globalKinds
    rw [hCache]; rfl
  have hLazy' : (bnRewrite m r).lazyCacheInitializersValid = true := by
    simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true, Array.all_eq_true'] at hLazy ⊢
    constructor
    · -- listAllUnique (m.initializers.map r).toList
      have hNd : m.initializers.toList.Nodup := by
        -- From `listAllUnique m.initializers.toList = true`
        have goU : ∀ (xs : List Name), listAllUnique xs = true → xs.Nodup := by
          intro xs
          induction xs with
          | nil => intro _; exact List.nodup_nil
          | cons x rest ih =>
              intro hu
              simp only [listAllUnique, Bool.and_eq_true, Bool.not_eq_true'] at hu
              have hNotMem : x ∉ rest := fun hm => by
                have hc : rest.contains x = true := List.contains_iff_mem.mpr hm
                rw [hc] at hu; cases hu.1
              exact List.nodup_cons.mpr ⟨hNotMem, ih hu.2⟩
        exact goU m.initializers.toList hLazy.1
      have hNd' : (m.initializers.toList.map r).Nodup :=
        list_nodup_map_on hNd fun a ha b hb =>
          reference_inj_on_safe (hInitSafe a (Array.mem_toList_iff.mp ha))
            (hInitSafe b (Array.mem_toList_iff.mp hb))
      have goU' : ∀ (xs : List Name), xs.Nodup → listAllUnique xs = true := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hn
            rw [List.nodup_cons] at hn
            simp only [listAllUnique, Bool.and_eq_true, Bool.not_eq_true']
            have hF : rest.contains x = false := by
              cases hc : rest.contains x with
              | false => rfl
              | true => exact False.elim (hn.1 (List.contains_iff_mem.mp hc))
            exact ⟨hF, ih hn.2⟩
      simpa [bnRewrite, Array.toList_map] using goU' _ hNd'
    · intro decl hDecl
      simp only [bnRewrite, Array.mem_map] at hDecl
      obtain ⟨n, hn, rfl⟩ := hDecl
      rw [bnRewrite_callSignature?_decl hShape hSafe (hInitSafe n hn)]
      exact hLazy.2 n hn
  exact ⟨hCache, hGlobals, hLazy'⟩

private theorem localKind?_bnFun (m m' : Fir.Wasm.Module) (r : Name → Name)
    (fn : Fir.Wasm.Function) (lbls : List LabelTarget) (fv : FVarId) :
    ({ validationContext m'.checkIndex m' (bnFun r fn) with labels := lbls }).localKind?
        (binaryLocalName fv) =
      ({ validationContext m.checkIndex m fn with labels := lbls }).localKind? fv := by
  have hStep : ∀ (xs : List (FVarId × AbiKind))
      (t1 t2 : Std.HashMap Name AbiKind),
      (∀ v : FVarId, t2[(binaryLocalName v).name]? = t1[v.name]?) →
      ((xs.map fun p => (binaryLocalName p.1, p.2)).foldl (fun t p => t.insert p.1.name p.2) t2)[(binaryLocalName fv).name]? =
      (xs.foldl (fun t p => t.insert p.1.name p.2) t1)[fv.name]? := by
    intro xs
    induction xs with
    | nil => intro t1 t2 h; exact h fv
    | cons p rest ih =>
        intro t1 t2 h
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        intro v
        rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
        have hBeq : ((binaryLocalName p.1).name == (binaryLocalName v).name) = (p.1.name == v.name) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]
          constructor
          · intro hEq
            have hF : binaryLocalName p.1 = binaryLocalName v := by
              cases ha : binaryLocalName p.1; cases hb : binaryLocalName v
              rw [ha, hb] at hEq; dsimp only at hEq; rw [hEq]
            exact congrArg FVarId.name (binaryLocalName_inj hF)
          · intro hEq
            have hF : p.1 = v := by
              cases p with | mk p1 _ => cases p1; cases v; dsimp only at hEq; rw [hEq]
            rw [hF]
        rw [hBeq]
        cases (p.1.name == v.name) <;> simp [h v]
  simp only [CheckContext.localKind?, validationContext, bnFun, ← Array.foldl_toList,
    Array.toList_append, Array.toList_map, ← List.map_append]
  exact hStep (fn.params.toList ++ fn.locals.toList) _ _ (fun _ => by simp)

set_option maxHeartbeats 800000 in
mutual

private theorem checkInstruction_bnInstr {m : Fir.Wasm.Module}
    (hShape : validateModuleShape m = .ok ())
    (hLazy : m.lazyCacheInitializersValid = true)
    (hSafe : PrepareSafe m)
    {fn : Fir.Wasm.Function}
    {lbls : List LabelTarget} {stack? : Option OperandStack}
    {instr : Instruction} {flow : Flow}
    (hChk : checkInstruction { validationContext m.checkIndex m fn with labels := lbls }
        stack? instr = .ok flow) :
    let r := BinaryNames.reference m
    let m' := bnRewrite m r
    let fn' := bnFun r fn
    checkInstruction { validationContext m'.checkIndex m' fn' with labels := lbls }
        stack? (bnInstr r instr) = .ok flow := by
  let r := BinaryNames.reference m
  let m' := bnRewrite m r
  let fn' := bnFun r fn
  let ctx := { validationContext m.checkIndex m fn with labels := lbls }
  let ctx' := { validationContext m'.checkIndex m' fn' with labels := lbls }
  have ⟨_, hGlobEq, _⟩ := bnRewrite_globalKinds_and_lazy hShape hLazy hSafe
  have hPop : ∀ (s exp : OperandStack) (out : OperandStack),
      popKinds ctx.function.name s exp = .ok out → popKinds ctx'.function.name s exp = .ok out := by
    intro s exp out h
    unfold popKinds at h ⊢
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h ⊢
    by_cases hLt : s.length < exp.length
    · simp [hLt] at h
    · simp only [hLt, ↓reduceIte] at h ⊢
      by_cases hM : stackMatches (s.drop (s.length - exp.length)) exp = true
      · simp only [hM, ↓reduceIte] at h ⊢; exact h
      · simp [hM] at h
  have hLocal : ∀ fv, ctx'.localKind? (binaryLocalName fv) = ctx.localKind? fv :=
    localKind?_bnFun m m' r fn lbls
  have hGlobal : ctx'.globalKinds = ctx.globalKinds := by
    simp only [ctx', ctx, CheckContext.globalKinds, validationContext, Module.checkIndex]
    exact hGlobEq
  have hMem : ctx'.module.memory = ctx.module.memory := rfl
  have hUnary : ∀ (s? : Option OperandStack) vt k f, valCheckUnaryPhysical ctx s? vt k = .ok f →
      valCheckUnaryPhysical ctx' s? vt k = .ok f := by
    intro s? vt k f hu
    unfold valCheckUnaryPhysical at hu ⊢
    cases s? with
    | none => exact hu
    | some st =>
        simp only [Option.mapM_some, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at hu ⊢
        by_cases hE : st.isEmpty = true
        · simp [hE] at hu
        · simp only [hE] at hu ⊢
          cases hL : st.getLast? with
          | none => simp [hL] at hu
          | some opnd =>
              simp only [hL] at hu ⊢
              by_cases hT : (opnd.valueType == vt) = true
              · simp only [hT, ↓reduceIte] at hu ⊢; exact hu
              · simp [hT] at hu
  have hBinary : ∀ (s? : Option OperandStack) vt k f, valCheckBinaryPhysical ctx s? vt k = .ok f →
      valCheckBinaryPhysical ctx' s? vt k = .ok f := by
    intro s? vt k f hb
    unfold valCheckBinaryPhysical at hb ⊢
    cases s? with
    | none => exact hb
    | some st =>
        simp only [Option.mapM_some, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at hb ⊢
        by_cases hLt : st.length < 2
        · simp [hLt] at hb
        · simp only [hLt, ↓reduceIte] at hb ⊢
          by_cases hA : ((st.drop (st.length - 2)).all (·.valueType == vt)) = true
          · simp only [hA, ↓reduceIte] at hb ⊢; exact hb
          · simp [hA] at hb
  have hLoad : ∀ (s? : Option OperandStack) k f, valCheckLoadPhysical ctx s? k = .ok f →
      valCheckLoadPhysical ctx' s? k = .ok f := by
    intro s? k f hl
    unfold valCheckLoadPhysical at hl ⊢
    simp only [hMem, Bind.bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hl ⊢
    by_cases hM : ctx.module.memory.isSome = true
    · simp only [hM, ↓reduceIte] at hl ⊢
      cases s? with
      | none => exact hl
      | some st =>
          simp only [Option.mapM_some, Functor.map, Except.map] at hl ⊢
          by_cases hE : st.isEmpty = true
          · simp [hE] at hl
          · simp only [hE] at hl ⊢
            cases hL : st.getLast? with
            | none => simp [hL] at hl
            | some addr =>
                simp only [hL] at hl ⊢
                by_cases hT : (addr.valueType == .i32) = true
                · simp only [hT, ↓reduceIte] at hl ⊢; exact hl
                · simp [hT] at hl
    · simp [hM] at hl
  have hStore : ∀ (s? : Option OperandStack) k f, valCheckStorePhysical ctx s? k = .ok f →
      valCheckStorePhysical ctx' s? k = .ok f := by
    intro s? k f hs
    unfold valCheckStorePhysical at hs ⊢
    simp only [hMem, Bind.bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hs ⊢
    by_cases hM : ctx.module.memory.isSome = true
    · simp only [hM, ↓reduceIte] at hs ⊢
      cases s? with
      | none => exact hs
      | some st =>
          simp only [Option.mapM_some, Functor.map, Except.map] at hs ⊢
          cases hP : popKinds ctx.function.name st [.uint32, k] with
          | error err => rw [hP] at hs; cases hs
          | ok rem =>
              rw [hP] at hs
              rw [hPop st [.uint32, k] rem hP]
              exact hs
    · simp [hM] at hs
  have hMerge : ∀ (l r : Option OperandStack) (out : Option OperandStack),
      mergeFallthrough ctx.function.name l r = .ok out → mergeFallthrough ctx'.function.name l r = .ok out := by
    intro l r out hm
    unfold mergeFallthrough at hm ⊢
    cases l with
    | none => cases r <;> exact hm
    | some sl =>
        cases r with
        | none => exact hm
        | some sr =>
            simp only [Bind.bind, Except.bind, pure, Except.pure,
              throw, throwThe, MonadExceptOf.throw] at hm ⊢
            by_cases hE : stackEquivalent sl sr = true
            · simp only [hE, ↓reduceIte] at hm ⊢; exact hm
            · simp [hE] at hm
  change checkInstruction ctx stack? instr = .ok flow at hChk
  change checkInstruction ctx' stack? (bnInstr r instr) = .ok flow
  cases instr with
  | call target =>
      cases target with
      | declaration name =>
          simp only [bnInstr]
          rw [symbolicValidatorCall] at hChk ⊢
          cases hC : ctx.callSignature? (.declaration name) with
          | none => simp [hC] at hChk
          | some sig =>
              have hNameSafe : SafeRefName m name := by
                simp only [ctx, validationContext, CheckContext.callSignature?] at hC
                have hCont : m.checkIndex.declarationCalls.contains name = true := by
                  rw [hashMap_contains_eq_isSome_get?]
                  change (m.checkIndex.callSignature? (.declaration name)).isSome = true
                  rw [hC]; rfl
                have hDC : (m.functions.toList.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature)
                    (m.imports.toList.foldl (fun calls imp =>
                      match imp.declaration? with
                      | some n => valInsertDeclCall calls n imp.signature
                      | none => calls)
                      (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size)))).contains name = true := by
                  rw [Array.foldl_toList, Array.foldl_toList]; exact hCont
                rw [foldl_insertDeclCall_fns_contains, foldl_insertDeclCall_imports_contains] at hDC
                rcases hDC with (hEmp | ⟨imp, hImpMem, hImpDecl⟩) | hFnMem
                · simp at hEmp
                · exact Or.inr (hSafe.externalSafe imp (Array.mem_toList_iff.mp hImpMem) name hImpDecl)
                · exact Or.inl (by simpa [Array.toList_map] using Array.mem_toList_iff.mp hFnMem)
              have hC' : ctx'.callSignature? (.declaration (r name)) = some sig := by
                simpa only [ctx', ctx, validationContext, CheckContext.callSignature?] using
                  (bnRewrite_checkIndex_decl hShape hSafe hNameSafe).trans hC
              simp only [hC, hC'] at hChk ⊢
              cases stack? with
              | none => exact hChk
              | some st =>
                  simp only [Option.mapM_some, Functor.map, Except.map, Bind.bind, Except.bind,
                    pure, Except.pure] at hChk ⊢
                  cases hP : popKinds ctx.function.name st sig.params.toList with
                  | error err => rw [hP] at hChk; cases hChk
                  | ok rem =>
                      rw [hP] at hChk
                      rw [hPop st sig.params.toList rem hP]
                      exact hChk
      | runtime op =>
          simp only [bnInstr]
          rw [symbolicValidatorCall] at hChk ⊢
          cases hC : ctx.callSignature? (.runtime op) with
          | none => simp [hC] at hChk
          | some sig =>
              have hC' : ctx'.callSignature? (.runtime (bnOperation r op)) = some sig := by
                simpa only [ctx', ctx, validationContext, CheckContext.callSignature?] using
                  bnRewrite_checkIndex_runtime hC
              simp only [hC, hC'] at hChk ⊢
              cases stack? with
              | none => exact hChk
              | some st =>
                  simp only [Option.mapM_some, Functor.map, Except.map, Bind.bind, Except.bind,
                    pure, Except.pure] at hChk ⊢
                  cases hP : popKinds ctx.function.name st sig.params.toList with
                  | error err => rw [hP] at hChk; cases hChk
                  | ok rem =>
                      rw [hP] at hChk
                      rw [hPop st sig.params.toList rem hP]
                      exact hChk
  | block lbl body =>
      simp only [bnInstr, checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      cases hB : checkInstructions { ctx with labels := { fvarId := lbl, stack? } :: ctx.labels } stack? body with
      | error err => simp only [hB] at hChk; cases hChk
      | ok bf =>
          have hB' : checkInstructions { ctx' with labels := { fvarId := lbl, stack? } :: ctx'.labels } stack? (bnInstructions r body) = .ok bf :=
            checkInstructions_bnInstructions hShape hLazy hSafe hB
          simp only [hB] at hChk
          simp only [hB']
          cases stack? with
          | none =>
              cases hF : bf.fallthrough with
              | none => simp only [hF] at hChk ⊢; exact hChk
              | some _ => simp only [hF] at hChk; cases hChk
          | some expected =>
              cases hF : bf.fallthrough with
              | none => simp only [hF] at hChk ⊢; exact hChk
              | some actual =>
                  simp only [hF] at hChk ⊢
                  by_cases hE : stackEquivalent actual expected = true
                  · simp only [hE, ↓reduceIte] at hChk ⊢; exact hChk
                  · simp only [hE] at hChk; cases hChk
  | loop lbl body =>
      simp only [bnInstr, checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      cases hB : checkInstructions { ctx with labels := { fvarId := lbl, stack? } :: ctx.labels } stack? body with
      | error err => simp only [hB] at hChk; cases hChk
      | ok bf =>
          have hB' : checkInstructions { ctx' with labels := { fvarId := lbl, stack? } :: ctx'.labels } stack? (bnInstructions r body) = .ok bf :=
            checkInstructions_bnInstructions hShape hLazy hSafe hB
          simp only [hB] at hChk
          simp only [hB']
          cases stack? with
          | none =>
              cases hF : bf.fallthrough with
              | none => simp only [hF] at hChk ⊢; exact hChk
              | some _ => simp only [hF] at hChk; cases hChk
          | some expected =>
              cases hF : bf.fallthrough with
              | none => simp only [hF] at hChk ⊢; exact hChk
              | some actual =>
                  simp only [hF] at hChk ⊢
                  by_cases hE : stackEquivalent actual expected = true
                  · simp only [hE, ↓reduceIte] at hChk ⊢; exact hChk
                  · simp only [hE] at hChk; cases hChk
  | ifElse t e =>
      simp only [bnInstr, checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      have hPopS : ∀ out, stack?.mapM (fun s => popKinds ctx.function.name s [.uint32]) = .ok out →
          stack?.mapM (fun s => popKinds ctx'.function.name s [.uint32]) = .ok out := by
        intro out h
        cases stack? with
        | none => exact h
        | some st =>
            simp only [Option.mapM_some, Functor.map, Except.map] at h ⊢
            cases hP : popKinds ctx.function.name st [.uint32] with
            | error err => simp only [hP] at h; cases h
            | ok rem =>
                have hP' := hPop st [.uint32] rem hP
                simp only [hP] at h
                simp only [hP']
                exact h
      cases hIn : stack?.mapM (fun s => popKinds ctx.function.name s [.uint32]) with
      | error err => simp only [hIn] at hChk; cases hChk
      | ok brIn =>
          have hIn' := hPopS brIn hIn
          simp only [hIn] at hChk
          simp only [hIn']
          cases hT : checkInstructions ctx brIn t with
          | error err => simp only [hT] at hChk; cases hChk
          | ok tf =>
              have hT' : checkInstructions ctx' brIn (bnInstructions r t) = .ok tf :=
                checkInstructions_bnInstructions hShape hLazy hSafe hT
              simp only [hT] at hChk
              simp only [hT']
              cases hE : checkInstructions ctx brIn e with
              | error err => simp only [hE] at hChk; cases hChk
              | ok ef =>
                  have hE' : checkInstructions ctx' brIn (bnInstructions r e) = .ok ef :=
                    checkInstructions_bnInstructions hShape hLazy hSafe hE
                  simp only [hE] at hChk
                  simp only [hE']
                  cases hM : mergeFallthrough ctx.function.name tf.fallthrough ef.fallthrough with
                  | error err => simp only [hM] at hChk; cases hChk
                  | ok mf =>
                      have hM' := hMerge tf.fallthrough ef.fallthrough mf hM
                      simp only [hM] at hChk
                      simp only [hM']
                      cases brIn with
                      | none =>
                          cases mf with
                          | none => exact hChk
                          | some _ => cases hChk
                      | some expected =>
                          cases mf with
                          | none => exact hChk
                          | some actual =>
                              by_cases hEq : stackEquivalent actual expected = true
                              · simp only [hEq, ↓reduceIte] at hChk ⊢; exact hChk
                              · simp only [hEq] at hChk; cases hChk
  | localGet fv =>
      simp only [bnInstr]
      rw [symbolicValidatorLocalGet] at hChk ⊢
      rw [hLocal]
      cases hL : ctx.localKind? fv with
      | none => simp only [hL] at hChk; cases hChk
      | some _ => simp only [hL] at hChk ⊢; exact hChk
  | localGetObject fv =>
      simp only [bnInstr, checkInstruction_unfold, hLocal, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      cases hL : ctx.localKind? fv with
      | none => simp only [hL] at hChk; cases hChk
      | some k =>
          simp only [hL] at hChk ⊢
          by_cases hEq : (k == .tobject) = true
          · simp only [hEq, ↓reduceIte] at hChk ⊢; exact hChk
          · simp only [hEq] at hChk; cases hChk
  | localSet fv =>
      simp only [bnInstr]
      rw [symbolicValidatorLocalSet] at hChk ⊢
      rw [hLocal]
      cases hL : ctx.localKind? fv with
      | none => simp only [hL] at hChk; cases hChk
      | some kind =>
          simp only [hL] at hChk ⊢
          cases stack? with
          | none => exact hChk
          | some st =>
              simp only [Option.mapM_some, Functor.map, Except.map, Bind.bind, Except.bind,
                pure, Except.pure] at hChk ⊢
              cases hP : popKinds ctx.function.name st [kind] with
              | error err => simp only [hP] at hChk; cases hChk
              | ok rem =>
                  have hP' := hPop st [kind] rem hP
                  simp only [hP] at hChk
                  simp only [hP']
                  exact hChk
  | globalGet idx k =>
      simp only [bnInstr, checkInstruction_unfold, hGlobal, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      cases hG : ctx.globalKinds[idx]? with
      | none => simp only [hG] at hChk; cases hChk
      | some exp =>
          simp only [hG] at hChk ⊢
          by_cases hEq : (k == exp) = true
          · simp only [hEq, ↓reduceIte] at hChk ⊢; exact hChk
          · simp only [hEq] at hChk; cases hChk
  | globalSet idx k =>
      simp only [bnInstr, checkInstruction_unfold, hGlobal, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      cases hG : ctx.globalKinds[idx]? with
      | none => simp only [hG] at hChk; cases hChk
      | some exp =>
          simp only [hG] at hChk ⊢
          by_cases hEq : (k == exp) = true
          · simp only [hEq, ↓reduceIte] at hChk ⊢
            cases stack? with
            | none => exact hChk
            | some st =>
                simp only [Option.mapM_some, Functor.map, Except.map] at hChk ⊢
                cases hP : popKinds ctx.function.name st [k] with
                | error err => simp only [hP] at hChk; cases hChk
                | ok rem =>
                    have hP' := hPop st [k] rem hP
                    simp only [hP] at hChk
                    simp only [hP']
                    exact hChk
          · simp only [hEq] at hChk; cases hChk
  | br lbl =>
      simp only [bnInstr, checkInstruction_unfold, CheckContext.findLabel?, Bind.bind, Except.bind,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      have hLblEq : ctx'.labels = ctx.labels := rfl
      rw [hLblEq]
      cases hF : ctx.labels.find? (·.fvarId.name == lbl.name) with
      | none => simp only [hF] at hChk; cases hChk
      | some tgt =>
          simp only [hF] at hChk ⊢
          cases stack? with
          | none => exact hChk
          | some st =>
              cases hTS : tgt.stack? with
              | none => simp only [hTS] at hChk; cases hChk
              | some exp =>
                  simp only [hTS] at hChk ⊢
                  by_cases hEq : stackEquivalent st exp = true
                  · simp only [hEq, ↓reduceIte] at hChk ⊢; exact hChk
                  · simp only [hEq] at hChk; cases hChk
  | i32Eq =>
      simp only [bnInstr, checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      cases stack? with
      | none => exact hChk
      | some st =>
          simp only [Option.mapM_some, Functor.map, Except.map] at hChk ⊢
          by_cases hLt : st.length < 2
          · simp [hLt] at hChk
          · simp only [hLt, ↓reduceIte] at hChk ⊢
            cases h0 : (st.drop (st.length - 2))[0]? with
            | none => simp only [h0] at hChk; cases hChk
            | some left =>
                simp only [h0] at hChk ⊢
                cases h1 : (st.drop (st.length - 2))[1]? with
                | none => simp only [h1] at hChk; cases hChk
                | some right =>
                    simp only [h1] at hChk ⊢
                    by_cases hOk : (left.valueType == .i32 && right.valueType == .i32 &&
                        left.refines right && right.refines left) = true
                    · simp only [hOk, ↓reduceIte] at hChk ⊢; exact hChk
                    · simp only [hOk] at hChk; cases hChk
  | ret =>
      simp only [bnInstr]
      rw [symbolicValidatorReturn] at hChk ⊢
      cases stack? with
      | none => exact hChk
      | some st =>
          have hResEq : ctx'.function.results = ctx.function.results := rfl
          rw [hResEq]
          by_cases hM : stackMatches st ctx.function.results.toList = true
          · simp only [hM, ↓reduceIte] at hChk ⊢; exact hChk
          · simp [hM] at hChk
  | i32Const k _ =>
      simp only [bnInstr, checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      by_cases hV : (k.valueType == .i32) = true
      · simp only [hV, ↓reduceIte] at hChk ⊢; exact hChk
      · simp [hV] at hChk
  | i64Const k _ =>
      simp only [bnInstr, checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      by_cases hV : (k.valueType == .i64) = true
      · simp only [hV, ↓reduceIte] at hChk ⊢; exact hChk
      · simp [hV] at hChk
  | f32Const _ | f64Const _ | unreachable =>
      simpa only [bnInstr, checkInstruction_unfold] using hChk
  | memorySize =>
      simp only [bnInstr, checkInstruction_unfold, hMem, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      by_cases hM : ctx.module.memory.isSome = true
      · simp only [hM, ↓reduceIte] at hChk ⊢; exact hChk
      · simp [hM] at hChk
  | memoryGrow =>
      simp only [bnInstr, checkInstruction_unfold, hMem, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      by_cases hM : ctx.module.memory.isSome = true
      · simp only [hM, ↓reduceIte] at hChk ⊢
        cases stack? with
        | none => exact hChk
        | some st =>
            simp only [Option.mapM_some, Functor.map, Except.map] at hChk ⊢
            cases hP : popKinds ctx.function.name st [.uint32] with
            | error err => rw [hP] at hChk; cases hChk
            | ok rem =>
                rw [hP] at hChk
                rw [hPop st [.uint32] rem hP]
                exact hChk
      · simp [hM] at hChk
  | _ =>
      simp only [bnInstr, checkInstruction_unfold, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hChk ⊢
      first
        | exact hUnary stack? _ _ flow hChk
        | exact hBinary stack? _ _ flow hChk
        | exact hLoad stack? _ flow hChk
        | exact hStore stack? _ flow hChk
        | (split at hChk
           · rename_i hCond
             simp only [hCond, ↓reduceIte]
             first
               | exact hUnary stack? _ _ flow hChk
               | exact hBinary stack? _ _ flow hChk
               | exact hLoad stack? _ flow hChk
               | exact hStore stack? _ flow hChk
           · cases hChk)
termination_by sizeOf instr

private theorem checkInstructions_bnInstructions {m : Fir.Wasm.Module}
    (hShape : validateModuleShape m = .ok ())
    (hLazy : m.lazyCacheInitializersValid = true)
    (hSafe : PrepareSafe m)
    {fn : Fir.Wasm.Function}
    {lbls : List LabelTarget} {stack? : Option OperandStack}
    {instrs : List Instruction} {flow : Flow}
    (hChk : checkInstructions { validationContext m.checkIndex m fn with labels := lbls }
        stack? instrs = .ok flow) :
    let r := BinaryNames.reference m
    let m' := bnRewrite m r
    let fn' := bnFun r fn
    checkInstructions { validationContext m'.checkIndex m' fn' with labels := lbls }
        stack? (bnInstructions r instrs) = .ok flow := by
  let r := BinaryNames.reference m
  let m' := bnRewrite m r
  let fn' := bnFun r fn
  let ctx := { validationContext m.checkIndex m fn with labels := lbls }
  let ctx' := { validationContext m'.checkIndex m' fn' with labels := lbls }
  cases instrs with
  | nil =>
      change checkInstructions ctx' stack? (bnInstructions r []) = .ok flow
      rw [bnInstructions]
      exact hChk
  | cons instr rest =>
      simp only [checkInstructions, Bind.bind, Except.bind] at hChk
      cases h1 : checkInstruction ctx stack? instr with
      | error err => rw [h1] at hChk; cases hChk
      | ok f1 =>
          rw [h1] at hChk; dsimp only at hChk
          cases h2 : checkInstructions ctx f1.fallthrough rest with
          | error err => rw [h2] at hChk; cases hChk
          | ok f2 =>
              rw [h2] at hChk; dsimp only at hChk
              have h1' : checkInstruction ctx' stack? (bnInstr r instr) = .ok f1 :=
                checkInstruction_bnInstr hShape hLazy hSafe h1
              have h2' : checkInstructions ctx' f1.fallthrough (bnInstructions r rest) = .ok f2 :=
                checkInstructions_bnInstructions hShape hLazy hSafe h2
              change checkInstructions ctx' stack? (bnInstructions r (instr :: rest)) = .ok flow
              rw [bnInstructions_cons]
              simp only [checkInstructions, Bind.bind, Except.bind, h1', h2']
              exact hChk
termination_by sizeOf instrs

end

local macro "close_init_glob_bn" hOrig:ident m:ident finishTail:ident goInit:ident : tactic =>
  `(tactic| (
    cases hDupInit : valFirstDup? ($m).initializers with
    | some _ => simp only [hDupInit, Option.isSome_some, ↓reduceIte] at $hOrig:ident; cases $hOrig:ident
    | none =>
        simp only [hDupInit, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at $hOrig:ident
        split at $hOrig:ident
        · cases $hOrig:ident
        · rename_i vI hInitLoop _
          rw [← Array.forIn_toList] at hInitLoop
          have ⟨hDupInit', hOI'⟩ := $finishTail hDupInit
            fun init hi => $goInit ($m).initializers.toList vI hInitLoop init (Array.mem_toList_iff.mpr hi)
          simp only [hDupInit', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i err hErr
            have hContr : Except.error err = Except.ok PUnit.unit := by
              rw [← hErr]
              apply forIn_array_except_mono
              intro init' hInit'
              obtain ⟨sig, hSig', hP, hR⟩ := hOI' init' hInit'
              simp [hSig', hP, hR]
            cases hContr
          · exact $hOrig:ident))

private theorem validateModuleShape_bnRewrite {m : Fir.Wasm.Module}
    (hShape : validateModuleShape m = .ok ())
    (hLazy : m.lazyCacheInitializersValid = true)
    (hSafe : PrepareSafe m) :
    validateModuleShape (bnRewrite m (BinaryNames.reference m)) = .ok () := by
  let r := BinaryNames.reference m
  let m' := bnRewrite m r
  have ⟨hExtEq, hExtFix⟩ := bnRewrite_externalNames hShape
  have hOrig := hShape
  unfold validateModuleShape valModuleShapeWithIndex at hOrig
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hOrig
  cases hDupFn : valFirstDup? (m.functions.map (·.name)) with
  | some _ => simp [hDupFn] at hOrig
  | none =>
      simp only [hDupFn] at hOrig
      cases hDupCD : valFirstDup? m.closureDispatch with
      | some _ => simp [hDupCD] at hOrig
      | none =>
          simp only [hDupCD] at hOrig
          cases hDupDesc : valFirstDup? m.closureDescriptors with
          | some _ => simp [hDupDesc] at hOrig
          | none =>
              simp only [hDupDesc] at hOrig
              split at hOrig
              · cases hOrig
              · rename_i vOps hOpsLoop
                cases vOps
                cases hCover : runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) with
                  | false => simp [hCover] at hOrig
                  | true =>
                      simp only [hCover, ↓reduceIte] at hOrig
                      cases hValOps : validateOperations m.runtimeOperations.toList 0 with
                      | error _ => simp [hValOps] at hOrig
                      | ok _ =>
                          simp only [hValOps] at hOrig
                          cases hValImp : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 with
                          | error _ => rw [hValImp] at hOrig; cases hOrig
                          | ok _ =>
                              simp only [hValImp] at hOrig
                              cases hDupImpK : valFirstDup? (m.imports.map (·.key)) with
                              | some _ => simp [hDupImpK] at hOrig
                              | none =>
                                  simp only [hDupImpK, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hOrig
                                  cases hDupImpN : valFirstDup? (m.imports.map fun i => (i.moduleName, i.itemName)) with
                                  | some _ => simp [hDupImpN] at hOrig
                                  | none =>
                                      simp only [hDupImpN] at hOrig
                                      cases hDupDecl : valFirstDup? (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) with
                                      | some _ => simp [hDupDecl] at hOrig
                                      | none =>
                                          simp only [hDupDecl] at hOrig
                                          cases hDupExp : valFirstDup? m.exports with
                                          | some _ => simp [hDupExp] at hOrig
                                          | none =>
                                              simp only [hDupExp] at hOrig
                                              split at hOrig
                                              · cases hOrig
                                              ·   rename_i vExp hExpLoop
                                                  cases vExp
                                                  have hDupFn' : valFirstDup? (m'.functions.map (·.name)) = none := by
                                                    rw [valFirstDup_none_iff_nodup]
                                                    have hNd := (valFirstDup_none_iff_nodup _).mp hDupFn
                                                    have hEq : (m'.functions.map (·.name)).toList =
                                                        (m.functions.map (·.name)).toList.map r := by
                                                      simp [m', bnRewrite, Array.toList_map, List.map_map, Function.comp_def]
                                                    rw [hEq]
                                                    exact list_nodup_map_on hNd fun a ha b hb =>
                                                      reference_inj_on_safe (Or.inl (Array.mem_toList_iff.mp ha))
                                                        (Or.inl (Array.mem_toList_iff.mp hb))
                                                  have hDupCD' : valFirstDup? m'.closureDispatch = none := by
                                                    rw [valFirstDup_none_iff_nodup]
                                                    have hNd := (valFirstDup_none_iff_nodup _).mp hDupCD
                                                    simpa [m', bnRewrite, Array.toList_map] using
                                                      list_nodup_map_on hNd fun a ha b hb =>
                                                        reference_inj_on_safe
                                                          (hSafe.closureDispatchSafe a (Array.mem_toList_iff.mp ha))
                                                          (hSafe.closureDispatchSafe b (Array.mem_toList_iff.mp hb))
                                                  have hValOps' : validateOperations m'.runtimeOperations.toList 0 = .ok () := by
                                                    simpa [m', bnRewrite, Array.toList_map] using
                                                      validateOperations_bnOperation r m.runtimeOperations.toList 0 hValOps
                                                  have hValImp' : validateImportPrefix (m'.runtimeOperations.mapIdx runtimeImport).toList m'.imports.toList 0 = .ok () := by
                                                    have h := validateImportPrefix_bnRewrite r
                                                      (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 hValImp
                                                    have hExpEq := bnRewrite_imports_map_runtimeImport r m.runtimeOperations
                                                    dsimp only [m', bnRewrite]
                                                    rw [Array.toList_map, hExpEq]
                                                    exact h
                                                  have hDupImpK' : valFirstDup? (m'.imports.map (·.key)) = none := by
                                                    rw [valFirstDup_none_iff_nodup]
                                                    have hNd := (valFirstDup_none_iff_nodup _).mp hDupImpK
                                                    have hRunInOps : ∀ imp ∈ m.imports, ∀ op, imp.key = .runtime op → op ∈ m.runtimeOperations := by
                                                      have goP : ∀ (e a : List Fir.Wasm.Import) (k : Nat),
                                                          validateImportPrefix e a k = .ok () →
                                                          ∀ imp ∈ a, ∀ op, imp.key = .runtime op → ∃ e0 ∈ e, e0.key = .runtime op := by
                                                        intro e
                                                        induction e with
                                                        | nil =>
                                                            intro a k h imp hImp op hKey
                                                            have goN : ∀ (xs : List Fir.Wasm.Import) (j : Nat),
                                                                validateImportPrefix [] xs j = .ok () →
                                                                ∀ x ∈ xs, ∀ o, x.key ≠ .runtime o := by
                                                              intro xs
                                                              induction xs with
                                                              | nil => intro _ _ _ hy; cases hy
                                                              | cons x rest ihx =>
                                                                  intro j hj y hy o hko
                                                                  unfold validateImportPrefix at hj
                                                                  rw [validateImportPrefix.go] at hj
                                                                  cases hxk : x.key with
                                                                  | runtime _ =>
                                                                      rw [hxk] at hj
                                                                      simp only [Bind.bind, Except.bind,
                                                                        throw, throwThe, MonadExceptOf.throw] at hj
                                                                      cases hj
                                                                  | external _ =>
                                                                      rcases List.mem_cons.mp hy with rfl | hy
                                                                      · rw [hxk] at hko; cases hko
                                                                      · rw [hxk] at hj
                                                                        simp only [Bind.bind, Except.bind,
                                                                          throw, throwThe, MonadExceptOf.throw] at hj
                                                                        cases ht : x.externalTypes? with
                                                                        | none => simp only [ht] at hj; cases hj
                                                                        | some ts =>
                                                                            simp only [ht] at hj
                                                                            cases hs : ts.signature with
                                                                            | error _ => simp only [hs] at hj; cases hj
                                                                            | ok sg =>
                                                                                simp only [hs] at hj
                                                                                cases he : (sg == x.signature) with
                                                                                | false => simp only [he] at hj; cases hj
                                                                                | true =>
                                                                                    simp only [he, ↓reduceIte] at hj
                                                                                    exact ihx (j + 1) hj y hy o hko
                                                            exact False.elim (goN a k h imp hImp op hKey)
                                                        | cons x eRest ih =>
                                                            intro a k h imp hImp op hKey
                                                            cases a with
                                                            | nil =>
                                                                unfold validateImportPrefix at h
                                                                simp [throw, throwThe, MonadExceptOf.throw] at h
                                                            | cons y aRest =>
                                                                unfold validateImportPrefix at h
                                                                simp only [Bind.bind, Except.bind,
                                                                  throw, throwThe, MonadExceptOf.throw] at h
                                                                cases heq : (y == x) with
                                                                | false => simp only [heq] at h; cases h
                                                                | true =>
                                                                    simp only [heq, ↓reduceIte] at h
                                                                    have hKeyEq : y.key = x.key := by
                                                                      cases y; cases x
                                                                      simp only [BEq.beq, Fir.Wasm.instBEqImport.beq, Bool.and_eq_true] at heq
                                                                      exact LawfulBEq.eq_of_beq heq.1
                                                                    rcases List.mem_cons.mp hImp with rfl | hImp
                                                                    · exact ⟨x, List.mem_cons_self, hKeyEq.symm.trans hKey⟩
                                                                    · obtain ⟨e0, he0, hK0⟩ := ih aRest (k + 1) h imp hImp op hKey
                                                                      exact ⟨e0, List.mem_cons_of_mem _ he0, hK0⟩
                                                      intro imp hImp op hKey
                                                      obtain ⟨e0, hIn, hK0⟩ := goP _ _ 0 hValImp imp (Array.mem_toList_iff.mpr hImp) op hKey
                                                      have hInArr := Array.mem_toList_iff.mp hIn
                                                      rw [Array.mem_iff_getElem] at hInArr
                                                      obtain ⟨i, hi, hEq⟩ := hInArr
                                                      simp only [Array.size_mapIdx, Array.getElem_mapIdx] at hi hEq
                                                      have hK : (runtimeImport i m.runtimeOperations[i]).key = .runtime op := by
                                                        rw [hEq]; exact hK0
                                                      simp only [runtimeImport, ImportKey.runtime.injEq] at hK
                                                      rw [← hK]
                                                      exact Array.getElem_mem hi
                                                    let mapKey : ImportKey → ImportKey := fun k =>
                                                      match k with
                                                      | .runtime op => .runtime (bnOperation r op)
                                                      | .external n => .external n
                                                    have hEqK : (m'.imports.map (·.key)).toList =
                                                        (m.imports.map (·.key)).toList.map mapKey := by
                                                      simp only [m', bnRewrite, Array.toList_map, List.map_map]
                                                      congr 1; funext i; cases hk : i.key <;> simp only [Function.comp_def, mapKey, hk]
                                                    rw [hEqK]
                                                    apply list_nodup_map_on hNd
                                                    intro k1 hk1 k2 hk2 hEq
                                                    cases k1 with
                                                    | runtime op1 =>
                                                        cases k2 with
                                                        | external _ => simp [mapKey] at hEq
                                                        | runtime op2 =>
                                                            simp only [mapKey, ImportKey.runtime.injEq] at hEq
                                                            have h1In : op1 ∈ m.runtimeOperations := by
                                                              obtain ⟨i1, hi1, hK1⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hk1)
                                                              exact hRunInOps i1 hi1 op1 hK1
                                                            have h2In : op2 ∈ m.runtimeOperations := by
                                                              obtain ⟨i2, hi2, hK2⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hk2)
                                                              exact hRunInOps i2 hi2 op2 hK2
                                                            exact congrArg ImportKey.runtime
                                                              (bnOperation_inj_on_safe (hSafe.runtimeOpSafe op1 h1In)
                                                                (hSafe.runtimeOpSafe op2 h2In) hEq)
                                                    | external n1 =>
                                                        cases k2 with
                                                        | runtime _ => simp [mapKey] at hEq
                                                        | external n2 => exact hEq
                                                  have hDupImpN' : valFirstDup? (m'.imports.map fun i => (i.moduleName, i.itemName)) = none := by
                                                    have hSame : (m'.imports.map fun i => (i.moduleName, i.itemName)) =
                                                        (m.imports.map fun i => (i.moduleName, i.itemName)) := by
                                                      apply Array.ext'
                                                      simp only [m', bnRewrite, Array.toList_map, List.map_map]
                                                      congr 1; funext i; cases hk : i.key <;> simp only [Function.comp_def, hk]
                                                    rw [hSame]; exact hDupImpN
                                                  have hDupDecl' : valFirstDup? (m'.imports.filterMap (·.declaration?) ++ m'.functions.map (·.name)) = none := by
                                                    rw [valFirstDup_none_iff_nodup]
                                                    have hNd := (valFirstDup_none_iff_nodup _).mp hDupDecl
                                                    have hEqD : (m'.imports.filterMap (·.declaration?) ++ m'.functions.map (·.name)).toList =
                                                        (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)).toList.map r := by
                                                      rw [hExtEq, Array.toList_append, Array.toList_append, List.map_append]
                                                      congr 1
                                                      · symm
                                                        refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
                                                        intro n hn; exact hExtFix n (Array.mem_toList_iff.mp hn)
                                                      · simp [m', bnRewrite, Array.toList_map, List.map_map, Function.comp_def]
                                                    rw [hEqD]
                                                    have hAllSafe : ∀ n ∈ (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)).toList,
                                                        SafeRefName m n := by
                                                      intro n hn
                                                      rw [Array.toList_append, List.mem_append] at hn
                                                      rcases hn with hE | hF
                                                      · obtain ⟨imp, hImp, hDecl⟩ := Array.mem_filterMap.mp (Array.mem_toList_iff.mp hE)
                                                        exact Or.inr (hSafe.externalSafe imp hImp n hDecl)
                                                      · exact Or.inl (Array.mem_toList_iff.mp hF)
                                                    exact list_nodup_map_on hNd fun a ha b hb =>
                                                      reference_inj_on_safe (hAllSafe a ha) (hAllSafe b hb)
                                                  have hExpsInFns : ∀ e ∈ m.exports, e ∈ m.functions.map (·.name) :=
                                                    exports_in_functions_of_validateModuleShape hShape
                                                  have hDupExp' : valFirstDup? m'.exports = none := by
                                                    rw [valFirstDup_none_iff_nodup]
                                                    have hNd := (valFirstDup_none_iff_nodup _).mp hDupExp
                                                    simpa [m', bnRewrite, Array.toList_map] using
                                                      list_nodup_map_on hNd fun a ha b hb =>
                                                        reference_inj_on_safe
                                                          (Or.inl (hExpsInFns a (Array.mem_toList_iff.mp ha)))
                                                          (Or.inl (hExpsInFns b (Array.mem_toList_iff.mp hb)))
                                                  -- Now handle memory, data segments, initializers, globals!
                                                  have ⟨_, _, hLazy'⟩ := bnRewrite_globalKinds_and_lazy hShape hLazy hSafe
                                                  have hInitSafe : ∀ n ∈ m.initializers, SafeRefName m n := by
                                                    intro n hn
                                                    simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true,
                                                      Array.all_eq_true'] at hLazy
                                                    have hD := hLazy.2 n hn
                                                    unfold Module.callSignature? at hD
                                                    cases hI : m.imports.find? (·.declaration? == some n) with
                                                    | some imp =>
                                                        have hP := (Array.find?_eq_some_iff_getElem.mp hI).1
                                                        exact Or.inr (hSafe.externalSafe imp (Array.mem_of_find?_eq_some hI) n (beq_iff_eq.mp hP))
                                                    | none =>
                                                        cases hF : m.functions.find? (·.name == n) with
                                                        | some fn =>
                                                            have hP := (Array.find?_eq_some_iff_getElem.mp hF).1
                                                            exact Or.inl (Array.mem_map.mpr ⟨fn, Array.mem_of_find?_eq_some hF, beq_iff_eq.mp hP⟩)
                                                        | none => simp [hI, hF] at hD
                                                  -- Assemble `validateModuleShape m'` and peel the remaining tail of `hOrig` in lockstep!
                                                  have hCover' : runtimeOperationsValid m' m'.checkIndex.callSignature?
                                                      m'.runtimeOperations (collectRuntimeOps m'.functions) = true := by
                                                    rw [runtimeOperationsValid_iff]
                                                    have hCov := (runtimeOperationsValid_iff _ _ _ _).mp hCover
                                                    constructor
                                                    · intro op' hOp'
                                                      change op' ∈ collectRuntimeOps (m.functions.map (bnFun r)) at hOp'
                                                      rw [collectRuntimeOps_bnRewrite] at hOp'
                                                      obtain ⟨op, hOp, rfl⟩ := hOp'
                                                      exact Array.mem_map.mpr ⟨op, hCov.1 op hOp, rfl⟩
                                                    · intro op' hOp'
                                                      obtain ⟨op, hOp, rfl⟩ := Array.mem_map.mp hOp'
                                                      rcases hCov.2 op hOp with hCol | hDeclCache
                                                      · left
                                                        change bnOperation r op ∈ collectRuntimeOps (m.functions.map (bnFun r))
                                                        rw [collectRuntimeOps_bnRewrite]
                                                        exact ⟨op, hCol, rfl⟩
                                                      · right
                                                        cases op with
                                                        | cacheSet name kind =>
                                                            simp only [isDeclaredInitializerCacheSet, Bool.and_eq_true,
                                                              bnOperation] at hDeclCache ⊢
                                                            have hInitMem : name ∈ m.initializers :=
                                                              Array.contains_iff_mem.mp hDeclCache.1
                                                            refine ⟨Array.contains_iff_mem.mpr
                                                              (Array.mem_map.mpr ⟨name, hInitMem, rfl⟩), ?_⟩
                                                            cases hSig : m.checkIndex.callSignature? (.declaration name) with
                                                            | none => simp [hSig] at hDeclCache
                                                            | some sig =>
                                                                rw [hSig] at hDeclCache
                                                                have hSig' : m'.checkIndex.callSignature? (.declaration (r name)) = some sig :=
                                                                  (bnRewrite_checkIndex_decl hShape hSafe (hInitSafe name hInitMem)).trans hSig
                                                                rw [hSig']
                                                                exact hDeclCache.2
                                                        | _ => simp [isDeclaredInitializerCacheSet] at hDeclCache
                                                  have hDupDesc' : valFirstDup? m'.closureDescriptors = none := hDupDesc
                                                  have hMemEq : m'.memory = m.memory := rfl
                                                  have hDataEq : m'.dataSegments = m.dataSegments := rfl
                                                  have hGlobEq : m'.globals = m.globals := rfl
                                                  have hOrigOps : ∀ op ∈ m.runtimeOperations,
                                                      (∀ name, op.closureTarget? = some name → name ∈ m.closureDispatch) ∧
                                                      (∀ desc, op.closureDescriptor? = some desc → desc ∈ m.closureDescriptors) := by
                                                    have go : ∀ (ops : List RuntimeOp),
                                                        forIn (m := Except SymbolicError) ops PUnit.unit (fun (operation : RuntimeOp) _ =>
                                                          match operation.closureTarget? with
                                                          | some name =>
                                                              if (valHashSetOfArray m.closureDispatch).contains name = true then
                                                                match operation.closureDescriptor? with
                                                                | some descriptor =>
                                                                    if (valHashSetOfArray m.closureDescriptors).contains descriptor = true then
                                                                      Except.ok (ForInStep.yield PUnit.unit)
                                                                    else Except.error (SymbolicError.missingClosureDescriptor descriptor)
                                                                | _ => Except.ok (ForInStep.yield PUnit.unit)
                                                              else Except.error (SymbolicError.missingClosureTarget name)
                                                          | _ =>
                                                              match operation.closureDescriptor? with
                                                              | some descriptor =>
                                                                  if (valHashSetOfArray m.closureDescriptors).contains descriptor = true then
                                                                    Except.ok (ForInStep.yield PUnit.unit)
                                                                  else Except.error (SymbolicError.missingClosureDescriptor descriptor)
                                                              | _ => Except.ok (ForInStep.yield PUnit.unit)) = Except.ok PUnit.unit →
                                                        ∀ op ∈ ops,
                                                          (∀ name, op.closureTarget? = some name → name ∈ m.closureDispatch) ∧
                                                          (∀ desc, op.closureDescriptor? = some desc → desc ∈ m.closureDescriptors) := by
                                                      intro ops h
                                                      induction ops with
                                                      | nil => intro op hMem; cases hMem
                                                      | cons op rest ih =>
                                                          intro q hq
                                                          simp only [List.forIn_cons, Bind.bind, Except.bind] at h
                                                          cases hCT : op.closureTarget? with
                                                          | none =>
                                                              simp only [hCT] at h
                                                              cases hCD : op.closureDescriptor? with
                                                              | none =>
                                                                  simp only [hCD] at h
                                                                  rcases List.mem_cons.mp hq with rfl | hq
                                                                  · exact ⟨fun _ hc => (by rw [hCT] at hc; cases hc),
                                                                           fun _ hd => (by rw [hCD] at hd; cases hd)⟩
                                                                  · exact ih h q hq
                                                              | some desc =>
                                                                  simp only [hCD] at h
                                                                  cases hcd : (valHashSetOfArray m.closureDescriptors).contains desc with
                                                                  | false => simp only [hcd, Bool.false_eq_true, ↓reduceIte] at h; cases h
                                                                  | true =>
                                                                      simp only [hcd, ↓reduceIte] at h
                                                                      rcases List.mem_cons.mp hq with rfl | hq
                                                                      · exact ⟨fun _ hc => (by rw [hCT] at hc; cases hc),
                                                                               fun d hd => (by rw [hCD] at hd; cases hd; exact (valHashSetOfArray_contains_iff _ _).mp hcd)⟩
                                                                      · exact ih h q hq
                                                          | some name =>
                                                              simp only [hCT] at h
                                                              cases hct : (valHashSetOfArray m.closureDispatch).contains name with
                                                              | false => simp only [hct, Bool.false_eq_true, ↓reduceIte] at h; cases h
                                                              | true =>
                                                                  simp only [hct, ↓reduceIte] at h
                                                                  cases hCD : op.closureDescriptor? with
                                                                  | none =>
                                                                      simp only [hCD] at h
                                                                      rcases List.mem_cons.mp hq with rfl | hq
                                                                      · exact ⟨fun n hn => (by rw [hCT] at hn; cases hn; exact (valHashSetOfArray_contains_iff _ _).mp hct),
                                                                               fun _ hd => (by rw [hCD] at hd; cases hd)⟩
                                                                      · exact ih h q hq
                                                                  | some desc =>
                                                                      simp only [hCD] at h
                                                                      cases hcd : (valHashSetOfArray m.closureDescriptors).contains desc with
                                                                      | false => simp only [hcd, Bool.false_eq_true, ↓reduceIte] at h; cases h
                                                                      | true =>
                                                                          simp only [hcd, ↓reduceIte] at h
                                                                          rcases List.mem_cons.mp hq with rfl | hq
                                                                          · exact ⟨fun n hn => (by rw [hCT] at hn; cases hn; exact (valHashSetOfArray_contains_iff _ _).mp hct),
                                                                                   fun d hd => (by rw [hCD] at hd; cases hd; exact (valHashSetOfArray_contains_iff _ _).mp hcd)⟩
                                                                          · exact ih h q hq
                                                    rw [← Array.forIn_toList] at hOpsLoop
                                                    intro op hOp
                                                    exact go m.runtimeOperations.toList hOpsLoop op (Array.mem_toList_iff.mpr hOp)
                                                  -- Unfold the goal `validateModuleShape m'` and discharge each prefix step
                                                  change validateModuleShape m' = .ok ()
                                                  unfold validateModuleShape valModuleShapeWithIndex
                                                  simp only [Bind.bind, Except.bind, pure, Except.pure,
                                                    throw, throwThe, MonadExceptOf.throw]
                                                  simp only [hDupFn', hDupCD', hDupDesc']
                                                  split
                                                  · rename_i err hErr
                                                    have hContr : Except.error err = Except.ok PUnit.unit := by
                                                      rw [← hErr]
                                                      apply forIn_array_except_mono
                                                      intro op' hOp'
                                                      simp only [m', bnRewrite, Array.mem_map] at hOp'
                                                      obtain ⟨op, hOp, rfl⟩ := hOp'
                                                      have ⟨hT, hD⟩ := hOrigOps op hOp
                                                      simp only [bnOperation_closureTarget?, bnOperation_closureDescriptor?]
                                                      cases hCT : op.closureTarget? with
                                                      | none =>
                                                          simp only [Option.map_none]
                                                          cases hCD : op.closureDescriptor? with
                                                          | none => rfl
                                                          | some desc =>
                                                              have hc := (valHashSetOfArray_contains_iff m.closureDescriptors desc).mpr (hD desc hCD)
                                                              simp [m', bnRewrite, hc]
                                                      | some name =>
                                                          simp only [Option.map_some]
                                                          have hMem' : r name ∈ m'.closureDispatch :=
                                                            Array.mem_map.mpr ⟨name, hT name hCT, rfl⟩
                                                          have hct := (valHashSetOfArray_contains_iff _ _).mpr hMem'
                                                          simp only [hct, ↓reduceIte]
                                                          cases hCD : op.closureDescriptor? with
                                                          | none => rfl
                                                          | some desc =>
                                                              have hc := (valHashSetOfArray_contains_iff m.closureDescriptors desc).mpr (hD desc hCD)
                                                              simp [m', bnRewrite, hc]
                                                    cases hContr
                                                  simp only [hCover', hValOps', hValImp', hDupImpK', hDupImpN',
                                                    hDupDecl', hDupExp', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                                                  split
                                                  · rename_i err hErr
                                                    have hContr : Except.error err = Except.ok PUnit.unit := by
                                                      rw [← hErr]
                                                      apply forIn_array_except_mono
                                                      intro name hName
                                                      simp only [m', bnRewrite, Array.mem_map] at hName
                                                      obtain ⟨e, he, rfl⟩ := hName
                                                      have hIn := hExpsInFns e he
                                                      obtain ⟨fn, hFn, hEq⟩ := Array.mem_map.mp hIn
                                                      have hIn' : r e ∈ m'.functions.map (·.name) :=
                                                        Array.mem_map.mpr ⟨bnFun r fn,
                                                          Array.mem_map.mpr ⟨fn, hFn, rfl⟩, congrArg r hEq⟩
                                                      have hc := (valHashSetOfArray_contains_iff _ _).mpr hIn'
                                                      simp [hc]
                                                    cases hContr
                                                  -- Now peel memory + dataSegments in lockstep between `hOrig` and the goal!
                                                  rw [hMemEq, hDataEq, hGlobEq]
                                                  have finishTail :
                                                      valFirstDup? m.initializers = none →
                                                      (∀ init ∈ m.initializers, ∃ sig,
                                                        m.checkIndex.callSignature? (.declaration init) = some sig ∧
                                                        sig.params.isEmpty = true ∧ sig.results.size == 1) →
                                                      valFirstDup? m'.initializers = none ∧
                                                      ∀ init' ∈ m'.initializers, ∃ sig,
                                                        m'.checkIndex.callSignature? (.declaration init') = some sig ∧
                                                        sig.params.isEmpty = true ∧ sig.results.size == 1 := by
                                                    intro hDupI hOI
                                                    refine ⟨?_, ?_⟩
                                                    · rw [valFirstDup_none_iff_nodup]
                                                      have hNd := (valFirstDup_none_iff_nodup _).mp hDupI
                                                      simpa [m', bnRewrite, Array.toList_map] using
                                                        list_nodup_map_on hNd fun a ha b hb =>
                                                          reference_inj_on_safe
                                                            (hInitSafe a (Array.mem_toList_iff.mp ha))
                                                            (hInitSafe b (Array.mem_toList_iff.mp hb))
                                                    · intro init' hInit'
                                                      simp only [m', bnRewrite, Array.mem_map] at hInit'
                                                      obtain ⟨init, hInit, rfl⟩ := hInit'
                                                      obtain ⟨sig, hSig, hP, hR⟩ := hOI init hInit
                                                      exact ⟨sig, (bnRewrite_checkIndex_decl hShape hSafe (hInitSafe init hInit)).trans hSig, hP, hR⟩
                                                  have goInit : ∀ (xs : List Name) (v : PUnit),
                                                      forIn (m := Except SymbolicError) xs PUnit.unit (fun initializer _ =>
                                                        match m.checkIndex.callSignature? (.declaration initializer) with
                                                        | some signature =>
                                                            if (signature.params.isEmpty && signature.results.size == 1) = true then
                                                              Except.ok (ForInStep.yield PUnit.unit)
                                                            else Except.error (SymbolicError.invalidInitializer initializer)
                                                        | _ => Except.error (SymbolicError.invalidInitializer initializer)) = Except.ok v →
                                                      ∀ init ∈ xs, ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
                                                        sig.params.isEmpty = true ∧ sig.results.size == 1 := by
                                                    intro xs v h
                                                    induction xs with
                                                    | nil => intro _ hx; cases hx
                                                    | cons x rest ih =>
                                                        intro q hq
                                                        simp only [List.forIn_cons, Bind.bind, Except.bind] at h
                                                        cases hS : m.checkIndex.callSignature? (.declaration x) with
                                                        | none => simp only [hS] at h; cases h
                                                        | some sig =>
                                                            simp only [hS] at h
                                                            cases hC : (sig.params.isEmpty && sig.results.size == 1) with
                                                            | false => simp only [hC, Bool.false_eq_true, ↓reduceIte] at h; cases h
                                                            | true =>
                                                                simp only [hC, ↓reduceIte] at h
                                                                rcases List.mem_cons.mp hq with rfl | hq
                                                                · exact ⟨sig, hS, (Bool.and_eq_true _ _).mp hC⟩
                                                                · exact ih h q hq
                                                  cases hM : m.memory
                                                  · simp only [hM] at hOrig ⊢
                                                    cases hNE : (!m.dataSegments.isEmpty)
                                                    · simp only [hNE, Bool.false_eq_true, ↓reduceIte] at hOrig ⊢
                                                      close_init_glob_bn hOrig m finishTail goInit
                                                    · simp only [hNE, ↓reduceIte] at hOrig; cases hOrig
                                                  · rename_i mem
                                                    simp only [hM] at hOrig ⊢
                                                    by_cases hMin : mem.pagesMin.toNat ≤ 65536
                                                    · simp only [hMin, ↓reduceIte] at hOrig ⊢
                                                      cases hMax : mem.pagesMax
                                                      · simp only [hMax] at hOrig ⊢
                                                        cases hEN : mem.exportName
                                                        · simp only [hEN] at hOrig ⊢
                                                          split at hOrig; · cases hOrig
                                                          close_init_glob_bn hOrig m finishTail goInit
                                                        · rename_i en
                                                          simp only [hEN] at hOrig ⊢
                                                          split at hOrig; · cases hOrig
                                                          have hNoColl : m'.exports.any (·.toString == en) = false := by
                                                            cases hAny : m'.exports.any (·.toString == en) with
                                                            | false => rfl
                                                            | true =>
                                                                rw [Array.any_eq_true] at hAny
                                                                obtain ⟨i, hi, hEq⟩ := hAny
                                                                simp only [m', bnRewrite, Array.size_map, Array.getElem_map] at hi hEq
                                                                exact False.elim (hSafe.memoryExportSafe mem hM en hEN
                                                                  m.exports[i] (Array.getElem_mem hi) (beq_iff_eq.mp hEq))
                                                          simp only [hNoColl, Bool.false_eq_true, ↓reduceIte]
                                                          split at hOrig; · cases hOrig
                                                          close_init_glob_bn hOrig m finishTail goInit
                                                      · rename_i pm
                                                        simp only [hMax] at hOrig ⊢
                                                        by_cases hPM : (decide (mem.pagesMin.toNat ≤ pm.toNat) && decide (pm.toNat ≤ 65536)) = true
                                                        · simp only [hPM, ↓reduceIte] at hOrig ⊢
                                                          cases hEN : mem.exportName
                                                          · simp only [hEN] at hOrig ⊢
                                                            split at hOrig; · cases hOrig
                                                            close_init_glob_bn hOrig m finishTail goInit
                                                          · rename_i en
                                                            simp only [hEN] at hOrig ⊢
                                                            split at hOrig; · cases hOrig
                                                            have hNoColl : m'.exports.any (·.toString == en) = false := by
                                                              cases hAny : m'.exports.any (·.toString == en) with
                                                              | false => rfl
                                                              | true =>
                                                                  rw [Array.any_eq_true] at hAny
                                                                  obtain ⟨i, hi, hEq⟩ := hAny
                                                                  simp only [m', bnRewrite, Array.size_map, Array.getElem_map] at hi hEq
                                                                  exact False.elim (hSafe.memoryExportSafe mem hM en hEN
                                                                    m.exports[i] (Array.getElem_mem hi) (beq_iff_eq.mp hEq))
                                                            simp only [hNoColl, Bool.false_eq_true, ↓reduceIte]
                                                            split at hOrig; · cases hOrig
                                                            close_init_glob_bn hOrig m finishTail goInit
                                                        · simp only [hPM] at hOrig; cases hOrig
                                                    · simp only [hMin, ↓reduceIte] at hOrig; cases hOrig

/-- **Part 2A (`BinaryNames.prepare` preserves `validateModule`):**
For any validated `PrepareSafe` module, `BinaryNames.prepare m` preserves
`validateModule = .ok ()`. -/
theorem prepare_preserves_validateModule {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hSafe : PrepareSafe m) :
    Fir.Wasm.validateModule (BinaryNames.prepare m) = .ok () := by
  rcases prepare_eq_self_or_rewrite m with hSelf | hRew
  · rw [hSelf]; exact hValid
  · rw [hRew]
    have ⟨hShape, hLazy, hFns⟩ := validateModule_parts hValid
    have hShape' := validateModuleShape_bnRewrite hShape hLazy hSafe
    have ⟨_, _, hLazy'⟩ := bnRewrite_globalKinds_and_lazy hShape hLazy hSafe
    refine validateModule_of_parts hShape' hLazy' ?_
    intro fn' hFn'
    simp only [bnRewrite, Array.mem_map] at hFn'
    obtain ⟨fn, hFn, rfl⟩ := hFn'
    have hValFn := hFns fn hFn
    unfold validateFunction valFunctionWithIndex at hValFn ⊢
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hValFn ⊢
    cases hDL : valFirstDup? (fn.params.map (·.fst) ++ fn.locals.map (·.fst)) with
    | some _ => simp [hDL, Array.map_append] at hValFn
    | none =>
        have hDL' : valFirstDup? ((bnFun (BinaryNames.reference m) fn).params.map (·.fst) ++
            (bnFun (BinaryNames.reference m) fn).locals.map (·.fst)) = none := by
          rw [valFirstDup_none_iff_nodup]
          have hNd := (valFirstDup_none_iff_nodup _).mp hDL
          have hEq : ((bnFun (BinaryNames.reference m) fn).params.map (·.fst) ++
              (bnFun (BinaryNames.reference m) fn).locals.map (·.fst)).toList =
              (fn.params.map (·.fst) ++ fn.locals.map (·.fst)).toList.map binaryLocalName := by
            simp [bnFun, Array.toList_append, Array.toList_map, List.map_map, Function.comp_def]
          rw [hEq]
          exact list_nodup_map_on hNd fun _ _ _ _ h => binaryLocalName_inj h
        simp only [bnFun] at hDL'
        simp only [hDL, Array.map_append] at hValFn ⊢
        rw [hDL']
        dsimp only
        cases hDB : valFirstDup? (collectLabels fn.body).toArray with
        | some _ => simp [hDB] at hValFn
        | none =>
            have hDB' : valFirstDup? (collectLabels (bnInstructions (BinaryNames.reference m) fn.body)).toArray = none := by
              rw [collectLabels_bnInstructions]; exact hDB
            simp only [hDB, hDB'] at hValFn ⊢
            cases hChk : checkInstructions (validationContext m.checkIndex m fn) (some []) fn.body with
            | error _ => simp [hChk] at hValFn
            | ok flow =>
                have hChk' : checkInstructions
                    (validationContext (bnRewrite m (BinaryNames.reference m)).checkIndex
                      (bnRewrite m (BinaryNames.reference m))
                      (bnFun (BinaryNames.reference m) fn))
                    (some []) (bnInstructions (BinaryNames.reference m) fn.body) = .ok flow :=
                  checkInstructions_bnInstructions hShape hLazy hSafe (lbls := []) hChk
                simp only [bnFun] at hChk'
                simp only [hChk, hChk'] at hValFn ⊢
                cases hBr : flow.branches.head? with
                | some _ => simp [hBr] at hValFn
                | none =>
                    simp only [hBr] at hValFn ⊢
                    cases hFt : flow.fallthrough with
                    | none => rfl
                    | some actual =>
                        simp only [hFt] at hValFn ⊢
                        by_cases hM : stackMatches actual fn.results.toList = true
                        · simp [hM]
                        · simp [hM] at hValFn

/-- **Part 2B (`BinaryNames.prepare` preserves `AllInitializersHaveCacheGuard`):**
For any validated `PrepareSafe` module, `BinaryNames.prepare m` preserves
`AllInitializersHaveCacheGuard`. -/
theorem prepare_preserves_cacheGuard {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hSafe : PrepareSafe m)
    (hGuard : AllInitializersHaveCacheGuard m) :
    AllInitializersHaveCacheGuard (BinaryNames.prepare m) := by
  rcases prepare_eq_self_or_rewrite m with hSelf | hRew
  · rw [hSelf]; exact hGuard
  · rw [hRew]
    have ⟨hShape, hLazy, _⟩ := validateModule_parts hValid
    have hInitSafe : ∀ n ∈ m.initializers, SafeRefName m n := by
      intro n hn
      simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true, Array.all_eq_true'] at hLazy
      have hD := hLazy.2 n hn
      unfold Module.callSignature? at hD
      cases hI : m.imports.find? (·.declaration? == some n) with
      | some imp =>
          have hP := (Array.find?_eq_some_iff_getElem.mp hI).1
          exact Or.inr (hSafe.externalSafe imp (Array.mem_of_find?_eq_some hI) n (beq_iff_eq.mp hP))
      | none =>
          cases hF : m.functions.find? (·.name == n) with
          | some fn =>
              have hP := (Array.find?_eq_some_iff_getElem.mp hF).1
              exact Or.inl (Array.mem_map.mpr ⟨fn, Array.mem_of_find?_eq_some hF, beq_iff_eq.mp hP⟩)
          | none => simp [hI, hF] at hD
    intro name' hName' fn' hFn' hEq
    simp only [bnRewrite, Array.mem_map] at hName' hFn'
    obtain ⟨init, hInit, rfl⟩ := hName'
    obtain ⟨fn, hFn, rfl⟩ := hFn'
    have hFnSafe : SafeRefName m fn.name := Or.inl (Array.mem_map.mpr ⟨fn, hFn, rfl⟩)
    have hSame : fn.name = init := reference_inj_on_safe hFnSafe (hInitSafe init hInit) hEq
    obtain ⟨kind, hRes, hOp⟩ := hGuard init hInit fn hFn hSame
    refine ⟨kind, hRes, ?_⟩
    exact Array.mem_map.mpr ⟨RuntimeOp.cacheSet init kind, hOp, rfl⟩

/-- **Part 2C (Prepared Module Coverage & Export Readiness):**
For any validated `PrepareSafe` module with `AllInitializersHaveCacheGuard`,
`BinaryNames.prepare m` preserves `validateModule = .ok ()`,
`AllInitializersHaveCacheGuard`, renamed exports (`m.exports.map binaryName`),
wire-name safety, and binary encoding (`encode` & `encodeValidated`). -/
theorem prepare_ok_of_routed {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hSafe : PrepareSafe m)
    (hGuard : AllInitializersHaveCacheGuard m) :
    let prepared := BinaryNames.prepare m
    Fir.Wasm.validateModule prepared = .ok () ∧
    AllInitializersHaveCacheGuard prepared ∧
    prepared.exports.toList = m.exports.toList.map binaryName ∧
    prepared.functions.toList.map Function.name =
      (m.functions.toList.map Function.name).map binaryName ∧
    ∃ bytes, Fir.Wasm.Emit.encode prepared = .ok bytes ∧
      Fir.Wasm.Emit.encodeValidated prepared = .ok bytes := by
  have hValP := prepare_preserves_validateModule hValid hSafe
  have hGuardP := prepare_preserves_cacheGuard hValid hSafe hGuard
  have ⟨hShape, _, _⟩ := validateModule_parts hValid
  have hExpIn := exports_in_functions_of_validateModuleShape hShape
  have hExpDef : ∀ n ∈ m.exports.toList, n ∈ m.functions.toList.map Function.name := by
    intro n hn
    have h := hExpIn n (Array.mem_toList_iff.mp hn)
    simpa [Array.toList_map] using Array.mem_toList_iff.mpr h
  exact ⟨hValP, hGuardP, BinaryNames.prepare_exports m hExpDef,
    BinaryNames.prepare_definitions m, encode_ok_of_validateModule hValP⟩

/-!
## Part 3: Automatic `PrepareSafe` on `binaryBackend.Supported` & Full Stage 3 Composition

We show that every `binaryBackend.Supported` program lowered via `lower` and
`lowerWithTailCalls` (and optionally routed via `CachedExport.route`) satisfies
`PrepareSafe` automatically — with ZERO extra side conditions!

Then we compose Parts 1 & 2 with `RoutedCoverage` in BOTH orders:
1. `routed_then_prepared_ok_of_accepted` (`lowerWithTailCalls → route → prepare → encode`)
2. `prepared_then_routed_ok_of_accepted` (the exact `compileBinaryArtifact` order:
   `lowerWithTailCalls → BinaryNames.prepare → CachedExport.route (entries.map binaryName) → encode`)
3. `compileBinaryArtifact_of_linked_valid` (discharging the entire post-link
   validation + binary encoding + 256 MiB size-gate step of `compileBinaryArtifact`).
-/

open Lean.Compiler

private def InstrRuntimeOpProp (P : RuntimeOp → Prop) : Instruction → Prop
  | .call (.runtime op) => P op
  | .block _ body | .loop _ body => ∀ i ∈ body, InstrRuntimeOpProp P i
  | .ifElse t e => (∀ i ∈ t, InstrRuntimeOpProp P i) ∧ (∀ i ∈ e, InstrRuntimeOpProp P i)
  | _ => True
termination_by i => sizeOf i

private theorem instrRuntimeOpProp_append {P : RuntimeOp → Prop}
    {xs ys : List Instruction}
    (hx : ∀ i ∈ xs, InstrRuntimeOpProp P i)
    (hy : ∀ i ∈ ys, InstrRuntimeOpProp P i) :
    ∀ i ∈ xs ++ ys, InstrRuntimeOpProp P i := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact hx i h
  · exact hy i h

private theorem collectInstruction_all_of_instr {P : RuntimeOp → Prop}
    (instr : Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    (hSt : ∀ op ∈ st.1, P op)
    (hI : InstrRuntimeOpProp P instr) :
    ∀ op ∈ (collectRuntimeOpsFrom.collectInstruction st instr).1, P op := by
  cases instr with
  | call tgt =>
      intro op hOp
      cases tgt with
      | declaration _ =>
          unfold collectRuntimeOpsFrom.collectInstruction at hOp
          exact hSt op hOp
      | runtime rop =>
          simp only [collectRuntimeOpsFrom.collectInstruction] at hOp
          split at hOp
          · exact hSt op hOp
          · simp only [Array.mem_push] at hOp
            rcases hOp with hOld | rfl
            · exact hSt op hOld
            · simp only [InstrRuntimeOpProp] at hI; exact hI
  | block lbl body =>
      simp only [InstrRuntimeOpProp] at hI
      have go : ∀ (xs : List Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
          (∀ op ∈ s.1, P op) →
          (∀ i ∈ xs, InstrRuntimeOpProp P i) →
          (∀ i ∈ xs, sizeOf i < sizeOf (Instruction.block lbl body)) →
          ∀ op ∈ (xs.foldl collectRuntimeOpsFrom.collectInstruction s).1, P op := by
        intro xs
        induction xs with
        | nil => intro s hs _ _; exact hs
        | cons x rest ih =>
            intro s hs hxs hLt
            have hxLt := hLt x List.mem_cons_self
            exact ih _ (collectInstruction_all_of_instr x s hs (hxs x List.mem_cons_self))
              (fun i hi => hxs i (List.mem_cons_of_mem _ hi))
              (fun i hi => hLt i (List.mem_cons_of_mem _ hi))
      simpa only [collectRuntimeOpsFrom.collectInstruction] using
        go body st hSt hI fun i hi => by
          have := List.sizeOf_lt_of_mem hi
          simp_all; omega
  | loop lbl body =>
      simp only [InstrRuntimeOpProp] at hI
      have go : ∀ (xs : List Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
          (∀ op ∈ s.1, P op) →
          (∀ i ∈ xs, InstrRuntimeOpProp P i) →
          (∀ i ∈ xs, sizeOf i < sizeOf (Instruction.loop lbl body)) →
          ∀ op ∈ (xs.foldl collectRuntimeOpsFrom.collectInstruction s).1, P op := by
        intro xs
        induction xs with
        | nil => intro s hs _ _; exact hs
        | cons x rest ih =>
            intro s hs hxs hLt
            have hxLt := hLt x List.mem_cons_self
            exact ih _ (collectInstruction_all_of_instr x s hs (hxs x List.mem_cons_self))
              (fun i hi => hxs i (List.mem_cons_of_mem _ hi))
              (fun i hi => hLt i (List.mem_cons_of_mem _ hi))
      simpa only [collectRuntimeOpsFrom.collectInstruction] using
        go body st hSt hI fun i hi => by
          have := List.sizeOf_lt_of_mem hi
          simp_all; omega
  | ifElse t e =>
      simp only [InstrRuntimeOpProp] at hI
      have go : ∀ (xs : List Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
          (∀ op ∈ s.1, P op) →
          (∀ i ∈ xs, InstrRuntimeOpProp P i) →
          (∀ i ∈ xs, sizeOf i < sizeOf (Instruction.ifElse t e)) →
          ∀ op ∈ (xs.foldl collectRuntimeOpsFrom.collectInstruction s).1, P op := by
        intro xs
        induction xs with
        | nil => intro s hs _ _; exact hs
        | cons x rest ih =>
            intro s hs hxs hLt
            have hxLt := hLt x List.mem_cons_self
            exact ih _ (collectInstruction_all_of_instr x s hs (hxs x List.mem_cons_self))
              (fun i hi => hxs i (List.mem_cons_of_mem _ hi))
              (fun i hi => hLt i (List.mem_cons_of_mem _ hi))
      have hMid := go t st hSt hI.1 fun i hi => by
        have := List.sizeOf_lt_of_mem hi; simp_all; omega
      simpa only [collectRuntimeOpsFrom.collectInstruction] using
        go e _ hMid hI.2 fun i hi => by
          have := List.sizeOf_lt_of_mem hi; simp_all; omega
  | _ =>
      intro op hOp
      unfold collectRuntimeOpsFrom.collectInstruction at hOp
      exact hSt op hOp
termination_by sizeOf instr

private theorem collectRuntimeOps_all_of_instrs {P : RuntimeOp → Prop}
    {fns : Array Fir.Wasm.Function}
    (hAll : ∀ fn ∈ fns, ∀ i ∈ fn.body, InstrRuntimeOpProp P i) :
    ∀ op ∈ Fir.Wasm.collectRuntimeOps fns, P op := by
  have hFoldL : ∀ (xs : List Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ op ∈ s.1, P op) →
      (∀ i ∈ xs, InstrRuntimeOpProp P i) →
      ∀ op ∈ (xs.foldl collectRuntimeOpsFrom.collectInstruction s).1, P op := by
    intro xs
    induction xs with
    | nil => intro s hs _; exact hs
    | cons x rest ih =>
        intro s hs hxs
        exact ih _ (collectInstruction_all_of_instr x s hs (hxs x List.mem_cons_self))
          fun i hi => hxs i (List.mem_cons_of_mem _ hi)
  have hFoldFns : ∀ (fs : List Fir.Wasm.Function) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ op ∈ s.1, P op) →
      (∀ fn ∈ fs, ∀ i ∈ fn.body, InstrRuntimeOpProp P i) →
      ∀ op ∈ (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) s).1, P op := by
    intro fs
    induction fs with
    | nil => intro s hs _; exact hs
    | cons fn rest ih =>
        intro s hs hfs
        exact ih _ (hFoldL fn.body s hs (hfs fn List.mem_cons_self))
          fun f hf => hfs f (List.mem_cons_of_mem _ hf)
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  exact hFoldFns fns.toList (#[], _) (fun op h => nomatch Array.not_mem_empty op h)
    fun fn hfn => hAll fn (Array.mem_toList_iff.mp hfn)

private theorem collectClosureDispatch_mem_inv {ops : Array RuntimeOp} {n : Name}
    (hMem : n ∈ Fir.Wasm.collectClosureDispatch ops) :
    ∃ op ∈ ops, op.closureTarget? = some n := by
  have go : ∀ (xs : List RuntimeOp) (acc : Array Name),
      (∀ x ∈ acc, ∃ op ∈ ops, op.closureTarget? = some x) →
      (∀ op ∈ xs, op ∈ ops) →
      ∀ x ∈ xs.foldl (fun targets operation =>
        match operation.closureTarget? with
        | none => targets
        | some target => if targets.contains target then targets else targets.push target) acc,
      ∃ op ∈ ops, op.closureTarget? = some x := by
    intro xs
    induction xs with
    | nil => intro acc hAcc _ x hx; exact hAcc x hx
    | cons op rest ih =>
        intro acc hAcc hSub
        apply ih
        · intro x hx
          dsimp only at hx
          cases hCT : op.closureTarget? with
          | none =>
              rw [hCT] at hx
              exact hAcc x hx
          | some t =>
              rw [hCT] at hx
              dsimp only at hx
              split at hx
              · exact hAcc x hx
              · simp only [Array.mem_push] at hx
                rcases hx with hOld | rfl
                · exact hAcc x hOld
                · exact ⟨op, hSub op List.mem_cons_self, hCT⟩
        · intro q hq; exact hSub q (List.mem_cons_of_mem _ hq)
  unfold Fir.Wasm.collectClosureDispatch at hMem
  rw [← Array.foldl_toList] at hMem
  exact go ops.toList #[] (fun _ h => nomatch Array.not_mem_empty _ h)
    (fun op h => Array.mem_toList_iff.mp h) n hMem

private def DeclRefOp (program : ImpureProgram) (op : RuntimeOp) : Prop :=
  ∀ n, runtimeOpRefName? op = some n → ∃ d ∈ program.decls, d.name = n

private theorem getLocal_declRefOp {context : Fir.Wasm.Context} {fv : FVarId}
    {instr : Instruction} {k : AbiKind}
    (h : Fir.Wasm.getLocal context fv = .ok (instr, k)) :
    InstrRuntimeOpProp (DeclRefOp context.program) instr := by
  unfold Fir.Wasm.getLocal at h
  cases hF : Fir.Wasm.findLocalKind? context.localKinds fv with
  | none => simp [hF] at h
  | some _ => simp [hF] at h; rcases h with ⟨rfl, _⟩; simp only [InstrRuntimeOpProp]

private theorem compileArg_declRefOp {context : Fir.Wasm.Context} {arg : LCNF.Arg .impure}
    {instrs : List Instruction} {k : AbiKind}
    (h : Fir.Wasm.compileArg context arg = .ok (instrs, k)) :
    ∀ i ∈ instrs, InstrRuntimeOpProp (DeclRefOp context.program) i := by
  cases arg with
  | erased =>
      simp only [Fir.Wasm.compileArg, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
  | fvar fv =>
      simp only [Fir.Wasm.compileArg] at h
      cases hF : Fir.Wasm.findLocalKind? context.localKinds fv with
      | none => simp [hF] at h
      | some _ =>
          simp only [hF, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
  | type _ impossible => nomatch impossible

private theorem compileArgs_declRefOp {context : Fir.Wasm.Context}
    {args : Array (LCNF.Arg .impure)} {instrs : List Instruction} {ks : Array AbiKind}
    (h : Fir.Wasm.compileArgs context args = .ok (instrs, ks)) :
    ∀ i ∈ instrs, InstrRuntimeOpProp (DeclRefOp context.program) i := by
  have go : ∀ (xs : List (LCNF.Arg .impure)) (acc : List Instruction × Array AbiKind)
      (out : List Instruction × Array AbiKind),
      (∀ i ∈ acc.1, InstrRuntimeOpProp (DeclRefOp context.program) i) →
      xs.foldlM (m := Except CompileError) (fun (ins, kinds) arg => do
        let (a, k) ← Fir.Wasm.compileArg context arg
        return (ins ++ a, kinds.push k)) acc = .ok out →
      ∀ i ∈ out.1, InstrRuntimeOpProp (DeclRefOp context.program) i := by
    intro xs
    induction xs with
    | nil =>
        intro acc out hAcc hFold
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hFold
        subst hFold; exact hAcc
    | cons a rest ih =>
        intro acc out hAcc hFold
        simp only [List.foldlM_cons, Bind.bind, Except.bind, pure, Except.pure] at hFold
        cases hA : Fir.Wasm.compileArg context a with
        | error _ => simp [hA] at hFold
        | ok p =>
            simp only [hA] at hFold
            exact ih _ out (instrRuntimeOpProp_append hAcc (compileArg_declRefOp hA)) hFold
  unfold Fir.Wasm.compileArgs at h
  rw [← Array.foldlM_toList] at h
  exact go args.toList ([], #[]) (instrs, ks) (fun _ hx => by cases hx) h

private theorem compileDeclArg_declRefOp {context : Fir.Wasm.Context}
    {param : LCNF.Param .impure} {arg : LCNF.Arg .impure}
    {instrs : List Instruction} {k : AbiKind}
    (h : Fir.Wasm.compileDeclarationArgument context param arg = .ok (instrs, k)) :
    ∀ i ∈ instrs, InstrRuntimeOpProp (DeclRefOp context.program) i := by
  unfold Fir.Wasm.compileDeclarationArgument at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  cases hA : Fir.Wasm.compileArg context arg with
  | error _ => simp [hA] at h
  | ok p =>
      simp only [hA] at h
      cases hK : Fir.Wasm.checkedAbiKind? param.type with
      | error _ => simp [hK] at h
      | ok opt =>
          simp only [hK] at h
          cases opt with
          | none =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
          | some _ =>
              simp only [Except.ok.injEq] at h
              cases h
              exact compileArg_declRefOp hA

private theorem compileDeclArgs_declRefOp {context : Fir.Wasm.Context}
    {target : LCNF.Decl .impure} {args : Array (LCNF.Arg .impure)}
    {instrs : List Instruction} {ks : Array AbiKind}
    (h : Fir.Wasm.compileDeclarationArguments context target args = .ok (instrs, ks)) :
    ∀ i ∈ instrs, InstrRuntimeOpProp (DeclRefOp context.program) i := by
  unfold Fir.Wasm.compileDeclarationArguments at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  rw [← Array.foldlM_toList] at h
  have go : ∀ (xs : List (LCNF.Param .impure × LCNF.Arg .impure))
      (acc out : List Instruction × Array AbiKind),
      (∀ i ∈ acc.1, InstrRuntimeOpProp (DeclRefOp context.program) i) →
      xs.foldlM (m := Except CompileError) (fun (ins, kinds) pair => do
        let expected ← Fir.Wasm.checkedDeclarationParamKind context.program target pair.fst
        let (argument, actual) ← Fir.Wasm.compileDeclarationArgument context pair.fst pair.snd
        unless actual.leanCompatible expected do
          throw (.malformed "named-call argument is not Lean-compatible with its parameter ABI")
        return (ins ++ argument, kinds.push actual)) acc = .ok out →
      ∀ i ∈ out.1, InstrRuntimeOpProp (DeclRefOp context.program) i := by
    intro xs
    induction xs with
    | nil =>
        intro acc out hAcc hF
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
        subst hF; exact hAcc
    | cons pr rest ih =>
        intro acc out hAcc hF
        simp only [List.foldlM_cons, Bind.bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at hF
        cases hE : Fir.Wasm.checkedDeclarationParamKind context.program target pr.1 with
        | error _ => simp [hE] at hF
        | ok exp =>
            simp only [hE] at hF
            cases hA : Fir.Wasm.compileDeclarationArgument context pr.1 pr.2 with
            | error _ => simp [hA] at hF
            | ok p =>
                simp only [hA] at hF
                cases hLC : p.2.leanCompatible exp with
                | false => simp only [hLC, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
                | true =>
                    simp only [hLC, ↓reduceIte] at hF
                    exact ih _ out (instrRuntimeOpProp_append hAcc (compileDeclArg_declRefOp hA)) hF
  exact go (target.params.zip args).toList ([], #[]) (instrs, ks) (fun _ hx => by cases hx) h

private theorem compilePartialArgs_declRefOp {context : Fir.Wasm.Context}
    {target : LCNF.Decl .impure} {args : Array (LCNF.Arg .impure)}
    {instrs : List Instruction} {ks : Array AbiKind}
    (h : Fir.Wasm.compilePartialArguments context target args = .ok (instrs, ks)) :
    ∀ i ∈ instrs, InstrRuntimeOpProp (DeclRefOp context.program) i := by
  unfold Fir.Wasm.compilePartialArguments at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  cases hEK : Fir.Wasm.checkedDeclarationParameterKinds context.program target with
  | error _ => simp [hEK] at h
  | ok expectedKinds =>
      simp only [hEK] at h
      rw [← Array.foldlM_toList] at h
      have go : ∀ (xs : List ((LCNF.Param .impure × LCNF.Arg .impure) × AbiKind))
          (acc out : List Instruction × Array AbiKind),
          (∀ i ∈ acc.1, InstrRuntimeOpProp (DeclRefOp context.program) i) →
          xs.foldlM (m := Except CompileError) (fun (ins, kinds) pair => do
            let (argument, kind) ← Fir.Wasm.compilePartialArgument context pair.fst.fst pair.snd pair.fst.snd
            return (ins ++ argument, kinds.push kind)) acc = .ok out →
          ∀ i ∈ out.1, InstrRuntimeOpProp (DeclRefOp context.program) i := by
        intro xs
        induction xs with
        | nil =>
            intro acc out hAcc hF
            simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
            subst hF; exact hAcc
        | cons pr rest ih =>
            intro acc out hAcc hF
            simp only [List.foldlM_cons, Bind.bind, Except.bind, pure, Except.pure] at hF
            cases hA : Fir.Wasm.compilePartialArgument context pr.1.1 pr.2 pr.1.2 with
            | error _ => simp [hA] at hF
            | ok p =>
                have hP : ∀ i ∈ p.1, InstrRuntimeOpProp (DeclRefOp context.program) i := by
                  unfold Fir.Wasm.compilePartialArgument at hA
                  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
                    MonadExceptOf.throw] at hA
                  cases hD : Fir.Wasm.compileDeclarationArgument context pr.1.1 pr.1.2 with
                  | error _ => simp [hD] at hA
                  | ok q =>
                      simp only [hD] at hA
                      split at hA; · cases hA
                      simp only [Except.ok.injEq] at hA
                      subst hA
                      exact compileDeclArg_declRefOp hD
                simp only [hA] at hF
                exact ih _ out (instrRuntimeOpProp_append hAcc hP) hF
      exact go (((target.params.extract 0 args.size).zip args).zip (expectedKinds.extract 0 args.size)).toList
        ([], #[]) (instrs, ks) (fun _ hx => by cases hx) h

private theorem compileClosureCandidateChainFrom_declRefOp {program : ImpureProgram}
    {final : List Instruction}
    (hFinal : ∀ i ∈ final, InstrRuntimeOpProp (DeclRefOp program) i)
    {cands : List (List Instruction × List Instruction)}
    (hC : ∀ c ∈ cands, (∀ i ∈ c.1, InstrRuntimeOpProp (DeclRefOp program) i) ∧
      (∀ i ∈ c.2, InstrRuntimeOpProp (DeclRefOp program) i)) :
    ∀ i ∈ Fir.Wasm.compileClosureCandidateChainFrom final cands,
      InstrRuntimeOpProp (DeclRefOp program) i := by
  induction cands with
  | nil =>
      intro i hi
      simp only [Fir.Wasm.compileClosureCandidateChainFrom, List.foldr_nil] at hi
      exact hFinal i hi
  | cons c rest ih =>
      simp only [Fir.Wasm.compileClosureCandidateChainFrom, List.foldr_cons]
      have ⟨h1, h2⟩ := hC c List.mem_cons_self
      have hR := ih fun x hx => hC x (List.mem_cons_of_mem _ hx)
      apply instrRuntimeOpProp_append h1
      intro i hi
      simp only [List.mem_singleton] at hi
      subst hi
      simp only [InstrRuntimeOpProp]
      exact ⟨h2, hR⟩

private theorem compileClosureCandidateAt_declRefOp {program : ImpureProgram}
    {declId closureId : FVarId} {resultKind : AbiKind}
    {argCode : List Instruction} {argKinds : Array AbiKind}
    {target : LCNF.Decl .impure} (hTargetMem : target ∈ program.decls)
    {paramKinds : Array AbiKind} {fixed : Nat}
    (hArg : ∀ i ∈ argCode, InstrRuntimeOpProp (DeclRefOp program) i)
    {cand : List Instruction × List Instruction}
    (hAt : Fir.Wasm.compileClosureCandidateAt declId closureId resultKind argCode argKinds
      target paramKinds fixed = some cand) :
    (∀ i ∈ cand.1, InstrRuntimeOpProp (DeclRefOp program) i) ∧
    (∀ i ∈ cand.2, InstrRuntimeOpProp (DeclRefOp program) i) := by
  unfold Fir.Wasm.compileClosureCandidateAt at hAt
  split at hAt; · cases hAt
  dsimp only at hAt
  split at hAt; · cases hAt
  have hFields : ∀ i ∈ Fir.Wasm.compileFixedClosureFields closureId target paramKinds.size fixed paramKinds ++ argCode,
      InstrRuntimeOpProp (DeclRefOp program) i := by
    apply instrRuntimeOpProp_append _ hArg
    intro i hi
    unfold Fir.Wasm.compileFixedClosureFields at hi
    simp only [List.mem_flatMap] at hi
    obtain ⟨idx, _, hi⟩ := hi
    unfold Fir.Wasm.compileFixedClosureField at hi
    cases hIdx : paramKinds[idx]? with
    | none => simp only [hIdx] at hi; cases hi
    | some kind =>
        simp only [hIdx] at hi
        cases kind
        all_goals
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          first
            | (subst hi; simp only [InstrRuntimeOpProp])
            | (rcases hi with rfl | rfl
               · simp only [InstrRuntimeOpProp]
               · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]
                 intro n hn; cases hn; exact ⟨target, hTargetMem, rfl⟩)
  have hMatcher : ∀ i ∈ [Instruction.localGet closureId,
      Instruction.call (.runtime (.closureMatches target.name paramKinds.size fixed))],
      InstrRuntimeOpProp (DeclRefOp program) i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simp only [InstrRuntimeOpProp]
    · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]
      intro n hn; cases hn; exact ⟨target, hTargetMem, rfl⟩
  split at hAt
  · split at hAt; · cases hAt
    simp only [Option.some.injEq] at hAt
    subst hAt
    refine ⟨hMatcher, instrRuntimeOpProp_append hFields ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]
      intro n hn; cases hn; exact ⟨target, hTargetMem, rfl⟩
    · simp only [InstrRuntimeOpProp]
  · simp only [Bind.bind, Option.bind] at hAt
    cases hTR : Fir.Wasm.effectiveDeclarationResultKind? target with
    | none => simp [hTR] at hAt
    | some tr =>
        simp only [hTR] at hAt
        split at hAt; · cases hAt
        simp only [Option.some.injEq] at hAt
        subst hAt
        refine ⟨hMatcher, instrRuntimeOpProp_append hFields ?_⟩
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> simp only [InstrRuntimeOpProp]

private theorem applyFunction_declRefOp {program : ImpureProgram} {n : Nat} :
    ∀ i ∈ (Fir.Wasm.applyFunction program program.decls n).body,
      InstrRuntimeOpProp (DeclRefOp program) i := by
  unfold Fir.Wasm.applyFunction
  dsimp only
  apply instrRuntimeOpProp_append
  · rw [Fir.Wasm.compileClosureCandidateChain_eq]
    apply compileClosureCandidateChainFrom_declRefOp
    · intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
    · intro cand hCand
      unfold Fir.Wasm.applyCandidates at hCand
      simp only [List.mem_flatMap] at hCand
      obtain ⟨target, hTarget, hCand⟩ := hCand
      have hTargetMem : target ∈ program.decls := Array.mem_toList_iff.mp hTarget
      cases hPK : Fir.Wasm.declarationParameterKinds? program target with
      | none => simp [hPK] at hCand
      | some paramKinds =>
          simp only [hPK, List.mem_filterMap] at hCand
          obtain ⟨fixed, _, hAt⟩ := hCand
          unfold Fir.Wasm.applyCandidateAt at hAt
          simp only [Bind.bind, Option.bind, pure] at hAt
          cases hArgs : Fir.Wasm.applyArguments (paramKinds.extract fixed (fixed + min n (paramKinds.size - fixed))) with
          | none => simp [hArgs] at hAt
          | some ck =>
              obtain ⟨code, kinds⟩ := ck
              simp only [hArgs] at hAt
              have hCodeOk : ∀ i ∈ code, InstrRuntimeOpProp (DeclRefOp program) i := by
                unfold Fir.Wasm.applyArguments at hArgs
                generalize (paramKinds.extract fixed (fixed + min n (paramKinds.size - fixed))).toList.zipIdx = xs at hArgs
                simp only [Bind.bind, Option.bind, pure] at hArgs
                cases hM : xs.mapM (fun x => Fir.Wasm.applyArgument x.1 x.2) with
                | none => simp [hM] at hArgs
                | some pairs =>
                    simp only [hM, Option.some.injEq, Prod.mk.injEq] at hArgs
                    have hCodeEq := hArgs.1
                    subst hCodeEq
                    intro i hi
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
                    have hMem : ∀ {xs : List (AbiKind × Nat)} {ys : List (Instruction × AbiKind)},
                        xs.mapM (fun x => Fir.Wasm.applyArgument x.1 x.2) = some ys →
                        ∀ q ∈ ys, InstrRuntimeOpProp (DeclRefOp program) q.1 := by
                      intro xs
                      induction xs with
                      | nil => intro ys h; simp at h; subst h; intro _ hq; cases hq
                      | cons x rest ih =>
                          intro ys h
                          simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at h
                          cases h1 : Fir.Wasm.applyArgument x.1 x.2 with
                          | none => simp [h1] at h
                          | some a =>
                              simp only [h1] at h
                              cases h2 : rest.mapM (fun x => Fir.Wasm.applyArgument x.1 x.2) with
                              | none => simp [h2] at h
                              | some b =>
                                  simp only [h2, Option.some.injEq] at h
                                  subst h
                                  intro q hq
                                  rcases List.mem_cons.mp hq with rfl | hq
                                  · unfold Fir.Wasm.applyArgument at h1
                                    split at h1
                                    · simp only [Option.some.injEq] at h1; subst h1; simp only [InstrRuntimeOpProp]
                                    · split at h1
                                      · simp only [Option.some.injEq] at h1; subst h1; simp only [InstrRuntimeOpProp]
                                      · cases h1
                                  · exact ih h2 q hq
                    exact hMem hM p hp
              have hExcess : ∀ taken, ∀ i ∈ Fir.Wasm.applyExcess n taken, InstrRuntimeOpProp (DeclRefOp program) i := by
                intro taken
                refine instrRuntimeOpProp_append (instrRuntimeOpProp_append ?_ ?_) ?_
                · intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
                · intro i hi
                  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
                  simp only [InstrRuntimeOpProp]
                · intro i hi
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with rfl | rfl <;> simp only [InstrRuntimeOpProp]
              split at hAt
              · cases hC : Fir.Wasm.compileClosureCandidateAt Fir.Wasm.applyErasedId Fir.Wasm.applyClosureId .erased
                    code kinds target paramKinds fixed with
                | none => simp [hC] at hAt
                | some mb =>
                    simp only [hC] at hAt
                    have ⟨hM, hB⟩ := compileClosureCandidateAt_declRefOp hTargetMem hCodeOk hC
                    have hZero : ∀ i ∈ mb.2 ++ [.i32Const .tobject 0, .localSet Fir.Wasm.applyResultId],
                        InstrRuntimeOpProp (DeclRefOp program) i := by
                      refine instrRuntimeOpProp_append hB ?_
                      intro i hi
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with rfl | rfl <;> simp only [InstrRuntimeOpProp]
                    split at hAt <;> cases hAt
                    · exact ⟨hM, instrRuntimeOpProp_append hZero (hExcess _)⟩
                    · exact ⟨hM, hZero⟩
              · cases hC : Fir.Wasm.compileClosureCandidateAt Fir.Wasm.applyResultId Fir.Wasm.applyClosureId .tobject
                    code kinds target paramKinds fixed with
                | none => simp [hC] at hAt
                | some mb =>
                    simp only [hC] at hAt
                    have ⟨hM, hB⟩ := compileClosureCandidateAt_declRefOp hTargetMem hCodeOk hC
                    split at hAt <;> cases hAt
                    · exact ⟨hM, instrRuntimeOpProp_append hB (hExcess _)⟩
                    · exact ⟨hM, hB⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp only [InstrRuntimeOpProp]

private theorem compileClosureDispatch_declRefOp {context : Fir.Wasm.Context}
    (hCands : context.closureCandidates? = none)
    (declId closureId : FVarId) (resultKind : AbiKind)
    {argCode : List Instruction} (argKinds : Array AbiKind)
    (hArg : ∀ i ∈ argCode, InstrRuntimeOpProp (DeclRefOp context.program) i) :
    ∀ i ∈ Fir.Wasm.compileClosureDispatch context declId closureId resultKind argCode argKinds,
      InstrRuntimeOpProp (DeclRefOp context.program) i := by
  unfold Fir.Wasm.compileClosureDispatch
  apply instrRuntimeOpProp_append
  · apply compileClosureCandidateChainFrom_declRefOp
    · intro i hi
      unfold Fir.Wasm.compileClosureFallback at hi
      split at hi
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (rfl | hMid) | (rfl | rfl)
        · simp only [InstrRuntimeOpProp]
        · obtain ⟨⟨instr, kind⟩, hPair, rfl⟩ := List.mem_map.mp hMid
          split
          · simp only [InstrRuntimeOpProp]
          · exact hArg instr (List.of_mem_zip hPair).1
        · simp only [InstrRuntimeOpProp]
        · simp only [InstrRuntimeOpProp]
      · simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
    · intro cand hCand
      simp only [Fir.Wasm.Context.closureTargets, hCands, List.mem_flatMap] at hCand
      obtain ⟨target, hTarget, hCand⟩ := hCand
      have hTargetMem : target ∈ context.program.decls := Array.mem_toList_iff.mp hTarget
      unfold Fir.Wasm.compileClosureCandidatesForTarget at hCand
      cases hPK : Fir.Wasm.declarationParameterKinds? context.program target with
      | none => simp [hPK] at hCand
      | some paramKinds =>
          simp only [hPK] at hCand
          split at hCand; · cases hCand
          simp only [List.mem_filterMap] at hCand
          obtain ⟨fixed, _, hAt⟩ := hCand
          exact compileClosureCandidateAt_declRefOp hTargetMem hArg hAt
  · intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]

private theorem compileLetValue_declRefOp {context : Fir.Wasm.Context}
    (hCands : context.closureCandidates? = none)
    {decl : LCNF.LetDecl .impure} {instrs : List Instruction}
    (h : Fir.Wasm.compileLetValue context decl = .ok instrs) :
    ∀ i ∈ instrs, InstrRuntimeOpProp (DeclRefOp context.program) i := by
  unfold Fir.Wasm.compileLetValue at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  cases hK : Fir.Wasm.letValueKind decl with
  | error _ => simp [hK] at h
  | ok resultKind =>
      simp only [hK] at h
      cases hV : decl.value with
      | lit literal =>
          simp only [hV] at h
          split at h
          · simp only [Except.ok.injEq] at h; subst h
            cases literal <;> intro i hi <;> simp only [Fir.Wasm.compileLiteral, List.mem_singleton] at hi <;> subst hi
            all_goals first
              | (simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn)
              | simp only [InstrRuntimeOpProp]
          · cases h
      | erased =>
          simp only [hV, Except.ok.injEq] at h; subst h
          intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
      | proj _ _ _ impossible => nomatch impossible
      | const _ _ _ impossible => nomatch impossible
      | fvar fv args =>
          simp only [hV] at h
          cases hL : Fir.Wasm.getLocal context fv with
          | error _ => simp [hL] at h
          | ok p =>
              simp only [hL] at h
              cases hA : Fir.Wasm.compileArgs context args with
              | error _ => simp [hA] at h
              | ok q =>
                  simp only [hA] at h
                  split at h
                  · simp only [Except.ok.injEq] at h; subst h
                    intro i hi; simp only [List.mem_singleton] at hi; subst hi
                    exact getLocal_declRefOp hL
                  · simp only [Except.ok.injEq] at h; subst h
                    exact compileClosureDispatch_declRefOp hCands decl.fvarId fv resultKind q.2
                      (compileArgs_declRefOp hA)
      | ctor info args =>
          simp only [hV] at h
          split at h
          · cases hA : Fir.Wasm.compileArgs context args with
            | error _ => simp [hA] at h
            | ok q =>
                simp only [hA, Except.ok.injEq] at h; subst h
                apply instrRuntimeOpProp_append (compileArgs_declRefOp hA)
                intro i hi; simp only [List.mem_singleton] at hi; subst hi
                simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]
                intro _ hn; cases hn
          · cases h
      | oproj idx fv =>
          simp only [hV] at h
          cases hL : Fir.Wasm.getLocal context fv with
          | error _ => simp [hL] at h
          | ok p =>
              simp only [hL, Except.ok.injEq] at h; subst h
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl
              · exact getLocal_declRefOp hL
              · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
      | uproj idx fv =>
          simp only [hV] at h
          cases hL : Fir.Wasm.getLocal context fv with
          | error _ => simp [hL] at h
          | ok p =>
              simp only [hL] at h
              split at h
              · simp only [Except.ok.injEq] at h; subst h
                intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl
                · exact getLocal_declRefOp hL
                · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
              · cases h
      | sproj w off fv =>
          simp only [hV] at h
          cases hL : Fir.Wasm.getLocal context fv with
          | error _ => simp [hL] at h
          | ok p =>
              simp only [hL, Except.ok.injEq] at h; subst h
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl
              · exact getLocal_declRefOp hL
              · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
      | fap name args =>
          simp only [hV] at h
          cases hFD : context.program.findDecl? name with
          | none => simp only [hFD] at h; cases h
          | some target =>
              simp only [hFD] at h
              have hTMem : target ∈ context.program.decls := Array.mem_of_find?_eq_some hFD
              have hTName : target.name = name :=
                beq_iff_eq.mp (Array.find?_eq_some_iff_getElem.mp hFD).1
              split at h
              · cases hTR : Fir.Wasm.effectiveDeclarationResultKind? target with
                | none => simp only [hTR] at h; cases h
                | some trk =>
                    simp only [hTR] at h
                    cases hCI : context.cachedDeclarations.findIdx? (· == name) with
                    | none => simp only [hCI] at h; cases h
                    | some ci =>
                        simp only [hCI, Except.ok.injEq] at h; subst h
                        intro i hi
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                        rcases hi with rfl | rfl | rfl
                        · simp only [InstrRuntimeOpProp]
                        · simp only [InstrRuntimeOpProp]
                          refine ⟨fun _ hx => (by cases hx), ?_⟩
                          intro j hj
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
                          rcases hj with rfl | rfl | rfl | rfl | rfl
                          · simp only [InstrRuntimeOpProp]
                          · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]
                            intro n hn; cases hn
                            exact ⟨target, hTMem, hTName⟩
                          · simp only [InstrRuntimeOpProp]
                          · simp only [InstrRuntimeOpProp]
                          · simp only [InstrRuntimeOpProp]
                        · simp only [InstrRuntimeOpProp]
              · cases hDA : Fir.Wasm.compileDeclarationArguments context target args with
                | error _ => simp [hDA] at h
                | ok q =>
                    simp only [hDA, Except.ok.injEq] at h; subst h
                    apply instrRuntimeOpProp_append (compileDeclArgs_declRefOp hDA)
                    intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
      | pap name args =>
          simp only [hV] at h
          cases hFD : context.program.findDecl? name with
          | none => simp only [hFD] at h; cases h
          | some target =>
              simp only [hFD] at h
              have hTMem : target ∈ context.program.decls := Array.mem_of_find?_eq_some hFD
              have hTName : target.name = name :=
                beq_iff_eq.mp (Array.find?_eq_some_iff_getElem.mp hFD).1
              split at h; · cases h
              cases hPA : Fir.Wasm.compilePartialArguments context target args with
              | error _ => simp [hPA] at h
              | ok q =>
                  simp only [hPA, Except.ok.injEq] at h; subst h
                  apply instrRuntimeOpProp_append (compilePartialArgs_declRefOp hPA)
                  intro i hi; simp only [List.mem_singleton] at hi; subst hi
                  simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]
                  intro n hn; cases hn
                  exact ⟨target, hTMem, hTName⟩
      | reset count fv =>
          simp only [hV] at h
          cases hL : Fir.Wasm.getLocal context fv with
          | error _ => simp [hL] at h
          | ok p =>
              simp only [hL, Except.ok.injEq] at h; subst h
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl
              · exact getLocal_declRefOp hL
              · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
      | reuse fv info upd args =>
          simp only [hV] at h
          cases hL : Fir.Wasm.getLocal context fv with
          | error _ => simp [hL] at h
          | ok p =>
              simp only [hL] at h
              cases hA : Fir.Wasm.compileArgs context args with
              | error _ => simp [hA] at h
              | ok q =>
                  simp only [hA, Except.ok.injEq] at h; subst h
                  intro i hi
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with (rfl | hq) | rfl
                  · exact getLocal_declRefOp hL
                  · exact compileArgs_declRefOp hA i hq
                  · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
      | box ty fv =>
          simp only [hV] at h
          cases hL : Fir.Wasm.getLocal context fv with
          | error _ => simp [hL] at h
          | ok p =>
              simp only [hL] at h
              cases hAK : Fir.Wasm.checkedAbiKind ty with
              | error _ => simp [hAK] at h
              | ok ak =>
                  simp only [hAK] at h
                  split at h; · cases h
                  simp only [Except.ok.injEq] at h; subst h
                  intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with rfl | rfl
                  · exact getLocal_declRefOp hL
                  · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
      | unbox fv =>
          simp only [hV] at h
          cases hL : Fir.Wasm.getLocal context fv with
          | error _ => simp [hL] at h
          | ok p =>
              simp only [hL, Except.ok.injEq] at h; subst h
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl
              · exact getLocal_declRefOp hL
              · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
      | isShared fv =>
          simp only [hV] at h
          cases hL : Fir.Wasm.getLocal context fv with
          | error _ => simp [hL] at h
          | ok p =>
              simp only [hL] at h
              split at h
              · simp only [Except.ok.injEq] at h; subst h
                intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl
                · exact getLocal_declRefOp hL
                · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
              · cases h

private theorem compileJump_declRefOp {context : Fir.Wasm.Context} {fv : FVarId}
    {args : Array (LCNF.Arg .impure)} {instrs : List Instruction}
    (h : Fir.Wasm.compileJump context fv args = .ok instrs) :
    ∀ i ∈ instrs, InstrRuntimeOpProp (DeclRefOp context.program) i := by
  unfold Fir.Wasm.compileJump at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  cases hJ : Fir.Wasm.findJoinPoint? context.joins fv with
  | none => simp only [hJ] at h; cases h
  | some decl =>
      simp only [hJ] at h
      split at h; · cases h
      split at h
      · cases h
      · next argInstrs hFold =>
          simp only [Except.ok.injEq] at h; subst h
          have hArgOk : ∀ i ∈ argInstrs, InstrRuntimeOpProp (DeclRefOp context.program) i := by
            rw [← Array.foldlM_toList] at hFold
            have go : ∀ (xs : List (LCNF.Param .impure × LCNF.Arg .impure))
                (acc out : List Instruction),
                (∀ i ∈ acc, InstrRuntimeOpProp (DeclRefOp context.program) i) →
                xs.foldlM (m := Except CompileError) (fun instructions pair => do
                  let expected ← Fir.Wasm.checkedJoinParamKind decl pair.fst
                  let (argument, actual) ←
                    match pair.snd, expected with
                    | .erased, .object => pure ([Instruction.i32Const AbiKind.object 0], AbiKind.object)
                    | arg@(.fvar fvarId), .object =>
                        let compiled@(_, actual) ← Fir.Wasm.compileArg context arg
                        if actual == AbiKind.tobject && Fir.Wasm.guardedObjectJoinParam decl pair.fst then
                          pure ([Instruction.localGetObject fvarId], AbiKind.object)
                        else
                          pure compiled
                    | arg, _ => Fir.Wasm.compileArg context arg
                  unless actual.leanCompatible expected do
                    throw (.malformed "jump argument is not Lean-compatible with its join parameter ABI")
                  return instructions ++ argument) acc = .ok out →
                ∀ i ∈ out, InstrRuntimeOpProp (DeclRefOp context.program) i := by
              intro xs
              induction xs with
              | nil =>
                  intro acc out hAcc hF
                  simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
                  subst hF; exact hAcc
              | cons pr rest ih =>
                  intro acc out hAcc hF
                  simp only [List.foldlM_cons, Bind.bind, Except.bind, pure, Except.pure,
                    throw, throwThe, MonadExceptOf.throw] at hF
                  cases hE : Fir.Wasm.checkedJoinParamKind decl pr.1 with
                  | error _ => simp [hE] at hF
                  | ok exp =>
                      simp only [hE] at hF
                      cases hArg2 : pr.2 with
                      | type _ impossible => nomatch impossible
                      | erased =>
                          simp only [hArg2] at hF
                          by_cases hObj : exp = AbiKind.object
                          · subst hObj
                            simp only [AbiKind.leanCompatible] at hF
                            exact ih _ out (instrRuntimeOpProp_append hAcc (fun i hi => by
                              simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp])) hF
                          · cases hA : Fir.Wasm.compileArg context .erased with
                            | error _ =>
                                cases exp
                                case object => exact absurd rfl hObj
                                all_goals simp [hA] at hF
                            | ok p =>
                                cases hLC : p.2.leanCompatible exp with
                                | false =>
                                    cases exp
                                    case object => exact absurd rfl hObj
                                    all_goals (simp only [hA, hLC, Bool.false_eq_true, ↓reduceIte] at hF; cases hF)
                                | true =>
                                    cases exp
                                    case object => exact absurd rfl hObj
                                    all_goals
                                      simp only [hA, hLC, ↓reduceIte] at hF
                                      exact ih _ out (instrRuntimeOpProp_append hAcc (compileArg_declRefOp hA)) hF
                      | fvar fvid =>
                          simp only [hArg2] at hF
                          cases hA : Fir.Wasm.compileArg context (.fvar fvid) with
                          | error _ =>
                              cases exp <;> simp [hA] at hF
                          | ok p =>
                              by_cases hObj : exp = AbiKind.object
                              · subst hObj
                                simp only [hA] at hF
                                cases hG : (p.2 == AbiKind.tobject && Fir.Wasm.guardedObjectJoinParam decl pr.1) with
                                | true =>
                                    simp only [hG, AbiKind.leanCompatible, ↓reduceIte] at hF
                                    exact ih _ out (instrRuntimeOpProp_append hAcc (fun i hi => by
                                      simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp])) hF
                                | false =>
                                    simp only [hG, Bool.false_eq_true, ↓reduceIte] at hF
                                    cases hLC : p.2.leanCompatible AbiKind.object with
                                    | false => simp only [hLC, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
                                    | true =>
                                        simp only [hLC, ↓reduceIte] at hF
                                        exact ih _ out (instrRuntimeOpProp_append hAcc (compileArg_declRefOp hA)) hF
                              · cases hLC : p.2.leanCompatible exp with
                                | false =>
                                    cases exp
                                    case object => exact absurd rfl hObj
                                    all_goals (simp only [hA, hLC, Bool.false_eq_true, ↓reduceIte] at hF; cases hF)
                                | true =>
                                    cases exp
                                    case object => exact absurd rfl hObj
                                    all_goals
                                      simp only [hA, hLC, ↓reduceIte] at hF
                                      exact ih _ out (instrRuntimeOpProp_append hAcc (compileArg_declRefOp hA)) hF
            exact go (decl.params.zip args).toList [] argInstrs (fun _ hx => by cases hx) hFold
          apply instrRuntimeOpProp_append
          · apply instrRuntimeOpProp_append hArgOk
            intro i hi
            simp only [List.mem_map] at hi
            obtain ⟨_, _, rfl⟩ := hi; simp only [InstrRuntimeOpProp]
          · intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]

private theorem compileCodeCore_declRefOp (code : LCNF.Code .impure) :
    ∀ {context : Fir.Wasm.Context} {instrs : List Instruction},
      context.closureCandidates? = none →
      Fir.Wasm.compileCodeCore context code = some (.ok instrs) →
      ∀ i ∈ instrs, InstrRuntimeOpProp (DeclRefOp context.program) i := by
  intro context instrs hCands hComp
  rw [Fir.Wasm.compileCodeCore.eq_def] at hComp
  cases code with
  | «let» decl cont =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.bindCont, ExceptT.mk,
        Fir.Wasm.liftCompileResult, Pure.pure, ExceptT.pure] at hComp
      cases hV : Fir.Wasm.compileLetValue context decl with
      | error _ => simp only [hV] at hComp; cases hComp
      | ok valCode =>
          simp only [hV] at hComp
          cases hR : Fir.Wasm.compileCodeCore context cont with
          | none => simp only [hR] at hComp; cases hComp
          | some r =>
              cases r with
              | error _ => simp only [hR] at hComp; cases hComp
              | ok restCode =>
                  simp only [hR] at hComp
                  cases hComp
                  apply instrRuntimeOpProp_append
                  · apply instrRuntimeOpProp_append (compileLetValue_declRefOp hCands hV)
                    intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
                  · exact compileCodeCore_declRefOp cont hCands hR
  | «fun» _ _ impossible => nomatch impossible
  | jp decl cont =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.mk,
        Pure.pure, ExceptT.pure] at hComp
      cases hE : Fir.Wasm.compileCodeCore { context with joins := (decl.fvarId, decl) :: context.joins } cont with
      | none => simp only [hE] at hComp; cases hComp
      | some e =>
          cases e with
          | error _ => simp only [hE] at hComp; cases hComp
          | ok entryCode =>
              simp only [hE] at hComp
              cases hB : Fir.Wasm.compileCodeCore { context with joins := (decl.fvarId, decl) :: context.joins } decl.value with
              | none => simp only [hB] at hComp; cases hComp
              | some b =>
                  cases b with
                  | error _ => simp only [hB] at hComp; cases hComp
                  | ok bodyCode =>
                      simp only [hB] at hComp
                      cases hComp
                      have hValLt : sizeOf decl.value < sizeOf (LCNF.Code.jp decl cont) := by
                        cases decl with
                        | mk f b p t v =>
                            rw [Fir.LeanIR.CoreBodies.funDecl_value_mk]
                            simp only [LCNF.Code.jp.sizeOf_spec, LCNF.FunDecl.mk.sizeOf_spec]
                            omega
                      apply instrRuntimeOpProp_append
                      · intro i hi; simp only [List.mem_singleton] at hi; subst hi
                        simp only [InstrRuntimeOpProp]
                        exact compileCodeCore_declRefOp cont
                          (context := { context with joins := (decl.fvarId, decl) :: context.joins }) hCands hE
                      · exact compileCodeCore_declRefOp decl.value
                          (context := { context with joins := (decl.fvarId, decl) :: context.joins }) hCands hB
  | jmp fv args =>
      simp only [Fir.Wasm.liftCompileResult] at hComp
      exact compileJump_declRefOp (Option.some.inj hComp)
  | cases cs =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.mk] at hComp
      cases hFB : Fir.Wasm.compileCaseFallbackWithM (Fir.Wasm.compileCodeCore context) cs.alts.toList with
      | none => simp only [hFB] at hComp; cases hComp
      | some fb =>
          cases fb with
          | error _ => simp only [hFB] at hComp; cases hComp
          | ok fallback =>
              simp only [hFB] at hComp
              have hFbOk : ∀ i ∈ fallback, InstrRuntimeOpProp (DeclRefOp context.program) i := by
                unfold Fir.Wasm.compileCaseFallbackWithM at hFB
                cases hF : cs.alts.toList.find? Fir.Wasm.isDefaultAlt with
                | none =>
                    simp only [hF, Pure.pure, ExceptT.pure, ExceptT.mk] at hFB
                    cases hFB
                    intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
                | some alt =>
                    have hAltMem : alt ∈ cs.alts.toList := List.mem_of_find?_eq_some hF
                    cases alt with
                    | alt _ _ _ impossible => nomatch impossible
                    | ctorAlt _ _ =>
                        simp only [hF, Pure.pure, ExceptT.pure, ExceptT.mk] at hFB
                        cases hFB
                        intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
                    | default dcode =>
                        simp only [hF] at hFB
                        have hLt : sizeOf dcode < sizeOf (LCNF.Code.cases cs) := by
                          cases cs with
                          | mk tn rt d alts =>
                              cases alts with
                              | mk as =>
                                  have h1 := List.sizeOf_lt_of_mem (show LCNF.Alt.default dcode ∈ as by
                                    rwa [Fir.LeanIR.CoreBodies.cases_alts_mk] at hAltMem)
                                  simp only [LCNF.Code.cases.sizeOf_spec, LCNF.Cases.mk.sizeOf_spec,
                                    Array.mk.sizeOf_spec, LCNF.Alt.default.sizeOf_spec] at h1 ⊢
                                  omega
                        exact compileCodeCore_declRefOp dcode hCands hFB
              have hChain : ∀ (alts : List (LCNF.Alt .impure)) (out : List Instruction),
                  (∀ a ∈ alts, a ∈ cs.alts.toList) →
                  Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCodeCore context)
                    (Fir.Wasm.caseDiscriminatorMode context cs.discr) cs.discr alts fallback = some (.ok out) →
                  ∀ i ∈ out, InstrRuntimeOpProp (DeclRefOp context.program) i := by
                intro alts
                induction alts with
                | nil =>
                    intro out _ hC
                    simp only [Fir.Wasm.compileCaseChainWithM, Pure.pure, ExceptT.pure, ExceptT.mk] at hC
                    cases hC; exact hFbOk
                | cons alt rest ih =>
                    intro out hSub hC
                    cases alt with
                    | alt _ _ _ impossible => nomatch impossible
                    | default _ =>
                        simp only [Fir.Wasm.compileCaseChainWithM] at hC
                        exact ih out (fun a ha => hSub a (List.mem_cons_of_mem _ ha)) hC
                    | ctorAlt info ccode =>
                        simp only [Fir.Wasm.compileCaseChainWithM, Bind.bind, ExceptT.bind,
                          Option.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure,
                          throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at hC
                        split at hC
                        · cases hT : Fir.Wasm.compileCodeCore context ccode with
                          | none => simp only [hT] at hC; cases hC
                          | some tb =>
                              cases tb with
                              | error _ => simp only [hT] at hC; cases hC
                              | ok thenBody =>
                                  simp only [hT] at hC
                                  cases hE : Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCodeCore context)
                                      (Fir.Wasm.caseDiscriminatorMode context cs.discr) cs.discr rest fallback with
                                  | none => simp only [hE] at hC; cases hC
                                  | some eb =>
                                      cases eb with
                                      | error _ => simp only [hE] at hC; cases hC
                                      | ok elseBody =>
                                          simp only [hE] at hC
                                          cases hC
                                          have hAltMem : LCNF.Alt.ctorAlt info ccode ∈ cs.alts.toList :=
                                            hSub _ List.mem_cons_self
                                          have hLt : sizeOf ccode < sizeOf (LCNF.Code.cases cs) := by
                                            cases cs with
                                            | mk tn rt d alts =>
                                                cases alts with
                                                | mk as =>
                                                    have h1 := List.sizeOf_lt_of_mem (show LCNF.Alt.ctorAlt info ccode ∈ as by
                                                      rwa [Fir.LeanIR.CoreBodies.cases_alts_mk] at hAltMem)
                                                    simp only [LCNF.Code.cases.sizeOf_spec, LCNF.Cases.mk.sizeOf_spec,
                                                      Array.mk.sizeOf_spec, LCNF.Alt.ctorAlt.sizeOf_spec] at h1 ⊢
                                                    omega
                                          have hThen := compileCodeCore_declRefOp ccode hCands hT
                                          have hElse := ih elseBody (fun a ha => hSub a (List.mem_cons_of_mem _ ha)) hE
                                          apply instrRuntimeOpProp_append
                                          · cases Fir.Wasm.caseDiscriminatorMode context cs.discr <;>
                                              intro i hi <;> simp only [Fir.Wasm.caseTagTest, List.mem_cons, List.not_mem_nil, or_false] at hi
                                            · rcases hi with rfl | rfl | rfl
                                              · simp only [InstrRuntimeOpProp]
                                              · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
                                              · simp only [InstrRuntimeOpProp]
                                            · rcases hi with rfl | rfl <;> simp only [InstrRuntimeOpProp]
                                          · intro i hi
                                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                                            rcases hi with rfl | rfl
                                            · cases Fir.Wasm.caseDiscriminatorMode context cs.discr <;> simp only [Fir.Wasm.caseTagEq, InstrRuntimeOpProp]
                                            · simp only [InstrRuntimeOpProp]; exact ⟨hThen, hElse⟩
                        · cases hC
              exact hChain cs.alts.toList instrs (fun _ h => h) hComp
  | «return» fv =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.bindCont, ExceptT.mk,
        Fir.Wasm.liftCompileResult, Pure.pure, ExceptT.pure] at hComp
      cases hL : Fir.Wasm.getLocal context fv with
      | error _ => simp only [hL] at hComp; cases hComp
      | ok p =>
          simp only [hL] at hComp
          cases hComp
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact getLocal_declRefOp hL
          · simp only [InstrRuntimeOpProp]
  | unreach _ =>
      simp only [Pure.pure, ExceptT.pure, ExceptT.mk] at hComp
      cases hComp
      intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp only [InstrRuntimeOpProp]
  | oset fv idx arg cont =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.bindCont, ExceptT.mk,
        Fir.Wasm.liftCompileResult, Pure.pure, ExceptT.pure] at hComp
      cases hL : Fir.Wasm.getLocal context fv with
      | error _ => simp only [hL] at hComp; cases hComp
      | ok p =>
          simp only [hL] at hComp
          cases hA : Fir.Wasm.compileArg context arg with
          | error _ => simp only [hA] at hComp; cases hComp
          | ok q =>
              simp only [hA] at hComp
              cases hR : Fir.Wasm.compileCodeCore context cont with
              | none => simp only [hR] at hComp; cases hComp
              | some r =>
                  cases r with
                  | error _ => simp only [hR] at hComp; cases hComp
                  | ok restCode =>
                      simp only [hR] at hComp
                      cases hComp
                      have hRest := compileCodeCore_declRefOp cont hCands hR
                      intro i hi
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with ((rfl | hq) | rfl) | hr
                      · exact getLocal_declRefOp hL
                      · exact compileArg_declRefOp hA i hq
                      · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
                      · exact hRest i hr
  | uset fv idx ffv cont =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.bindCont, ExceptT.mk,
        Fir.Wasm.liftCompileResult, Pure.pure, ExceptT.pure] at hComp
      cases hL1 : Fir.Wasm.getLocal context fv with
      | error _ => simp only [hL1] at hComp; cases hComp
      | ok p1 =>
          simp only [hL1] at hComp
          cases hL2 : Fir.Wasm.getLocal context ffv with
          | error _ => simp only [hL2] at hComp; cases hComp
          | ok p2 =>
              simp only [hL2] at hComp
              cases hR : Fir.Wasm.compileCodeCore context cont with
              | none => simp only [hR] at hComp; cases hComp
              | some r =>
                  cases r with
                  | error _ => simp only [hR] at hComp; cases hComp
                  | ok restCode =>
                      simp only [hR] at hComp
                      cases hComp
                      apply instrRuntimeOpProp_append _ (compileCodeCore_declRefOp cont hCands hR)
                      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with rfl | rfl | rfl
                      · exact getLocal_declRefOp hL1
                      · exact getLocal_declRefOp hL2
                      · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
  | sset fv w off ffv _ cont =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.bindCont, ExceptT.mk,
        Fir.Wasm.liftCompileResult, Pure.pure, ExceptT.pure] at hComp
      cases hL1 : Fir.Wasm.getLocal context fv with
      | error _ => simp only [hL1] at hComp; cases hComp
      | ok p1 =>
          simp only [hL1] at hComp
          cases hL2 : Fir.Wasm.getLocal context ffv with
          | error _ => simp only [hL2] at hComp; cases hComp
          | ok p2 =>
              simp only [hL2] at hComp
              cases hR : Fir.Wasm.compileCodeCore context cont with
              | none => simp only [hR] at hComp; cases hComp
              | some r =>
                  cases r with
                  | error _ => simp only [hR] at hComp; cases hComp
                  | ok restCode =>
                      simp only [hR] at hComp
                      cases hComp
                      apply instrRuntimeOpProp_append _ (compileCodeCore_declRefOp cont hCands hR)
                      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with rfl | rfl | rfl
                      · exact getLocal_declRefOp hL1
                      · exact getLocal_declRefOp hL2
                      · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
  | setTag fv tag cont =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.bindCont, ExceptT.mk,
        Fir.Wasm.liftCompileResult, Pure.pure, ExceptT.pure] at hComp
      cases hL : Fir.Wasm.getLocal context fv with
      | error _ => simp only [hL] at hComp; cases hComp
      | ok p =>
          simp only [hL] at hComp
          cases hR : Fir.Wasm.compileCodeCore context cont with
          | none => simp only [hR] at hComp; cases hComp
          | some r =>
              cases r with
              | error _ => simp only [hR] at hComp; cases hComp
              | ok restCode =>
                  simp only [hR] at hComp
                  cases hComp
                  apply instrRuntimeOpProp_append _ (compileCodeCore_declRefOp cont hCands hR)
                  intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with rfl | rfl
                  · exact getLocal_declRefOp hL
                  · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
  | inc fv amount chk pers cont =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.bindCont, ExceptT.mk,
        Fir.Wasm.liftCompileResult, Pure.pure, ExceptT.pure] at hComp
      cases hR : Fir.Wasm.compileCodeCore context cont with
      | none => simp only [hR] at hComp; cases hComp
      | some r =>
          cases r with
          | error _ => simp only [hR] at hComp; cases hComp
          | ok restCode =>
              simp only [hR] at hComp
              split at hComp
              · cases hComp
                exact compileCodeCore_declRefOp cont hCands hR
              · cases hL : Fir.Wasm.getLocal context fv with
                | error _ => simp only [hL] at hComp; cases hComp
                | ok p =>
                    simp only [hL] at hComp
                    cases hComp
                    apply instrRuntimeOpProp_append _ (compileCodeCore_declRefOp cont hCands hR)
                    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                    rcases hi with rfl | rfl
                    · exact getLocal_declRefOp hL
                    · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
  | dec fv amount chk pers objF cont =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.bindCont, ExceptT.mk,
        Fir.Wasm.liftCompileResult, Pure.pure, ExceptT.pure] at hComp
      cases hR : Fir.Wasm.compileCodeCore context cont with
      | none => simp only [hR] at hComp; cases hComp
      | some r =>
          cases r with
          | error _ => simp only [hR] at hComp; cases hComp
          | ok restCode =>
              simp only [hR] at hComp
              split at hComp
              · cases hComp
                exact compileCodeCore_declRefOp cont hCands hR
              · cases hL : Fir.Wasm.getLocal context fv with
                | error _ => simp only [hL] at hComp; cases hComp
                | ok p =>
                    simp only [hL] at hComp
                    cases hComp
                    apply instrRuntimeOpProp_append _ (compileCodeCore_declRefOp cont hCands hR)
                    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                    rcases hi with rfl | rfl
                    · exact getLocal_declRefOp hL
                    · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
  | del fv cont =>
      simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.bindCont, ExceptT.mk,
        Fir.Wasm.liftCompileResult, Pure.pure, ExceptT.pure] at hComp
      cases hL : Fir.Wasm.getLocal context fv with
      | error _ => simp only [hL] at hComp; cases hComp
      | ok p =>
          simp only [hL] at hComp
          cases hR : Fir.Wasm.compileCodeCore context cont with
          | none => simp only [hR] at hComp; cases hComp
          | some r =>
              cases r with
              | error _ => simp only [hR] at hComp; cases hComp
              | ok restCode =>
                  simp only [hR] at hComp
                  cases hComp
                  apply instrRuntimeOpProp_append _ (compileCodeCore_declRefOp cont hCands hR)
                  intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with rfl | rfl
                  · exact getLocal_declRefOp hL
                  · simp only [InstrRuntimeOpProp, DeclRefOp, runtimeOpRefName?]; intro _ hn; cases hn
termination_by sizeOf code

private theorem array_filterMapM_except_inv {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : Array α} {ys : Array β}
    (h : xs.filterMapM f = .ok ys) :
    (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok (some y)) ∧
    (∀ x ∈ xs, ∃ opt, f x = .ok opt ∧ ∀ y, opt = some y → y ∈ ys) := by
  have go : ∀ (ls : List α) (acc : Array β) (out : Array β),
      (∀ y ∈ acc, ∃ x ∈ xs, f x = .ok (some y)) →
      (∀ x ∈ ls, x ∈ xs) →
      ls.foldlM (m := Except ε) (fun acc a => do
        match ← f a with
        | some b => pure (acc.push b)
        | none => pure acc) acc = .ok out →
      (∀ y ∈ out, ∃ x ∈ xs, f x = .ok (some y)) ∧
      (∀ y ∈ acc, y ∈ out) ∧
      (∀ x ∈ ls, ∃ opt, f x = .ok opt ∧ ∀ y, opt = some y → y ∈ out) := by
    intro ls
    induction ls with
    | nil =>
        intro acc out hAcc _ hF
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
        subst hF
        exact ⟨hAcc, fun _ h => h, fun _ hx => by cases hx⟩
    | cons a rest ih =>
        intro acc out hAcc hSub hF
        simp only [List.foldlM_cons, Bind.bind, Except.bind, pure, Except.pure] at hF
        cases hfa : f a with
        | error _ => simp [hfa] at hF
        | ok opt =>
            simp only [hfa] at hF
            cases opt with
            | none =>
                have ⟨h1, h2, h3⟩ := ih acc out hAcc (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) hF
                refine ⟨h1, h2, fun x hx => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨none, hfa, fun _ h => by cases h⟩
                · exact h3 x hx
            | some b =>
                have hAcc' : ∀ y ∈ acc.push b, ∃ x ∈ xs, f x = .ok (some y) := by
                  intro y hy
                  simp only [Array.mem_push] at hy
                  rcases hy with hOld | rfl
                  · exact hAcc y hOld
                  · exact ⟨a, hSub a List.mem_cons_self, hfa⟩
                have ⟨h1, h2, h3⟩ := ih (acc.push b) out hAcc'
                  (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) hF
                refine ⟨h1, fun y hy => h2 y (Array.mem_push.mpr (Or.inl hy)), fun x hx => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨some b, hfa, fun y hy => by cases hy; exact h2 b (Array.mem_push.mpr (Or.inr rfl))⟩
                · exact h3 x hx
  unfold Array.filterMapM at h
  rw [← Array.foldlM_toList] at h
  have ⟨h1, _, h3⟩ := go xs.toList #[] ys (fun _ h => by simp at h)
    (fun x hx => Array.mem_toList_iff.mp hx) h
  exact ⟨h1, fun x hx => h3 x (Array.mem_toList_iff.mpr hx)⟩

/-- **Part 3A (`PrepareSafe` holds automatically for `lower` on `binaryBackend.Supported`):**
Every program whose `.extern` declarations are resident-implemented (`residentExtern d = true`)
lowers to a `PrepareSafe` module — with zero additional side conditions. -/
theorem prepareSafe_of_lower_binarySupported
    {program : ImpureProgram} {raw : Fir.Wasm.Module}
    (hResExt : ∀ d ∈ program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hLow : Fir.Wasm.lower program = .ok raw) :
    PrepareSafe raw := by
  obtain ⟨fns, extImps, hFns, hExt, _, _, rfl⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
  dsimp only [Option.map, Option.getD, Fir.Wasm.loweredModule] at hFns hExt ⊢
  have ⟨hFnBack, hFnFwd⟩ := array_filterMapM_except_inv hFns
  have ⟨hExtBack, _⟩ := array_filterMapM_except_inv hExt
  -- Every declaration name in `program.decls` is either a defined function or not escaped.
  have hDeclSafe : ∀ d ∈ program.decls,
      d.name ∈ (fns ++ Fir.Wasm.applyFunctions program program.decls fns).map (·.name) ∨
        isEscapedBinaryName d.name = false := by
    intro d hd
    cases hVal : d.value with
    | extern attr =>
        right
        have hRE := hResExt d hd attr hVal
        unfold Fir.Compiler.Contract.residentExtern at hRE
        cases hEI : Fir.Wasm.externalImport d with
        | error _ => simp [hEI] at hRE
        | ok imp =>
            simp only [hEI] at hRE
            exact residentImplements_not_escaped hRE
    | code code =>
        left
        obtain ⟨opt, hLD, hEmit⟩ := hFnFwd d hd
        unfold Fir.Wasm.lowerDeclWithClosureCandidates at hLD
        simp only [hVal, Bind.bind, Except.bind, pure, Except.pure] at hLD
        cases h1 : Fir.Wasm.addDeclarationParams program d with
        | error _ => simp [h1] at hLD
        | ok p1 =>
            simp only [h1] at hLD
            cases h2 : Fir.Wasm.collectLocals [] code with
            | error _ => simp [h2] at hLD
            | ok p2 =>
                simp only [h2] at hLD
                cases h3 : Fir.Wasm.refineNamedCallLocalKinds program p2 code with
                | error _ => simp [h3] at hLD
                | ok p3 =>
                    simp only [h3] at hLD
                    split at hLD; · cases hLD
                    cases h5 : Fir.Wasm.effectiveDeclarationResultKind? d with
                    | some kind =>
                        simp only [h5, Except.ok.injEq] at hLD
                        exact Array.mem_map.mpr ⟨_, Array.mem_append.mpr (Or.inl (hEmit _ hLD.symm)), rfl⟩
                    | none =>
                        simp only [h5] at hLD
                        cases h6 : Fir.Wasm.resultKinds d.type with
                        | error _ => simp only [h6] at hLD; cases hLD
                        | ok res =>
                            simp only [h6, Except.ok.injEq] at hLD
                            exact Array.mem_map.mpr ⟨_, Array.mem_append.mpr (Or.inl (hEmit _ hLD.symm)), rfl⟩
  -- Every runtime operation collected from `fns ++ applied` only names declarations in `program.decls`.
  have hAllFnsRef : ∀ fn ∈ fns ++ Fir.Wasm.applyFunctions program program.decls fns,
      ∀ i ∈ fn.body, InstrRuntimeOpProp (DeclRefOp program) i := by
    intro fn hFn
    rcases Array.mem_append.mp hFn with hDeclFn | hAppFn
    · obtain ⟨d, _, hLD⟩ := hFnBack fn hDeclFn
      unfold Fir.Wasm.lowerDeclWithClosureCandidates at hLD
      cases hVal : d.value with
      | extern _ => simp [hVal, pure, Except.pure] at hLD
      | code code =>
          simp only [hVal, Bind.bind, Except.bind, pure, Except.pure] at hLD
          cases h1 : Fir.Wasm.addDeclarationParams program d with
          | error _ => simp [h1] at hLD
          | ok p1 =>
              simp only [h1] at hLD
              cases h2 : Fir.Wasm.collectLocals [] code with
              | error _ => simp [h2] at hLD
              | ok p2 =>
                  simp only [h2] at hLD
                  cases h3 : Fir.Wasm.refineNamedCallLocalKinds program p2 code with
                  | error _ => simp [h3] at hLD
                  | ok p3 =>
                      simp only [h3] at hLD
                      cases h4 : Fir.Wasm.compileCode
                          { program
                            localKinds := p1.reverse ++ p3.reverse
                            cachedDeclarations := Fir.Wasm.cachedDeclarationNames program
                            closureCandidates? := none } code with
                      | error _ => simp [h4] at hLD
                      | ok body =>
                          simp only [h4] at hLD
                          cases h5 : Fir.Wasm.effectiveDeclarationResultKind? d with
                          | some kind =>
                              simp only [h5, Except.ok.injEq, Option.some.injEq] at hLD
                              subst hLD
                              exact compileCodeCore_declRefOp code rfl
                                (Fir.Wasm.finishCompileResult_eq_ok_iff.mp h4)
                          | none =>
                              simp only [h5] at hLD
                              cases h6 : Fir.Wasm.resultKinds d.type with
                              | error _ => simp only [h6] at hLD; cases hLD
                              | ok res =>
                                  simp only [h6, Except.ok.injEq, Option.some.injEq] at hLD
                                  subst hLD
                                  exact compileCodeCore_declRefOp code rfl
                                    (Fir.Wasm.finishCompileResult_eq_ok_iff.mp h4)
    · obtain ⟨n, rfl⟩ := Fir.Wasm.mem_applyFunctions hAppFn
      exact applyFunction_declRefOp
  have hAllOpsRef := collectRuntimeOps_all_of_instrs hAllFnsRef
  refine {
    externalSafe := ?_
    closureDispatchSafe := ?_
    runtimeOpSafe := ?_
    memoryExportSafe := ?_
  }
  · intro imp hImp name hDecl
    simp only [Array.mem_append] at hImp
    rcases hImp with hRun | hE
    · rw [Array.mem_iff_getElem] at hRun
      obtain ⟨i, hi, hAt⟩ := hRun
      simp only [Array.size_mapIdx, Array.getElem_mapIdx] at hi hAt
      rw [← hAt] at hDecl
      simp [Fir.Wasm.runtimeImport, Import.declaration?] at hDecl
    · obtain ⟨d, hd, hMatch⟩ := hExtBack imp hE
      unfold Fir.Wasm.externalDeclarationRow at hMatch
      cases hVal : d.value with
      | code _ => simp [hVal, pure, Except.pure] at hMatch
      | extern attr =>
          simp only [hVal, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hMatch
          cases hEI : Fir.Wasm.externalImport d with
          | error _ => simp [hEI] at hMatch
          | ok imp' =>
              simp only [hEI, Except.ok.injEq, Option.some.injEq] at hMatch
              subst hMatch
              have hNameEq : d.name = name := by
                unfold Fir.Wasm.externalImport at hEI
                simp only [Bind.bind, Except.bind, pure, Except.pure] at hEI
                split at hEI; · cases hEI
                simp only [Except.ok.injEq] at hEI
                subst hEI
                simp only [Import.declaration?, Option.some.injEq] at hDecl
                exact hDecl
              rw [← hNameEq]
              have hRE := hResExt d hd attr hVal
              unfold Fir.Compiler.Contract.residentExtern at hRE
              rw [hEI] at hRE
              exact residentImplements_not_escaped hRE
  · intro n hn
    obtain ⟨op, hOp, hCT⟩ := collectClosureDispatch_mem_inv hn
    have hRef : runtimeOpRefName? op = some n := by
      cases op <;> simp only [RuntimeOp.closureTarget?, runtimeOpRefName?] at hCT ⊢ <;>
        first | exact hCT | cases hCT
    rcases Fir.Wasm.mem_addDeclaredCacheOps_iff.mp hOp with hCol | ⟨_, _, _, _, _, _, _, rfl⟩
    · obtain ⟨d, hd, hName⟩ := hAllOpsRef op hCol n hRef
      rw [← hName]
      exact hDeclSafe d hd
    · simp [RuntimeOp.closureTarget?] at hCT
  · intro op hOp n hRef
    rcases Fir.Wasm.mem_addDeclaredCacheOps_iff.mp hOp with hCol | ⟨name, _, fn, kind, hFind, _, _, rfl⟩
    · obtain ⟨d, hd, hName⟩ := hAllOpsRef op hCol n hRef
      rw [← hName]
      exact hDeclSafe d hd
    · simp only [runtimeOpRefName?, Option.some.injEq] at hRef
      subst hRef
      exact Or.inl (Array.mem_map.mpr ⟨fn, Array.mem_append_left _ (Array.mem_of_find?_eq_some hFind),
        eq_of_beq (Array.find?_some (p := fun f : Fir.Wasm.Function => f.name == name) hFind)⟩)
  · intro mem hM; cases hM

/-- `PrepareSafe` is preserved by checked tail-call elimination
(`lowerWithTailCalls`). -/
theorem prepareSafe_of_lowerWithTailCalls_binarySupported
    {program : ImpureProgram} {lowered : Fir.Wasm.Module}
    (hResExt : ∀ d ∈ program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hTail : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered) :
    PrepareSafe lowered := by
  have ⟨raw, hLow, hImps, _, _, hOps, hFns⟩ :=
    Coverage.lowerWithTailCalls_preserves_module_tables hTail
  have hRawSafe := prepareSafe_of_lower_binarySupported hResExt hLow
  -- Also extract `closureDispatch` and `memory` preservation directly from `eliminateDirectSelfCalls`.
  have ⟨hCD, hMem, hRawMemNone⟩ :
      lowered.closureDispatch = raw.closureDispatch ∧ lowered.memory = raw.memory ∧ raw.memory = none := by
    have hNone : raw.memory = none := by
      obtain ⟨_, _, _, _, _, _, rfl⟩ := Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
      rfl
    unfold Fir.Compiler.Contract.lowerWithTailCalls at hTail
    simp only [hLow, Except.mapError, Bind.bind, Except.bind] at hTail
    cases hTC : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls raw true with
    | error _ => simp [hTC] at hTail
    | ok res =>
        simp only [hTC] at hTail
        cases hTail
        unfold Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls at hTC
        simp only [ite_true, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at hTC
        split at hTC
        · split at hTC
          · simp only [Except.ok.injEq] at hTC
            cases hTC
            exact ⟨rfl, rfl, hNone⟩
          · cases hTC
        · cases hTC
  have hFnNames : lowered.functions.map (·.name) = raw.functions.map (·.name) := by
    rw [hFns]
    apply Array.ext'
    simp only [Array.toList_map, List.map_map]
    congr 1
    funext fn
    exact (Coverage.tailCall_rewrite_preserves_shape fn).1
  refine {
    externalSafe := ?_
    closureDispatchSafe := ?_
    runtimeOpSafe := ?_
    memoryExportSafe := ?_
  }
  · intro imp hImp name hDecl
    exact hRawSafe.externalSafe imp (hImps ▸ hImp) name hDecl
  · intro name hName
    rw [hFnNames]
    exact hRawSafe.closureDispatchSafe name (hCD ▸ hName)
  · intro op hOp name hRef
    rw [hFnNames]
    exact hRawSafe.runtimeOpSafe op (hOps ▸ hOp) name hRef
  · intro mem hM
    rw [hMem, hRawMemNone] at hM; cases hM

private theorem routeOne_preserves_cd_and_memory {m m' : Fir.Wasm.Module} {name : Name}
    (h : ceRouteOne m name = .ok m') :
    m'.closureDispatch = m.closureDispatch ∧ m'.memory = m.memory := by
  unfold ceRouteOne at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  cases hS : m.initializers.findIdx? (· == name) with
  | none => simp only [hS, Except.ok.injEq] at h; cases h; exact ⟨rfl, rfl⟩
  | some slot =>
      simp only [hS] at h
      cases hI : m.functions.findIdx? (·.name == name) with
      | none => simp only [hI, Except.ok.injEq] at h; cases h; exact ⟨rfl, rfl⟩
      | some idx =>
          simp only [hI] at h
          split at h
          · split at h
            · split at h
              · split at h
                · simp only [Except.ok.injEq] at h; cases h; exact ⟨rfl, rfl⟩
                · simp only [Except.ok.injEq] at h; cases h; exact ⟨rfl, rfl⟩
              · simp only [Except.ok.injEq] at h; cases h; exact ⟨rfl, rfl⟩
            · cases h
          · cases h

/-- `PrepareSafe` is preserved by `CachedExport.route` (because routing never
changes `imports`, `runtimeOperations`, `closureDispatch`, or `memory`, and
only appends evaluator functions without removing existing definitions). -/
theorem prepareSafe_of_routed {m routed : Fir.Wasm.Module} {entries : Array Name}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hSafe : PrepareSafe m)
    (hRoute : Fir.Wasm.Emit.CachedExport.route m entries = .ok routed) :
    PrepareSafe routed := by
  have hMeta := RoutedCoverage.route_preserves_metadata hRoute
  have hFnSub : ∀ n ∈ m.functions.map (·.name), n ∈ routed.functions.map (·.name) := by
    intro n hn
    obtain ⟨fn, hFn, rfl⟩ := Array.mem_map.mp hn
    obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp hFn
    obtain ⟨hIdx', hName, _, _⟩ := hMeta.2.2.2.2.2 idx hIdx
    refine Array.mem_map.mpr ⟨routed.functions[idx]'hIdx', Array.getElem_mem hIdx', ?_⟩
    rw [hName, hAt]
  have ⟨hCD, hMemEq⟩ : routed.closureDispatch = m.closureDispatch ∧ routed.memory = m.memory := by
    have go : ∀ (xs : List Name) (cur out : Fir.Wasm.Module),
        xs.foldlM ceRouteOne cur = .ok out →
        out.closureDispatch = cur.closureDispatch ∧ out.memory = cur.memory := by
      intro xs
      induction xs with
      | nil =>
          intro cur out hF
          simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
          cases hF; exact ⟨rfl, rfl⟩
      | cons x rest ih =>
          intro cur out hF
          simp only [List.foldlM_cons, Bind.bind, Except.bind] at hF
          cases h1 : ceRouteOne cur x with
          | error _ => simp [h1] at hF
          | ok mid =>
              simp only [h1] at hF
              have ⟨h1c, h1m⟩ := routeOne_preserves_cd_and_memory h1
              have ⟨h2c, h2m⟩ := ih mid out hF
              exact ⟨h2c.trans h1c, h2m.trans h1m⟩
    unfold Fir.Wasm.Emit.CachedExport.route at hRoute
    rw [← Array.foldlM_toList] at hRoute
    exact go entries.toList m routed hRoute
  have ⟨hShape, _, _⟩ := validateModule_parts hValid
  have hExpIn := exports_in_functions_of_validateModuleShape hShape
  refine {
    externalSafe := ?_
    closureDispatchSafe := ?_
    runtimeOpSafe := ?_
    memoryExportSafe := ?_
  }
  · intro imp hImp name hDecl
    exact hSafe.externalSafe imp (hMeta.1 ▸ hImp) name hDecl
  · intro name hName
    rcases hSafe.closureDispatchSafe name (hCD ▸ hName) with hDef | hPlain
    · exact Or.inl (hFnSub name hDef)
    · exact Or.inr hPlain
  · intro op hOp name hRef
    rcases hSafe.runtimeOpSafe op (hMeta.2.2.2.1 ▸ hOp) name hRef with hDef | hPlain
    · exact Or.inl (hFnSub name hDef)
    · exact Or.inr hPlain
  · intro mem hM en hEN e hE
    have heM : e ∈ m.exports := hMeta.2.1 ▸ hE
    have heDefM : e ∈ m.functions.map (·.name) := hExpIn e heM
    have heDefR : e ∈ routed.functions.map (·.name) := hFnSub e heDefM
    have hRefM : BinaryNames.reference m e = binaryName e := by
      unfold BinaryNames.reference
      have hIn : e ∈ m.functions.toList.map Function.name := by
        simpa [Array.toList_map] using Array.mem_toList_iff.mpr heDefM
      simp only [hIn, ↓reduceIte]
    have hRefR : BinaryNames.reference routed e = binaryName e := by
      unfold BinaryNames.reference
      have hIn : e ∈ routed.functions.toList.map Function.name := by
        simpa [Array.toList_map] using Array.mem_toList_iff.mpr heDefR
      simp only [hIn, ↓reduceIte]
    rw [hRefR, ← hRefM]
    exact hSafe.memoryExportSafe mem (hMemEq ▸ hM) en hEN e heM

/-- **Part 3B (Stage 3 Composition — Routed then Prepared):**
Unconditionally composes `RoutedCoverage.routed_entry_export_ready_of_accepted`
with `BinaryNames.prepare` and `Fir.Wasm.Emit.encode` for any `Accepted`,
`binaryBackend.Supported` module. -/
theorem routed_then_prepared_ok_of_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hEntry : entry ∈ entries) :
    ∃ raw lowered routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed ∧
      let prepared := BinaryNames.prepare routed
      Fir.Wasm.validateModule prepared = .ok () ∧
      (∀ e ∈ entries,
        binaryName e ∈ prepared.exports ∧
        ∃ fn ∈ prepared.functions, fn.name = binaryName e) ∧
      ∃ bytes, Fir.Wasm.Emit.encode prepared = .ok bytes ∧
        Fir.Wasm.Emit.encodeValidated prepared = .ok bytes := by
  obtain ⟨raw, lowered, routed, hLow, hTail, hRoute, hValR, _, _, _, hAllE⟩ :=
    RoutedCoverage.routed_entry_export_ready_of_accepted hAcc hSup hEntry
  have hValLow := Coverage.validateModule_of_lowerWithTailCalls_success hTail
  have hSafeLow := prepareSafe_of_lowerWithTailCalls_binarySupported hResExt hTail
  have hSafeR := prepareSafe_of_routed hValLow hSafeLow hRoute
  have hValP := prepare_preserves_validateModule hValR hSafeR
  have hEncP := encode_ok_of_validateModule hValP
  have ⟨hShapeR, _, _⟩ := validateModule_parts hValR
  have hExpInR := exports_in_functions_of_validateModuleShape hShapeR
  have hExpDefR : ∀ n ∈ routed.exports.toList, n ∈ routed.functions.toList.map Function.name := by
    intro n hn
    simpa [Array.toList_map] using Array.mem_toList_iff.mpr (hExpInR n (Array.mem_toList_iff.mp hn))
  have hExpP := BinaryNames.prepare_exports routed hExpDefR
  have hDefP := BinaryNames.prepare_definitions routed
  refine ⟨raw, lowered, routed, hLow, hTail, hRoute, hValP, ?_, hEncP⟩
  intro e he
  obtain ⟨heExp, fn, hFn, hFnName⟩ := hAllE e he
  constructor
  · apply Array.mem_toList_iff.mp
    rw [hExpP]
    exact List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr heExp, rfl⟩
  · have hIn : binaryName e ∈ (BinaryNames.prepare routed).functions.toList.map Function.name := by
      rw [hDefP]
      exact List.mem_map.mpr ⟨e, List.mem_map.mpr ⟨fn, Array.mem_toList_iff.mpr hFn, hFnName⟩, rfl⟩
    obtain ⟨fn', hFn', hName'⟩ := List.mem_map.mp hIn
    exact ⟨fn', Array.mem_toList_iff.mp hFn', hName'⟩

/-- **Part 3C (Stage 3 Composition — Exact `compileBinaryArtifact` Pre-Link Order):**
Follows the exact `compileBinaryArtifact` stage order
(`lowerWithTailCalls → BinaryNames.prepare → CachedExport.route (entries.map binaryName) → encode`):
unconditionally for every `Accepted`, `binaryBackend.Supported` module,
lowering, tail-call elimination, `BinaryNames.prepare`, `CachedExport.route` on
the wire-renamed `entries.map binaryName`, symbolic validation, and binary
encoding all succeed, with every requested `binaryName e` defined and exported
in `routed`. -/
theorem prepared_then_routed_ok_of_validated
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true) :
    ∃ raw lowered routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      let prepared := BinaryNames.prepare lowered
      Fir.Wasm.validateModule prepared = .ok () ∧
      AllInitializersHaveCacheGuard prepared ∧
      Fir.Wasm.Emit.CachedExport.route prepared (entries.map binaryName) = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () ∧
      (∀ e ∈ entries,
        binaryName e ∈ routed.exports ∧
        ∃ fn ∈ routed.functions, fn.name = binaryName e) ∧
      ∃ bytes, Fir.Wasm.Emit.encode routed = .ok bytes ∧
        Fir.Wasm.Emit.encodeValidated routed = .ok bytes := by
  have hNames := Coverage.accepted_program_names_unique hAcc
  obtain ⟨raw, lowered, hLow, hValRaw, hTail, hValLow⟩ :=
    GeneralCoverage.lowerWithTailCalls_ok_of_validated hSup.1 hNames
  have hSafeLow := prepareSafe_of_lowerWithTailCalls_binarySupported hResExt hTail
  have ⟨raw', hLow', _, hTailExp, hTailInits, hTailOps, hTailFns⟩ :=
    Coverage.lowerWithTailCalls_preserves_module_tables hTail
  have hRawEq : raw' = raw := Except.ok.inj (hLow'.symm.trans hLow)
  subst raw'
  have hGuardRaw : AllInitializersHaveCacheGuard raw :=
    rcAllInitGuardOfLower hSup.1 hNames hLow hValRaw
  have hGuardLow : AllInitializersHaveCacheGuard lowered := by
    intro name hInit fn hFn hFnName
    rw [hTailFns] at hFn
    obtain ⟨rawFn, hRawFn, rfl⟩ := Array.mem_map.mp hFn
    have hShape := Coverage.tailCall_rewrite_preserves_shape rawFn
    obtain ⟨k, hRes, hOp⟩ := hGuardRaw name (hTailInits ▸ hInit) rawFn hRawFn (hShape.1.symm.trans hFnName)
    exact ⟨k, hShape.2.2.1.trans hRes, hTailOps.symm ▸ hOp⟩
  have hPrep := prepare_ok_of_routed hValLow hSafeLow hGuardLow
  obtain ⟨hValP, hGuardP, hExpP, hDefP, _⟩ := hPrep
  obtain ⟨routed, hRoute, hValR⟩ :=
    RoutedCoverage.route_ok_of_valid_and_guard (entries := entries.map binaryName) hValP hGuardP
  have hEncR := encode_ok_of_validateModule hValR
  have hRouteMeta := RoutedCoverage.route_preserves_metadata hRoute
  obtain ⟨declared, _, hRawFnsOk, _, _, _, hRawMod⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
  dsimp only [Option.map, Option.getD] at hRawFnsOk hRawMod
  have ⟨_, hFnFwd⟩ := array_filterMapM_except_inv hRawFnsOk
  refine ⟨raw, lowered, routed, hLow, hTail, hValP, hGuardP, hRoute, hValR, ?_, hEncR⟩
  intro e he
  obtain ⟨d, hdMem, hdName, code, hdVal⟩ := hSup.2.2 e he
  obtain ⟨opt, hLD, hEmit⟩ := hFnFwd d hdMem
  have hEInDeclared : e ∈ declared.map (·.name) := by
    unfold Fir.Wasm.lowerDeclWithClosureCandidates at hLD
    simp only [hdVal, Bind.bind, Except.bind, pure, Except.pure] at hLD
    cases h1 : Fir.Wasm.addDeclarationParams m.program d with
    | error _ => simp [h1] at hLD
    | ok p1 =>
        simp only [h1] at hLD
        cases h2 : Fir.Wasm.collectLocals [] code with
        | error _ => simp [h2] at hLD
        | ok p2 =>
            simp only [h2] at hLD
            cases h3 : Fir.Wasm.refineNamedCallLocalKinds m.program p2 code with
            | error _ => simp [h3] at hLD
            | ok p3 =>
                simp only [h3] at hLD
                split at hLD; · cases hLD
                cases h5 : Fir.Wasm.effectiveDeclarationResultKind? d with
                | some kind =>
                    simp only [h5, Except.ok.injEq] at hLD
                    exact Array.mem_map.mpr ⟨_, hEmit _ hLD.symm, hdName⟩
                | none =>
                    simp only [h5] at hLD
                    cases h6 : Fir.Wasm.resultKinds d.type with
                    | error _ => simp only [h6] at hLD; cases hLD
                    | ok res =>
                        simp only [h6, Except.ok.injEq] at hLD
                        exact Array.mem_map.mpr ⟨_, hEmit _ hLD.symm, hdName⟩
  have hEInRawFns : e ∈ raw.functions.map (·.name) := by
    rw [hRawMod]
    simp only [Fir.Wasm.loweredModule, Array.map_append, Array.mem_append]
    exact Or.inl hEInDeclared
  have hEInLowExp : e ∈ lowered.exports := by
    rw [hTailExp, hRawMod]
    exact hEInDeclared
  have hBEInPrepExp : binaryName e ∈ (BinaryNames.prepare lowered).exports := by
    apply Array.mem_toList_iff.mp
    rw [hExpP]
    exact List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr hEInLowExp, rfl⟩
  have hBEInRoutedExp : binaryName e ∈ routed.exports := by
    rw [hRouteMeta.2.1]; exact hBEInPrepExp
  have hEInLowFns : e ∈ lowered.functions.toList.map Function.name := by
    obtain ⟨rawFn, hRFn, hRName⟩ := Array.mem_map.mp hEInRawFns
    rw [hTailFns]
    exact List.mem_map.mpr ⟨(Fir.Wasm.Emit.TailCall.rewriteFunction rawFn).1,
      Array.mem_toList_iff.mpr (Array.mem_map_of_mem hRFn),
      (Coverage.tailCall_rewrite_preserves_shape rawFn).1.trans hRName⟩
  have hBEInPrepFns : binaryName e ∈ (BinaryNames.prepare lowered).functions.toList.map Function.name := by
    rw [hDefP]
    exact List.mem_map.mpr ⟨e, hEInLowFns, rfl⟩
  obtain ⟨pFn, hPFn, hPName⟩ := List.mem_map.mp hBEInPrepFns
  obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hPFn)
  obtain ⟨hIdx', hRName, _, _⟩ := hRouteMeta.2.2.2.2.2 idx hIdx
  refine ⟨hBEInRoutedExp, routed.functions[idx]'hIdx', Array.getElem_mem hIdx', ?_⟩
  rw [hRName, hAt, hPName]

/-- **Part 3D (`compileBinaryArtifact` Post-Link Encoding & Size-Gate Theorem):**
Once `lowerWithTailCalls` and `ResidentPanicReport.link` produce a symbolically
validated closed module (`validateModule linked = .ok ()`, `linked.memory.isSome = true`,
`linked.runtimeOperations.isEmpty = true`, `linked.imports.all (·.operation?.isNone) = true`),
`compileBinaryArtifact` NEVER fails in the encoder — it either succeeds with a
`BinaryArtifact` carrying `linked` and `source` (with `bytes.size ≤ maxBinaryBytes`),
or returns the allowed `binaryTooLargeError` (`binaryBackend.tooLarge`). -/
theorem compileBinaryArtifact_of_linked_valid
    {program : ImpureProgram} {entries : Array Name}
    {source linked : Fir.Wasm.Module}
    {report : Fir.Wasm.Emit.ResidentPanicReport.Descriptor}
    (hTail : Fir.Compiler.Contract.lowerWithTailCalls program = .ok source)
    (hLink : Fir.Wasm.Emit.ResidentPanicReport.link
        { capacity := Fir.Compiler.Contract.floorReportBytes }
        (Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare source) (entries.map binaryName))
        (BinaryNames.prepare source) = .ok (linked, report))
    (hValid : Fir.Wasm.validateModule linked = .ok ())
    (hMem : linked.memory.isSome = true)
    (hOps : linked.runtimeOperations.isEmpty = true)
    (hImps : linked.imports.all (·.operation?.isNone) = true) :
    (∃ art : Fir.Compiler.Contract.BinaryArtifact,
      Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art ∧
      art.linked = linked ∧
      art.source = source ∧
      art.bytes.size ≤ Fir.Compiler.Contract.maxBinaryBytes) ∨
    ∃ n, Fir.Compiler.Contract.compileBinaryArtifact program entries =
      .error (Fir.Compiler.Contract.binaryTooLargeError n) := by
  obtain ⟨bytes, hEnc, _⟩ := encode_ok_of_validateModule hValid
  unfold Fir.Compiler.Contract.compileBinaryArtifact
  simp only [hTail, hLink, hMem, hOps, hImps, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, ↓reduceIte]
  split
  · rename_i e hErr
    rw [hEnc] at hErr; cases hErr
  · rename_i bs hOk
    by_cases hSize : bs.size ≤ Fir.Compiler.Contract.maxBinaryBytes
    · left
      exact ⟨⟨bs, linked, source, hOk⟩, by simp [hSize], rfl, rfl, hSize⟩
    · exact .inr ⟨bs.size, by simp [hSize]⟩

/-! Specializations to the current backend domain. -/

theorem prepared_then_routed_ok_of_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true) :
    ∃ raw lowered routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      let prepared := BinaryNames.prepare lowered
      Fir.Wasm.validateModule prepared = .ok () ∧
      AllInitializersHaveCacheGuard prepared ∧
      Fir.Wasm.Emit.CachedExport.route prepared (entries.map binaryName) = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () ∧
      (∀ e ∈ entries,
        binaryName e ∈ routed.exports ∧
        ∃ fn ∈ routed.functions, fn.name = binaryName e) ∧
      ∃ bytes, Fir.Wasm.Emit.encode routed = .ok bytes ∧
        Fir.Wasm.Emit.encodeValidated routed = .ok bytes :=
  prepared_then_routed_ok_of_validated hAcc (validatedEntries_of_supported hSup) hResExt

end Fir.Compiler.EncodeCoverage

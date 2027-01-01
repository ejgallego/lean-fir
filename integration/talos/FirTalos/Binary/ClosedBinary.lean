module

public import Fir.Wasm.ValidateLaws
public import FirTalos.ConcreteRuntimeAlignment
public import FirTalos.Binary.RoundTrip
import all Fir.Wasm.Emit.Binary
import all FirTalos.Binary.RoundTrip

/-! Lookup and instruction bounds for import-free binaries, with rules
for assembling and checking the encoded rows. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.BinaryRoundTrip.ClosedBinary

open Lean Fir.Wasm Fir.Wasm.Emit

/-- Pointwise checked code rows assemble to the output of the encoder. -/
theorem checkedRows {α β ε : Type} {fs : List α} {bs : List β} {encode : α → Except ε β}
    (rows : List.Forall₂ (fun f b => encode f = .ok b) fs bs) : fs.mapM encode = .ok bs := by
  induction rows with
  | nil => rfl
  | cons checked _ ih => simp only [List.mapM_cons, checked, ih, Bind.bind, Except.bind, pure, Except.pure]

open Fir.Wasm.Emit (Context)

open private insertCallTarget from Fir.Wasm.Emit.Binary
open Fir.Wasm.Emit (findLabelIndex?)
open Fir.Wasm.Emit (EncodeIndex EncodeIndex.callTargets EncodeIndex.functionTargets Context
  Context.module Context.function Context.labels Context.index Context.localIndices
  buildLocalIndex buildEncodeIndex)
open private findLabelIndex_eq from FirTalos.Binary.RoundTrip
open FirTalos.Binary.BinaryRoundTrip (IndexAgreement IndexAgreement.mk InstructionFits FitsIndex
  pushLabel encoderFunctionFlow)
open FirTalos.Binary.BinaryRoundTrip (signatures globalRows memoryExportName)
open FirTalos.Binary.BinaryRoundTrip (functionEncodeContext InstructionsFit)

private def keepIndex {κ : Type} [BEq κ] [Hashable κ] (m : Std.HashMap κ Nat) (k : κ) (n : Nat) :=
  if m.contains k then m else m.insert k n

private def numberKeys {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ) :
    List α → Nat → Std.HashMap κ Nat → Std.HashMap κ Nat
  | [], _, table => table
  | x :: xs, n, table => numberKeys key xs (n + 1) (keepIndex table (key x) n)

private theorem keepIndex_get {κ : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]
    (m : Std.HashMap κ Nat) (key q : κ) (n : Nat) :
    (keepIndex m key n).get? q = (m.get? q <|> (if key == q then some n else none)) := by
  by_cases same : key = q
  · subst q
    have eq : m.contains key = (m.get? key).isSome := Std.HashMap.contains_eq_isSome_getElem?
    unfold keepIndex
    rw [eq]
    cases h : m.get? key <;> simp; exact h
  · by_cases present : m.contains key <;> simp [keepIndex, present, same, Std.HashMap.getElem?_insert]

private theorem numberKeys_get {α κ : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]
    (key : α → κ) (xs : List α) (n : Nat) (m : Std.HashMap κ Nat) (q : κ) :
    (numberKeys key xs n m).get? q =
      (m.get? q <|> (xs.findIdx? (fun x => key x == q)).map (n + ·)) := by
  induction xs generalizing n m with
  | nil => simp [numberKeys]
  | cons x xs ih =>
    rw [numberKeys, ih, keepIndex_get, List.findIdx?_cons]
    cases m.get? q <;> cases key x == q <;> cases xs.findIdx? (fun x => key x == q) <;>
      simp [Nat.add_comm, Nat.add_left_comm]

theorem localLookup (fn : Fir.Wasm.Function) (id : FVarId) :
    (buildLocalIndex fn).get? id.name = FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) id := by
  let key := fun p : FVarId × AbiKind => p.1.name
  have fold (xs : List (FVarId × AbiKind)) (m : Std.HashMap Name Nat) (n : Nat) :
      (xs.foldl (fun (t, i) x => (keepIndex t (key x) i, i+1)) (m,n)).1 =
        numberKeys key xs n m := by
    induction xs generalizing m n with
    | nil => rfl
    | cons x xs ih => exact ih _ _
  have search (xs : List (FVarId × AbiKind)) :
      xs.findIdx? (fun x => key x == id.name) = FirTalos.findFVar? xs id := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.findIdx?_cons, FirTalos.findFVar?, key, ih]
  simp only [buildLocalIndex, ← Array.foldl_toList]
  change (((fn.params ++ fn.locals).toList.foldl (fun (t, i) x => (keepIndex t (key x) i, i+1)) (Std.HashMap.emptyWithCapacity _,0)).1).get? _ = _
  rw [fold, numberKeys_get]
  simp [search]

private def declarationKey (f : Fir.Wasm.Function) : CallTarget := .declaration f.name

private theorem namedTables (m : Fir.Wasm.Module) (closed : m.imports = #[])
    (distinct : (m.functions.toList.map Fir.Wasm.Function.name).Nodup) :
    EncodeIndex.callTargets (buildEncodeIndex m) = numberKeys declarationKey m.functions.toList 0 ∅ ∧
    EncodeIndex.functionTargets (buildEncodeIndex m) = numberKeys Fir.Wasm.Function.name m.functions.toList 0 ∅ := by
  let step := fun (acc : Std.HashMap CallTarget Nat × Std.HashMap Name Nat) (f : Fir.Wasm.Function) =>
    (keepIndex acc.1 (declarationKey f) acc.2.size, keepIndex acc.2 f.name acc.2.size)
  have fold (xs : List Fir.Wasm.Function) (calls : Std.HashMap CallTarget Nat) (names : Std.HashMap Name Nat)
      (nd : (xs.map Fir.Wasm.Function.name).Nodup) (fresh : ∀ f ∈ xs, names.contains f.name = false) :
      xs.foldl step (calls, names) = (numberKeys declarationKey xs names.size calls,
        numberKeys Fir.Wasm.Function.name xs names.size names) := by
    induction xs generalizing calls names with
    | nil => rfl
    | cons f xs ih =>
      have absent := fresh f (by simp)
      have hd := (List.nodup_cons.mp nd).1
      have tail := (List.nodup_cons.mp nd).2
      have notMem : f.name ∉ names := Std.HashMap.contains_eq_false_iff_not_mem.mp absent
      have size : (keepIndex names f.name names.size).size = names.size + 1 := by
        simp [keepIndex, absent, Std.HashMap.size_insert, notMem]
      rw [List.foldl_cons, numberKeys, numberKeys]
      dsimp only [step]
      rw [ih _ _ tail, size]
      intro x hx
      have ne : f.name ≠ x.name := fun eq => hd (eq ▸ List.mem_map_of_mem hx)
      simp [keepIndex, absent, Std.HashMap.contains_insert, ne, fresh x (by simp [hx])]
  have eq := fold m.functions.toList ∅ ∅ distinct (by simp)
  simp only [Std.HashMap.size_empty] at eq
  unfold buildEncodeIndex
  rw [closed]
  simp only [Array.size_empty, Nat.zero_add, ← Array.foldl_toList]
  change (m.functions.toList.foldl step (∅,∅)).1 = _ ∧ (m.functions.toList.foldl step (∅,∅)).2 = _
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem closedLookups (m : Fir.Wasm.Module) (closed : m.imports = #[])
    (distinct : (m.functions.toList.map Fir.Wasm.Function.name).Nodup) :
    (∀ t, (EncodeIndex.callTargets (buildEncodeIndex m)).get? t = FirTalos.callIndex? m t) ∧
    ∀ n, (EncodeIndex.functionTargets (buildEncodeIndex m)).get? n = m.functions.findIdx? (·.name == n) := by
  obtain ⟨c, f⟩ := namedTables m closed distinct
  have arr {α : Type} (a : Array α) (p : α → Bool) : a.toList.findIdx? p = a.findIdx? p := by
    cases a; simp
  constructor
  · intro t
    rw [c, numberKeys_get]
    cases t with
    | runtime op =>
      have none : m.functions.toList.findIdx? (fun f => declarationKey f == .runtime op) = none := by
        apply List.findIdx?_eq_none_iff.mpr
        intro _ _
        rfl
      simp [none, FirTalos.callIndex?, FirTalos.findImportTarget?, closed]
    | declaration name =>
      have empty : (∅ : Std.HashMap CallTarget Nat).get? (.declaration name) = none :=
        Std.HashMap.getElem?_empty
      have pred : (fun fn => declarationKey fn == .declaration name) =
          (fun fn : Fir.Wasm.Function => fn.name == name) := rfl
      rw [empty, pred, arr]
      simp [FirTalos.callIndex?, FirTalos.findImportTarget?,
        FirTalos.findFunctionTarget?, closed]
  · intro n
    rw [f, numberKeys_get, arr]
    simp

mutual

/-- Only free natural indices and the control-stack depth need inspection.
Local and function indices are bounded by their declaration tables. -/
def controlFits (depth : Nat) : Fir.Wasm.Instruction → Bool
  | .globalGet i _ | .globalSet i _ => decide (i < 2 ^ 32)
  | .br _ => decide (depth < 2 ^ 32)
  | .block _ body | .loop _ body => controlsFit (depth + 1) body
  | .ifElse t e => controlsFit (depth + 1) t && controlsFit (depth + 1) e
  | _ => true
termination_by i => sizeOf i

def controlsFit (depth : Nat) : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => controlFits depth i && controlsFit depth is
termination_by is => sizeOf is

end

private theorem labelBound (labels : List (Option FVarId)) (id : FVarId) (i : Nat)
    (found : findLabelIndex? labels id = some i) : i < labels.length := by
  induction labels generalizing i with
  | nil => cases found
  | cons l ls ih =>
    cases l with
    | none =>
      simp only [findLabelIndex?] at found
      cases h : findLabelIndex? ls id <;> simp [h] at found
      subst i
      exact Nat.succ_lt_succ (ih _ h)
    | some k =>
      simp only [findLabelIndex?] at found
      split at found
      · simp at found; simp; omega
      · cases h : findLabelIndex? ls id <;> simp [h] at found
        subst i
        exact Nat.succ_lt_succ (ih _ h)

mutual

private theorem instructionFit_of_control (ctx : Fir.Wasm.Emit.Context) (i : Fir.Wasm.Instruction)
    (loc : ∀ id : FVarId, FitsIndex ((Context.localIndices ctx).get? id.name))
    (call : ∀ t, FitsIndex ((EncodeIndex.callTargets (Context.index ctx)).get? t))
    (safe : controlFits (Context.labels ctx).length i) : InstructionFits ctx i := by
  cases i with
  | block l xs | loop l xs =>
    rw [InstructionFits.eq_def]
    exact instructionsFit_of_control (pushLabel ctx (some l)) xs loc call
      (by rw [controlFits.eq_def] at safe; exact safe)
  | ifElse t e =>
    rw [InstructionFits.eq_def]
    rw [controlFits.eq_def] at safe
    obtain ⟨ht, he⟩ := Bool.and_eq_true_iff.mp safe
    exact ⟨instructionsFit_of_control (pushLabel ctx none) t loc call ht,
      instructionsFit_of_control (pushLabel ctx none) e loc call he⟩
  | br l =>
    rw [InstructionFits.eq_def]
    intro n h
    exact Nat.lt_trans (labelBound _ _ _ h) (by simpa only [controlFits.eq_def, decide_eq_true_eq] using safe)
  | _ =>
    rw [InstructionFits.eq_def]
    first | exact loc _ | exact call _ | trivial | simpa only [controlFits.eq_def, decide_eq_true_eq] using safe
termination_by sizeOf i

private theorem instructionsFit_of_control (ctx : Fir.Wasm.Emit.Context) (is : List Fir.Wasm.Instruction)
    (loc : ∀ id : FVarId, FitsIndex ((Context.localIndices ctx).get? id.name))
    (call : ∀ t, FitsIndex ((EncodeIndex.callTargets (Context.index ctx)).get? t))
    (safe : controlsFit (Context.labels ctx).length is) : InstructionsFit ctx is := by
  cases is with
  | nil => rw [InstructionsFit.eq_def]; trivial
  | cons i is =>
    rw [InstructionsFit.eq_def]
    rw [controlsFit.eq_def] at safe
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp safe
    exact ⟨instructionFit_of_control ctx i loc call head, instructionsFit_of_control ctx is loc call tail⟩
termination_by sizeOf is

end

private theorem localBound (xs : List (FVarId × AbiKind)) (id : FVarId) (i : Nat)
    (found : FirTalos.findFVar? xs id = some i) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases found
  | cons x xs ih =>
    simp only [FirTalos.findFVar?] at found
    split at found
    · simp at found; simp; omega
    · cases h : FirTalos.findFVar? xs id <;> simp [h] at found
      subst i
      exact Nat.succ_lt_succ (ih _ h)

theorem closedFit (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function) (closed : m.imports = #[])
    (loc : fn.params.size + fn.locals.size < 2 ^ 32) (count : m.functions.size < 2 ^ 32)
    (calls : ∀ t, (EncodeIndex.callTargets (buildEncodeIndex m)).get? t = FirTalos.callIndex? m t)
    (safe : controlsFit 0 fn.body) :
    InstructionsFit (functionEncodeContext m (buildEncodeIndex m) fn) fn.body := by
  apply instructionsFit_of_control (functionEncodeContext m (buildEncodeIndex m) fn) fn.body _ _ safe
  · intro id i found
    change (buildLocalIndex fn).get? id.name = some i at found
    rw [localLookup] at found
    exact Nat.lt_trans (localBound _ _ _ found) (by simpa using loc)
  · intro t i found
    change (EncodeIndex.callTargets (buildEncodeIndex m)).get? t = some i at found
    rw [calls] at found
    cases t with
    | runtime op => simp [FirTalos.callIndex?, FirTalos.findImportTarget?, closed] at found
    | declaration name =>
      simp [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?, closed] at found
      exact Nat.lt_trans (Array.findIdx?_eq_some_iff_findIdx_eq.mp found).1 count

end FirTalos.Binary.BinaryRoundTrip.ClosedBinary

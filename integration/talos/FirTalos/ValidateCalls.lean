module

public import Fir.Wasm.ValidateLaws
public import Fir.Wasm.RuntimeOpLaws
public import Batteries.Tactic.OpenPrivate
import all Fir.Wasm.Validate

/-!
# Agreement of the validator's call table and direct lookup

The indexed checker folds imports before definitions and keeps the first
entry for a name. This agrees with the direct signature lookup even if
the module contains duplicate names.
-/

@[expose] public section

set_option autoImplicit false

open Lean Fir.Wasm
open Fir.Wasm (insertDeclarationCall)

namespace FirTalos.ValidateLaws

private theorem foldl_runtimeCalls_contains
    (imps : List Fir.Wasm.Import) (s : Std.HashSet RuntimeOp) (op : RuntimeOp) :
    (imps.foldl (fun calls import_ =>
      match import_.operation? with
      | some operation => calls.insert operation
      | none => calls) s).contains op =
      (s.contains op || imps.any (fun imp => imp.key == ImportKey.runtime op)) := by
  induction imps generalizing s with
  | nil => simp
  | cons imp rest ih =>
      simp only [List.foldl_cons, List.any_cons]
      cases hKey : imp.key with
      | external n =>
          have hOp : imp.operation? = none := by simp [Fir.Wasm.Import.operation?, hKey]
          have hBeq : (ImportKey.external n == ImportKey.runtime op) = false := rfl
          simpa [hOp, hBeq] using ih s
      | runtime op' =>
          have hOp : imp.operation? = some op' := by simp [Fir.Wasm.Import.operation?, hKey]
          have hBeq : (ImportKey.runtime op' == ImportKey.runtime op) = (op' == op) := rfl
          rw [hOp, ih (s.insert op'), hBeq, Std.HashSet.contains_insert]
          cases op' == op <;> cases s.contains op <;> simp

private theorem foldl_importDecl_get?
    (imps : List Fir.Wasm.Import) (m : Std.HashMap Name Signature) (n : Name) :
    (imps.foldl (fun calls import_ =>
      match import_.declaration? with
      | some name => insertDeclarationCall calls name import_.signature
      | none => calls) m).get? n =
      (m.get? n <|> (imps.find? (fun imp => imp.declaration? == some n)).map (·.signature)) := by
  induction imps generalizing m with
  | nil => simp
  | cons imp rest ih =>
      simp only [List.foldl_cons, List.find?_cons]
      cases hDecl : imp.declaration? with
      | none =>
          have hBeq : ((none : Option Name) == some n) = false := rfl
          simpa [hDecl, hBeq] using ih m
      | some k =>
          have hBeq : ((some k : Option Name) == some n) = (k == n) := rfl
          rw [ih, hBeq]
          unfold insertDeclarationCall
          by_cases hMem : m.contains k = true
          · simp only [hMem, ↓reduceIte]
            by_cases hkn : k = n
            · subst hkn
              cases hGet : m[k]? with
              | none =>
                  have := Std.HashMap.contains_eq_isSome_getElem? (m := m) (a := k)
                  rw [hGet, hMem] at this; cases this
              | some v =>
                  simp [Std.HashMap.get?_eq_getElem?, hGet]
            · simp [beq_false_of_ne hkn]
          · simp only [hMem, Bool.false_eq_true, ↓reduceIte]
            by_cases hkn : k = n
            · subst hkn
              cases hGet : m[k]? with
              | some v =>
                  have := Std.HashMap.contains_eq_isSome_getElem? (m := m) (a := k)
                  rw [hGet] at this; exact absurd this hMem
              | none =>
                  simp [Std.HashMap.get?_eq_getElem?, hGet]
            · have hBeq' : (k == n) = false := beq_false_of_ne hkn
              simp [hBeq', Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]

theorem checkIndex_callSignature_eq (m : Fir.Wasm.Module) (tgt : CallTarget) :
    m.checkIndex.callSignature? tgt = m.callSignature? tgt := by
  cases tgt with
  | runtime op =>
      unfold Module.checkIndex CheckIndex.callSignature? Module.callSignature?
      dsimp only
      rw [← Array.foldl_toList]
      have hC := foldl_runtimeCalls_contains m.imports.toList
        (Std.HashSet.emptyWithCapacity m.runtimeOperations.size) op
      erw [hC]
      simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or]
      rw [← Array.any_toList]
  | declaration name =>
      unfold Module.checkIndex CheckIndex.callSignature? Module.callSignature?
      dsimp only
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      have hFuncs : ∀ (fs : List Fir.Wasm.Function) (acc : Std.HashMap Name Signature),
          (fs.foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature) acc).get? name =
            (acc.get? name <|> (fs.find? (·.name == name)).map (·.signature)) := by
        intro fs
        induction fs with
        | nil => intro acc; simp
        | cons f rest ih =>
            intro acc
            simp only [List.foldl_cons, List.find?_cons]
            rw [ih]
            unfold insertDeclarationCall
            by_cases hMem : acc.contains f.name = true
            · simp only [hMem, ↓reduceIte]
              by_cases hkn : f.name = name
              · subst hkn
                cases hGet : acc[f.name]? with
                | none =>
                    have := Std.HashMap.contains_eq_isSome_getElem? (m := acc) (a := f.name)
                    rw [hGet, hMem] at this; cases this
                | some v => simp [Std.HashMap.get?_eq_getElem?, hGet]
              · simp [beq_false_of_ne hkn]
            · simp only [hMem, Bool.false_eq_true, ↓reduceIte]
              by_cases hkn : f.name = name
              · subst hkn
                cases hGet : acc[f.name]? with
                | some v =>
                    have := Std.HashMap.contains_eq_isSome_getElem? (m := acc) (a := f.name)
                    rw [hGet] at this; exact absurd this hMem
                | none => simp [Std.HashMap.get?_eq_getElem?, hGet]
              · have hBeq : (f.name == name) = false := beq_false_of_ne hkn
                simp [hBeq, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      rw [hFuncs]
      have hImps := foldl_importDecl_get? m.imports.toList
        (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size)) name
      erw [hImps]
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_emptyWithCapacity]
      rw [← Array.find?_toList, ← Array.find?_toList]
      cases m.imports.toList.find? (fun imp => imp.declaration? == some name) <;> rfl

end FirTalos.ValidateLaws

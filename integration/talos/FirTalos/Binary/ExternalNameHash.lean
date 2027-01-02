module

public import FirTalos.Binary.ExternalNameGrowth
public import FirTalos.Binary.ExternalNameStrings
public import Fir.Wasm.Emit.ResidentHash
import all Fir.Wasm.Emit.ResidentHash

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open HelperExports (Post)
open Fir.Wasm.Emit.ResidentLinker (applyStep transform)
open private rewriteInstruction from Fir.Wasm.Emit.ResidentHash

private theorem hash_function_flat : ∀ f ∈ ResidentHash.functions, Flat f.name := by
  intro f member
  simp only [ResidentHash.functions, Array.mem_def, List.mem_cons, List.not_mem_nil] at member
  simp only [or_false] at member
  rcases member with h | h
  · subst f
    apply flat_of_helper
    change HelperExports.Helper (ResidentHash.externalName `String.hash)
    unfold HelperExports.Helper ResidentHash.externalName ResidentNumeric.externalName
    helper
  · subst f
    apply flat_of_helper
    change HelperExports.Helper (ResidentHash.externalName `mixHash)
    unfold HelperExports.Helper ResidentHash.externalName ResidentNumeric.externalName
    helper

private theorem hash_linked_growth (m : Module) (declarations : Array Name) :
    Growth m.functions
      ((m.functions.map fun function =>
        { function with body := function.body.map (rewriteInstruction declarations) }) ++
        ResidentHash.functions.filter fun function =>
          (declarations.map ResidentHash.externalName).contains function.name) := by
  apply Growth.append
  · exact (Growth.refl _).map _ (by intro; rfl)
  · intro function member
    exact hash_function_flat function (Array.mem_filter.mp member).1

private theorem mapError_success {ε δ α : Type} {x : Except ε α} {f : ε → δ}
    {out : α} (h : x.mapError f = .ok out) : x = .ok out := by
  cases x with
  | error e => simp at h
  | ok value => simpa using h

private theorem hash_internalizeAvailable_grows :
    Grows (ResidentHash.internalizeAvailable · false) := by
  intro m
  unfold ResidentHash.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  case refine_1.refine_1 => exact Growth.refl _
  case refine_1.refine_2.refine_1 =>
    rename_i memoryOk hasImports hasStringHash middle ensured loopResult loopEq
    have ensureOk : ResidentString.ensureHelpers m = .ok middle :=
      mapError_success ensured
    have prefixGrowth : Growth m.functions middle.functions :=
      StringHelpers.ensure_growth m #[] middle ensureOk
    exact prefixGrowth.trans (hash_linked_growth middle
      (ResidentHash.externalDeclarations.filter fun declaration =>
        m.imports.any fun imp => imp.declaration? == some declaration))
  case refine_1.refine_2.refine_2 =>
    rename_i memoryOk hasImports noStringHash loopResult loopEq
    exact hash_linked_growth m
      (ResidentHash.externalDeclarations.filter fun declaration =>
        m.imports.any fun imp => imp.declaration? == some declaration)

theorem hashAvailable : Grows (applyStep false .hashAvailable) := by
  intro m
  unfold applyStep
  exact HelperExports.transform_post (hash_internalizeAvailable_grows m)


end FirTalos.Binary.ExternalNames

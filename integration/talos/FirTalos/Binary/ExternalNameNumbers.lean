module

public import FirTalos.Binary.ExternalNameGrowth
public import FirTalos.Binary.LinkerClosureTables
public import FirTalos.Binary.ExternalNameCallSite
import all Fir.Wasm.Emit.ResidentNumeric
import all Fir.Wasm.Emit.ResidentBigNumeric

/-!
# Function names installed by numeric linker families

Numeric resident installers preserve caller names and append only flat helper
names, including private helpers that are not exports.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Helper Post)
open FirTalos.Linker (bind_ok)

private theorem function_names_flat {fs : Array Function}
    (all : ∀ f ∈ fs, Helper f.name) : ∀ f ∈ fs, Flat f.name := by
  intro f member
  exact flat_of_helper (all f member)

private theorem numeric_internal_helpers :
    ∀ f ∈ ResidentNumeric.internalFunctions, Helper f.name := by
  intro f member
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  have hi' : i < 16 := by simpa [ResidentNumeric.internalFunctions] using hi
  interval_cases i <;> helper

private theorem numeric_external_helpers :
    ∀ f ∈ ResidentNumeric.externalFunctions, Helper f.name := by
  intro f member
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  have hi' : i < 14 := by simpa [ResidentNumeric.externalFunctions] using hi
  interval_cases i <;> helper

private theorem numeric_internal_flat : ∀ f ∈ ResidentNumeric.internalFunctions, Flat f.name :=
  function_names_flat numeric_internal_helpers

private theorem numeric_external_flat : ∀ f ∈ ResidentNumeric.externalFunctions, Flat f.name :=
  function_names_flat numeric_external_helpers

private theorem bigNumeric_internal_helpers :
    ∀ f ∈ ResidentBigNumeric.internalFunctions, Helper f.name := by
  intro f member
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  have hi' : i < 24 := by
    simpa [ResidentBigNumeric.internalFunctions,
      ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions] using hi
  interval_cases i <;> helper

private theorem bigNumeric_external_helpers :
    ∀ f ∈ ResidentBigNumeric.externalFunctions, Helper f.name := by
  intro f member
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  have hi' : i < 14 := by simpa [ResidentBigNumeric.externalFunctions] using hi
  interval_cases i <;> helper

private theorem bigNumeric_internal_flat :
    ∀ f ∈ ResidentBigNumeric.internalFunctions, Flat f.name :=
  function_names_flat bigNumeric_internal_helpers

private theorem bigNumeric_external_flat :
    ∀ f ∈ ResidentBigNumeric.externalFunctions, Flat f.name :=
  function_names_flat bigNumeric_external_helpers

theorem numeric_available : Grows (ResidentNumeric.internalizeAvailable · false) := by
  intro m
  unfold ResidentNumeric.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  apply Growth.append
  · apply Growth.append
    · exact (Growth.refl _).map _ (by intro; rfl)
    · exact numeric_internal_flat
  · exact numeric_external_flat

section BigNumeric

open Fir.Wasm.Emit.ResidentBigNumeric (rewriteFunction)
open Fir.Wasm.Emit.ResidentBigNumeric (internalCallSiteRewrites)

set_option maxHeartbeats 2000000 in
theorem big_numeric : Grows (ResidentBigNumeric.internalize · false) := by
  intro m out run
  unfold ResidentBigNumeric.internalize at run
  simp only [Bool.false_eq_true, ite_false] at run
  cases alloc : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
      m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
  | false => simp [alloc, Bind.bind, Except.bind] at run
  | true =>
      cases memory : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [alloc, memory, Bind.bind, Except.bind] at run
      | true =>
          cases dec : m.functions.any (·.name == ResidentRelease.decrementOnceName) with
          | false =>
            simp only [alloc, memory, dec, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at run
            obtain ⟨_, _, bad⟩ := bind_ok run
            cases bad
          | true =>
          simp [alloc, memory, dec, Bind.bind, Except.bind] at run
          obtain ⟨_, first, rest⟩ := bind_ok run
          obtain ⟨_, second, rest⟩ := bind_ok rest
          obtain ⟨fs, rewriteRun, finish⟩ := bind_ok rest
          have rewriteOk : ResidentCallSite.rewriteModuleFunctions
              internalCallSiteRewrites m = .ok fs := by
            cases result : ResidentCallSite.rewriteModuleFunctions internalCallSiteRewrites m with
            | error err => simp [result] at rewriteRun
            | ok rewritten => simpa [result] using rewriteRun
          have callers := callSiteRewrite_grows rewriteOk
          have mapped := callers.map rewriteFunction (by intro; rfl)
          cases Except.ok.inj finish
          intro f member
          rcases Array.mem_append.mp member with old | added
          · exact mapped f old
          rcases Array.mem_append.mp added with internal | external
          · exact .inr (bigNumeric_internal_flat f internal)
          · exact .inr (bigNumeric_external_flat f external)

end BigNumeric

end FirTalos.Binary.ExternalNames

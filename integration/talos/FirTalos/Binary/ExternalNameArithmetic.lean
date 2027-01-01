module

public import FirTalos.Binary.ExternalNameGrowth
public import FirTalos.Binary.ExternalNameCallSite
public import FirTalos.Binary.HelperExports
import all Fir.Wasm.Emit.ResidentNatArithmetic
import all Fir.Wasm.Emit.ResidentNatMultiplication

/-! # Function-name growth through Nat arithmetic installation -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Helper Post)
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic

private theorem nat_internal_helpers :
    ∀ f ∈ ResidentNatArithmetic.internalFunctions, Helper f.name := by
  intro f member
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  have hi' : i < 3 := by simpa [ResidentNatArithmetic.internalFunctions] using hi
  interval_cases i <;> helper

private theorem nat_internal_flat :
    ∀ f ∈ ResidentNatArithmetic.internalFunctions, Flat f.name := by
  intro f member
  exact flat_of_helper (nat_internal_helpers f member)

private theorem nat_external_helpers :
    ∀ f ∈ ResidentNatArithmetic.externalFunctions, Helper f.name := by
  intro f member
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  have hi' : i < 8 := by simpa [ResidentNatArithmetic.externalFunctions] using hi
  interval_cases i <;> helper

private theorem nat_external_flat :
    ∀ f ∈ ResidentNatArithmetic.externalFunctions, Flat f.name := by
  intro f member
  exact flat_of_helper (nat_external_helpers f member)

private theorem nat_mul_flat : Flat ResidentNatArithmetic.mulFunction.name := by
  exact flat_of_helper (by helper)

private theorem nat_pow_flat : Flat ResidentNatArithmetic.powFunction.name := by
  exact flat_of_helper (by helper)

private def natSelectedInternal (present : Array Name) : Array Function :=
  ResidentNatArithmetic.internalFunctions.filter fun function =>
    (function.name == ResidentNatArithmetic.mulGenericName &&
        (present.contains `Nat.mul || present.contains `Nat.pow ||
          present.contains `Nat.shiftLeft || present.contains `Int.mul)) ||
      (function.name == ResidentNatArithmetic.divGenericName && present.contains `Nat.div) ||
      (function.name == ResidentNatArithmetic.modGenericName && present.contains `Nat.mod)

private def natExternalBase (present : Array Name) : Array Function :=
  ResidentNatArithmetic.externalFunctions.filter fun function =>
    present.any fun declaration => ResidentNatArithmetic.externalName declaration == function.name

private def natNeedsMul (present : Array Name) : Bool :=
  present.contains `Nat.pow || present.contains `Nat.shiftLeft || present.contains `Int.mul

private def natNeedsPow (present : Array Name) : Bool := present.contains `Nat.shiftLeft

private def natExternalAfterMul (present : Array Name) : Array Function :=
  if natNeedsMul present && !(natExternalBase present).any
      (·.name == ResidentNatArithmetic.mulFunction.name) then
    (natExternalBase present).push ResidentNatArithmetic.mulFunction
  else natExternalBase present

private def natSelectedExternal (present : Array Name) : Array Function :=
  if natNeedsPow present && !(natExternalAfterMul present).any
      (·.name == ResidentNatArithmetic.powFunction.name) then
    (natExternalAfterMul present).push ResidentNatArithmetic.powFunction
  else natExternalAfterMul present

private theorem flat_if_push {base : Array Function} {extra : Function} {add : Bool}
    (baseFlat : ∀ f ∈ base, Flat f.name) (extraFlat : Flat extra.name) :
    ∀ f ∈ (if add then base.push extra else base), Flat f.name := by
  intro f member
  by_cases h : add = true
  · simp only [h, ite_true] at member
    rcases Array.mem_push.mp member with old | added
    · exact baseFlat f old
    · cases added
      exact extraFlat
  · simp only [h] at member
    exact baseFlat f member

private theorem nat_external_base_flat (present : Array Name) :
    ∀ f ∈ natExternalBase present, Flat f.name := by
  intro f member
  exact nat_external_flat f (Array.mem_filter.mp member).1

private theorem nat_external_after_mul_flat (present : Array Name) :
    ∀ f ∈ natExternalAfterMul present, Flat f.name := by
  unfold natExternalAfterMul
  exact flat_if_push (nat_external_base_flat present) nat_mul_flat

private theorem nat_selected_external_flat (present : Array Name) :
    ∀ f ∈ natSelectedExternal present, Flat f.name := by
  unfold natSelectedExternal
  exact flat_if_push (nat_external_after_mul_flat present) nat_pow_flat

private theorem nat_selected_internal_flat (present : Array Name) :
    ∀ f ∈ natSelectedInternal present, Flat f.name := by
  intro f member
  exact nat_internal_flat f (Array.mem_filter.mp member).1


private theorem mapError_ok {ε δ α : Type} {f : ε → δ} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => simp [Except.mapError] at h
  | ok value => simpa [Except.mapError] using h

private theorem nat_available_finish (m : Module) (present : Array Name) (fs : Array Function)
    (rewriteRun : ResidentCallSite.rewriteModuleFunctions
      (ResidentNatArithmetic.callSiteRewrites.filter fun rewrite =>
        match rewrite.target with
        | .declaration declaration => present.contains declaration
        | .runtime _ => false) m = .ok fs) :
    Growth m.functions
      ((fs.map fun function =>
        { function with body := function.body.map (rewriteInstruction present) }) ++
        natSelectedInternal present ++ natSelectedExternal present) := by
  have callGrowth := callSiteRewrite_grows rewriteRun
  have mapped := callGrowth.map
    (fun function =>
      { function with body := function.body.map (rewriteInstruction present) })
    (by intro; rfl)
  have suffixFlat : ∀ f ∈ natSelectedInternal present ++ natSelectedExternal present, Flat f.name := by
    intro f member
    rcases Array.mem_append.mp member with internal | external
    · exact nat_selected_internal_flat present f internal
    · exact nat_selected_external_flat present f external
  simpa only [Array.append_assoc] using mapped.append suffixFlat

private theorem bind_ok {ε α β : Type} {left : Except ε α} {next : α → Except ε β}
    {out : β} (ok : left >>= next = .ok out) :
    ∃ value, left = .ok value ∧ next value = .ok out := by
  cases left with
  | error e => simp [Bind.bind, Except.bind] at ok
  | ok value => exact ⟨value, rfl, by simpa [Bind.bind, Except.bind] using ok⟩

theorem natArithmeticAvailable : Grows (ResidentNatArithmetic.internalizeAvailable · false) := by
  intro m out run
  unfold ResidentNatArithmetic.internalizeAvailable at run
  simp only [Bool.false_eq_true, ite_false] at run
  cases memory : (m.memory == some ResidentRuntime.residentMemory) with
  | false => simp [memory, Bind.bind, Except.bind] at run
  | true =>
      simp only [memory, ite_true] at run
      cases empty : (ResidentNatArithmetic.externalDeclarations.filter fun declaration =>
          m.imports.any (·.declaration? == some declaration)).isEmpty with
      | true =>
          simp only [empty, ite_true, Bind.bind, Except.bind, pure, Except.pure] at run
          cases run
          exact Growth.refl m.functions
      | false =>
          simp only [empty, Bool.false_eq_true, ite_false] at run
          obtain ⟨_, requiredRun, rest⟩ := bind_ok run
          obtain ⟨_, declarationsRun, rest⟩ := bind_ok rest
          obtain ⟨_, internalRun, rest⟩ := bind_ok rest
          obtain ⟨fs, rewriteRun, finish⟩ := bind_ok rest
          cases finish
          exact nat_available_finish m _ fs (mapError_ok rewriteRun)

end FirTalos.Binary.ExternalNames

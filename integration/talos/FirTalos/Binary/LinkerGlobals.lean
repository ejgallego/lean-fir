module

public import FirTalos.Binary.EmittedCode
public import FirTalos.Binary.LinkerKeep
public import FirTalos.Binary.Linking
public import FirTalos.Adapter
public import Fir.Wasm.Validate
import all Fir.Wasm.Validate

/-! # The globals that code uses

A checked module has every global that its code uses. The linker relies on it: a slot that pruning removed is used nowhere. -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker
open Lean Fir.Wasm
mutual
/-- The globals that code uses. -/
def globalsOf : List Ins → List Nat
  | [] => []
  | i :: is => globalsOne i ++ globalsOf is
termination_by p => sizeOf p
def globalsOne : Ins → List Nat
  | .globalGet i _ | .globalSet i _ => [i]
  | .block _ b | .loop _ b => globalsOf b
  | .ifElse a b => globalsOf a ++ globalsOf b
  | _ => []
termination_by i => sizeOf i
end

theorem globalsOf_append (p q : List Ins) : globalsOf (p ++ q) = globalsOf p ++ globalsOf q := by
  induction p with
  | nil => simp [globalsOf]
  | cons i p ih => simp [globalsOf, ih]

mutual
/-- Checked code uses globals that are there. -/
theorem globals_checked {ctx : CheckContext} {stack : Option OperandStack} {flow : Flow} : ∀ {p : List Ins},
    checkInstructions ctx stack p = .ok flow → ∀ i ∈ globalsOf p, i < ctx.globalKinds.size
  | [], _, i, mem => by rw [globalsOf] at mem; cases mem
  | inst :: rest, checked, i, mem => by
    rw [checkInstructions_cons] at checked
    obtain ⟨first, one, next⟩ := bind_ok checked
    obtain ⟨last, tail, _⟩ := bind_ok next
    rw [globalsOf] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact global_checked one i mem
    · exact globals_checked tail i mem
termination_by p => sizeOf p
theorem global_checked {ctx : CheckContext} {stack : Option OperandStack} {flow : Flow} : ∀ {inst : Ins},
    checkInstruction ctx stack inst = .ok flow → ∀ i ∈ globalsOne inst, i < ctx.globalKinds.size
  | inst, one, i, mem => by
    cases inst
    case globalGet x k | globalSet x k =>
      rw [globalsOne] at mem; cases List.mem_singleton.mp mem
      cases found : ctx.globalKinds[i]? with
      | none => simp [checkInstruction, found] at one
      | some _ => exact (Array.getElem?_eq_some_iff.mp found).1
    case block x code | loop x code =>
      rw [checkInstruction] at one
      obtain ⟨inner, validated, _⟩ := bind_ok one
      rw [globalsOne] at mem
      exact globals_checked (p := code) validated i mem
    case ifElse yes no =>
      rw [checkInstruction] at one
      obtain ⟨arg, _, next⟩ := bind_ok one
      obtain ⟨_, hYes, more⟩ := bind_ok next
      obtain ⟨_, hNo, _⟩ := bind_ok more
      rw [globalsOne] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact globals_checked hYes i mem
      · exact globals_checked hNo i mem
    all_goals simp [globalsOne] at mem
termination_by inst => sizeOf inst
end

/-- The code of a valid module uses globals of the module. -/
theorem code_globals {m : Fir.Wasm.Module} {f : Fir.Wasm.Function} (valid : validateModule m = .ok ()) (mem : f ∈ m.functions) :
    ∀ i ∈ globalsOf f.body, i < m.cacheGlobalKinds.size + m.globals.size := by
  obtain ⟨flow, checked⟩ := Fir.Wasm.checkInstructions_ok_of_validateFunction m f
    (Fir.Wasm.validateFunction_ok_of_validateModule m f valid (by simpa using mem))
  intro i used
  have there : i < m.globalKinds.size := globals_checked checked i used
  simpa [Fir.Wasm.Module.globalKinds] using there

end FirTalos.Linker

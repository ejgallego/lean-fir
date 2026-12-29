import FirTalos.Binary.ArrayAllocArguments

/-!
Post-fix regression for the parser-level argument contracts of
`Array.mkEmpty` and `Array.emptyWithCapacity`. Private requests reject a live
string as the capacity, while live natural capacities remain accepted. The
public-request witness records why the contract explicitly requires privacy:
`Request.typed` deliberately bypasses argument admission for `publicIO` calls.
-/

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec
open FirTalos.Linking.Joint.ArrayAlloc

namespace FirTalos.Bugs.ArrayAllocArgument

def elemParam : Spec.Param :=
  { fvarId := ⟨`α⟩, binderName := `α,
    type := Lean.Compiler.LCNF.ImpureType.erased, borrow := false }

def capacityParam : Spec.Param :=
  { fvarId := ⟨`c⟩, binderName := `c,
    type := Lean.Compiler.LCNF.ImpureType.tobject, borrow := true }

def allocDecl (name : Name) : Spec.Decl :=
  { name := name
    levelParams := []
    type := Lean.Compiler.LCNF.ImpureType.object
    params := #[elemParam, capacityParam]
    inlineAttr? := none
    value := .extern { entries := [] } }

def allocModule (publicIO : Bool) : Spec.Module :=
  Spec.Module.ofProgram
    { decls := #[allocDecl ``Array.mkEmpty, allocDecl ``Array.emptyWithCapacity] }
    (fun _ => { publicIO := publicIO })

def stringHeap : Spec.Heap .bits32 := #[{ object := .string "not-a-nat" }]
def naturalHeap : Spec.Heap .bits32 := #[{ object := .natural 7 }]

def allocRequest (name : Name) (publicIO : Bool) : Spec.Request .bits32 :=
  { name := name
    params := #[elemParam, capacityParam]
    result := .object
    args := #[.erased, .object (.heap 0)]
    publicIO := publicIO
    attr := { entries := [] }
    resultMode := .owned }

private theorem alloc_typed (name : Name) (hName : ArrayAllocOwn name)
    (publicIO : Bool) : ArrayAllocTyped (allocModule publicIO) name := by
  refine ⟨hName, allocDecl name, { entries := [] }, elemParam, capacityParam,
    ?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rcases hName with rfl | rfl <;> rfl
  · rcases hName with rfl | rfl <;> decide
  · rfl
  · rfl
  · rfl
  · rfl

private theorem request_wellFormed (name : Name) (hName : ArrayAllocOwn name)
    (publicIO : Bool) :
    (allocRequest name publicIO).wellFormed (allocModule publicIO) := by
  unfold Spec.Request.wellFormed
  rcases hName with rfl | rfl
  · refine ⟨by rfl, ⟨allocDecl ``Array.mkEmpty, by rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
    refine ⟨[(capacityParam.fvarId, .object (.heap 0)),
      (elemParam.fvarId, .erased)], ?_⟩
    rfl
  · refine ⟨by rfl, ⟨allocDecl ``Array.emptyWithCapacity, by rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
    refine ⟨[(capacityParam.fvarId, .object (.heap 0)),
      (elemParam.fvarId, .erased)], ?_⟩
    rfl

private theorem string_cell_live : Spec.LiveAt stringHeap 0 := by
  exact ⟨{ object := .string "not-a-nat" }, rfl, rfl⟩

private theorem natural_cell_live : Spec.LiveAt naturalHeap 0 := by
  exact ⟨{ object := .natural 7 }, rfl, rfl⟩

private theorem capacity_points_to_zero :
    Spec.pointsTo (.object (.heap 0) : Spec.Value .bits32) 0 := rfl

theorem private_live_string_requests_rejected :
    ∀ name, ArrayAllocOwn name →
      ArrayAllocTyped (allocModule false) name ∧
      (allocRequest name false).wellFormed (allocModule false) ∧
      Spec.LiveAt stringHeap 0 ∧
      Spec.pointsTo (.object (.heap 0) : Spec.Value .bits32) 0 ∧
      (allocRequest name false).typed stringHeap = false := by
  intro name hName
  have hTyped : (allocRequest name false).typed stringHeap = false := by
    rcases hName with rfl | rfl <;> rfl
  exact ⟨alloc_typed name hName false, request_wellFormed name hName false,
    string_cell_live, capacity_points_to_zero, hTyped⟩

theorem private_live_nat_requests_accepted :
    ∀ name, ArrayAllocOwn name →
      ArrayAllocTyped (allocModule false) name ∧
      (allocRequest name false).wellFormed (allocModule false) ∧
      Spec.LiveAt naturalHeap 0 ∧
      Spec.pointsTo (.object (.heap 0) : Spec.Value .bits32) 0 ∧
      (allocRequest name false).typed naturalHeap = true ∧
      Spec.ArgType.nat.admits naturalHeap (.object (.heap 0)) = true := by
  intro name hName
  have hTyped : (allocRequest name false).typed naturalHeap = true := by
    rcases hName with rfl | rfl <;> rfl
  exact ⟨alloc_typed name hName false, request_wellFormed name hName false,
    natural_cell_live, capacity_points_to_zero, hTyped, rfl⟩

/-- A public request with a live string capacity is well-formed and typed
because public requests intentionally bypass `Spec.argTypes`. This witness
is outside `ArrayAllocNatArg`'s private request domain. -/
theorem public_request_bypasses_nat_admission :
    ∀ name, ArrayAllocOwn name →
      ArrayAllocTyped (allocModule true) name ∧
      (allocRequest name true).wellFormed (allocModule true) ∧
      Spec.LiveAt stringHeap 0 ∧
      Spec.pointsTo (.object (.heap 0) : Spec.Value .bits32) 0 ∧
      (allocRequest name true).typed stringHeap = true ∧
      Spec.ArgType.nat.admits stringHeap (.object (.heap 0)) = false := by
  intro name hName
  exact ⟨alloc_typed name hName true, request_wellFormed name hName true,
    string_cell_live, capacity_points_to_zero, rfl, rfl⟩

#print axioms FirTalos.Linking.Joint.ArrayAlloc.arrayAllocNatArg
#print axioms FirTalos.Bugs.ArrayAllocArgument.private_live_string_requests_rejected
#print axioms FirTalos.Bugs.ArrayAllocArgument.private_live_nat_requests_accepted
#print axioms FirTalos.Bugs.ArrayAllocArgument.public_request_bypasses_nat_admission

end FirTalos.Bugs.ArrayAllocArgument

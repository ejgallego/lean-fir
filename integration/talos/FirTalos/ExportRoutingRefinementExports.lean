module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.ExportRoutingRefinementValid
import all Fir.Wasm.Validate

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm
open Fir.Wasm (hashSetOfArray validateModuleShapeWithIndex)

private theorem bind_ok {ε α β : Type} {act : Except ε α}
    {continuation : α → Except ε β} {result : β}
    (valid : (act >>= continuation) = .ok result) :
    ∃ value, act = .ok value ∧ continuation value = .ok result := by
  cases act with
  | error => cases valid
  | ok value => exact ⟨value, rfl, valid⟩

private theorem shape_throw {α β : Type} (error : Fir.Wasm.SymbolicError)
    (continuation : α → Except Fir.Wasm.SymbolicError β) :
    ((throw error : Except Fir.Wasm.SymbolicError α) >>= continuation) =
      .error error := rfl

private theorem shape_ok_of_valid {m : Fir.Wasm.Module}
    (valid : Fir.Wasm.validateModule m = .ok ()) :
    validateModuleShapeWithIndex m.checkIndex m = .ok () := by
  unfold Fir.Wasm.validateModule at valid
  obtain ⟨_, shape, _⟩ := bind_ok valid
  exact shape

private def checkExports (module : Fir.Wasm.Module) :
    Except Fir.Wasm.SymbolicError PUnit.{1} :=
  forIn module.exports PUnit.unit fun (name : Lean.Name) (_ : PUnit) =>
    if (hashSetOfArray (module.functions.map (·.name))).contains name = true then
      pure (.yield PUnit.unit)
    else
      .error (.unknownExport name)

private theorem exportChecks_allTrue {module : Fir.Wasm.Module}
    (valid : checkExports module = .ok PUnit.unit) :
    ∀ name ∈ module.exports,
      (hashSetOfArray (module.functions.map (·.name))).contains name = true := by
  unfold checkExports at valid
  rw [← Array.forIn_toList] at valid
  have listValid : ∀ name ∈ module.exports.toList,
      (hashSetOfArray (module.functions.map (·.name))).contains name = true := by
    generalize module.exports.toList = names at valid ⊢
    induction names with
    | nil => intro name member; cases member
    | cons head tail ih =>
        rw [List.forIn_cons] at valid
        cases accepted : (hashSetOfArray (module.functions.map (·.name))).contains head with
        | false => simp [accepted, Bind.bind, Except.bind] at valid
        | true =>
            have tailValid : (forIn tail PUnit.unit
                (fun (name : Lean.Name) (_ : PUnit) =>
                  if (hashSetOfArray (module.functions.map (·.name))).contains name = true then
                    pure (.yield PUnit.unit)
                  else .error (.unknownExport name)) :
                  Except Fir.Wasm.SymbolicError PUnit) = .ok PUnit.unit := by
              simpa [accepted, Bind.bind, Except.bind, pure, Except.pure] using valid
            intro name member
            rcases List.mem_cons.mp member with same | later
            · subst name
              exact accepted
            · exact ih tailValid name later
  intro name member
  exact listValid name (by simpa using member)

private theorem shape_exportChecks {module : Fir.Wasm.Module}
    (shape : validateModuleShapeWithIndex module.checkIndex module = .ok ()) :
    checkExports module = .ok PUnit.unit := by
  cases exported : checkExports module with
  | error error =>
      have impossible : ∀ {result : PUnit},
          checkExports module = .ok result → False := by
        intro result success
        rw [exported] at success
        cases success
      simp only [validateModuleShapeWithIndex, shape_throw] at shape
      repeat' first
        | (obtain ⟨_, hstep, shape⟩ := bind_ok shape;
            change checkExports module = .ok _ at hstep;
            exact False.elim (impossible hstep))
        | contradiction
        | obtain ⟨_, _, shape⟩ := bind_ok shape
        | split at shape
  | ok result => cases result; rfl

private theorem mem_of_mem_foldInsert
    {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {items : List α} {initial : Std.HashSet α} {item : α}
    (member : item ∈ items.foldl (fun seen value => seen.insert value) initial) :
    item ∈ initial ∨ item ∈ items := by
  induction items generalizing initial with
  | nil => exact Or.inl member
  | cons head tail ih =>
      rw [List.foldl_cons] at member
      rcases ih member with inInitial | inTail
      · rcases Std.HashSet.mem_insert.mp inInitial with inserted | inInitial
        · have equal : head = item := beq_iff_eq.mp inserted
          subst item
          exact Or.inr (List.mem_cons_self)
        · exact Or.inl inInitial
      · exact Or.inr (List.mem_cons_of_mem _ inTail)

private theorem hashSetOfArray_contains_mem
    {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (values : Array α) (item : α)
    (contains : (hashSetOfArray values).contains item = true) :
    item ∈ values := by
  have foldContains :
      (values.toList.foldl (fun seen value => seen.insert value)
        (Std.HashSet.emptyWithCapacity values.size : Std.HashSet α)).contains item = true := by
    unfold hashSetOfArray at contains
    simpa [Array.foldl_toList] using contains
  have foldMember :
      item ∈ values.toList.foldl (fun seen value => seen.insert value)
        (Std.HashSet.emptyWithCapacity values.size : Std.HashSet α) :=
    Std.HashSet.contains_iff_mem.mp foldContains
  rcases mem_of_mem_foldInsert foldMember with emptyMember | listMember
  · simp at emptyMember
  · exact Array.mem_toList_iff.mp listMember

/-- A valid module exports only names present in its function table. -/
theorem valid_export {m : Fir.Wasm.Module} {name : Lean.Name}
    (valid : Fir.Wasm.validateModule m = .ok ())
    (member : name ∈ m.exports) :
    ∃ i, m.functions.findIdx? (·.name == name) = some i := by
  have shape := shape_ok_of_valid valid
  have exportValid := shape_exportChecks shape
  have present := exportChecks_allTrue exportValid name member
  have functionMember : name ∈ m.functions.map (·.name) :=
    hashSetOfArray_contains_mem _ name present
  obtain ⟨function, functionMember, functionName⟩ := Array.mem_map.mp functionMember
  have selected : (function.name == name) = true := beq_iff_eq.mpr functionName
  exact ⟨m.functions.findIdx (·.name == name),
    Array.findIdx?_eq_some_of_exists ⟨function, functionMember, selected⟩⟩

end FirTalos.ExportRoutingRefinement

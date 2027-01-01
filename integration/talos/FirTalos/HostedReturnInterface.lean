module

public import FirTalos.HostedAdapterCoverage

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Fir.Wasm

private def returnExports (fs : Array Fir.Wasm.Function) : List Wasm.Export :=
  (fs.map (·.name)).toList.filterMap fun name =>
    (fs.findIdx? (·.name == name)).map fun index =>
      { name := Fir.Wasm.Symbol.spelling name, funcIdx := 0 + index : Wasm.Export }

private theorem filterMap_names_nodup
    (names : List Lean.Name) (f : Lean.Name → Option Wasm.Export)
    (unique : names.Nodup)
    (shape : ∀ name exp, f name = some exp →
      exp.name = Fir.Wasm.Symbol.spelling name) :
    ((names.filterMap f).map (·.name)).Nodup := by
  induction names with
  | nil => simp
  | cons head tail ih =>
    have headFresh : head ∉ tail := (List.nodup_cons.mp unique).1
    have tailUnique : tail.Nodup := (List.nodup_cons.mp unique).2
    cases found : f head with
    | none => simpa [List.filterMap, found] using ih tailUnique
    | some first =>
      have firstName := shape head first found
      simp only [List.filterMap_cons, found, List.map_cons, List.nodup_cons]
      constructor
      · intro member
        obtain ⟨next, nextMember, sameName⟩ := List.mem_map.mp member
        obtain ⟨name, nameMember, nextFound⟩ := List.mem_filterMap.mp nextMember
        have nextName := shape name next nextFound
        have sameSource : head = name := by
          apply Fir.Wasm.Symbol.spelling_inj
          calc
            Fir.Wasm.Symbol.spelling head = first.name := firstName.symm
            _ = next.name := by simpa using sameName.symm
            _ = Fir.Wasm.Symbol.spelling name := nextName
        exact headFresh (sameSource ▸ nameMember)
      · exact ih tailUnique

private theorem returnExports_names_nodup (fs : Array Fir.Wasm.Function)
    (unique : (fs.toList.map (·.name)).Nodup) :
    ((returnExports fs).map (·.name)).Nodup := by
  apply filterMap_names_nodup (fs.map (·.name)).toList
    (fun name => (fs.findIdx? (·.name == name)).map fun index =>
      { name := Fir.Wasm.Symbol.spelling name, funcIdx := 0 + index : Wasm.Export })
  · simpa using unique
  · intro name exp found
    cases indexFound : fs.findIdx? (·.name == name) with
    | none => simp [indexFound] at found
    | some index =>
      simp only [indexFound, Option.map_some] at found
      cases found
      rfl

private theorem returnExports_bounded (fs : Array Fir.Wasm.Function)
    (rows : List Wasm.Function) (len : rows.length = fs.size) :
    ∀ exp ∈ returnExports fs, exp.funcIdx < rows.length := by
  intro exp member
  obtain ⟨_, _, mapped⟩ := List.mem_filterMap.mp member
  obtain ⟨index, found, rfl⟩ := Option.map_eq_some_iff.mp mapped
  have indexLt : index < fs.size := (Array.findIdx?_eq_some_iff_findIdx_eq.mp found).1
  simpa [len] using indexLt

private theorem successfulList {α : Type} (xs : List α)
    (step : α → PUnit → Except String (ForInStep PUnit))
    (all : ∀ x ∈ xs, step x () = .ok (.yield ())) :
    forIn xs () step = .ok () := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.forIn_cons, all _ (by simp)]
    exact ih fun x member => all x (List.mem_cons_of_mem _ member)

/-- No value type of the function refers to a declared type by its index. -/
def PlainTypes (f : Wasm.Function) : Prop :=
  ∀ type ∈ f.params ++ f.locals ++ f.results, type.concreteTypeRef? = none

/-- Talos's type-index check passes for a module of plain functions and exports. -/
theorem checkPlainTypes (fs : List Wasm.Function) (es : List Wasm.Export)
    (plain : ∀ f ∈ fs, PlainTypes f) :
    ({ funcs := fs, exports := es } : Wasm.Module).checkValueTypeIndices = .ok () := by
  unfold Wasm.Module.checkValueTypeIndices
  simp only [List.append_nil, List.zipIdx_nil, List.forIn_nil, Option.toList_none,
    bind, Except.bind, pure, Except.pure]
  rw [successfulList]
  intro f member
  have refs : ({ funcs := fs, exports := es } : Wasm.Module).checkValueTypeRefs
      (f.params ++ f.locals ++ f.results) = .ok () := by
    unfold Wasm.Module.checkValueTypeRefs
    simp only [bind, Except.bind, pure, Except.pure]
    rw [successfulList]
    intro type typeMember
    simp only [Wasm.Module.checkValueTypeRef, plain f member type typeMember]
  rw [refs]

private theorem interfaceOfBounds (fs : List Wasm.Function) (exports : List Wasm.Export)
    (unique : (exports.map (·.name)).Nodup)
    (bounded : ∀ exp ∈ exports, exp.funcIdx < fs.length) :
    ({ funcs := fs, exports := exports } : Wasm.Module).checkInterface = .ok () := by
  unfold Wasm.Module.checkInterface
  simp only [List.forIn_nil, List.map_nil, List.append_nil, unique, dite_true,
    Wasm.Module.checkStart, bind, Except.bind, pure, Except.pure]
  rw [successfulList]
  intro exp member
  have lt := bounded exp member
  simp [Wasm.Module.funcSig?, List.getElem?_eq_getElem lt]

theorem checkReturnInterface (fs : Array Fir.Wasm.Function) (rows : List Wasm.Function)
    (len : rows.length = fs.size)
    (unique : (fs.toList.map (·.name)).Nodup) :
    ({ funcs := rows
       exports := (fs.map (·.name)).toList.filterMap fun name =>
         (fs.findIdx? (·.name == name)).map fun index =>
           { name := Fir.Wasm.Symbol.spelling name, funcIdx := 0 + index : Wasm.Export } } :
      Wasm.Module).checkInterface = .ok () := by
  change ({ funcs := rows, exports := returnExports fs } : Wasm.Module).checkInterface = .ok ()
  exact interfaceOfBounds rows (returnExports fs)
    (returnExports_names_nodup fs unique) (returnExports_bounded fs rows len)

end FirTalos.HostedSteps

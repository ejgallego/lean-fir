import FirBlueprint.Targets.PapTargetPair
import FirTalos.Adapter

/-! Adapted export table and `"main"` export lookup for padded `pairModule q`
modules placing `pairRow q.steps` first, followed by extra projected copies
and `projectRow q.first`. -/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Lean Fir.Wasm FirTalos
open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation

private theorem sameBoolRec (b : Bool) :
    Bool.rec (motive := fun _ => Bool) true true b = true := by
  cases b <;> rfl

private theorem namePrinted {n : Name} {s : String}
    (render : ∀ escape : Bool, Name.toStringWithSep "." escape n = s) : n.toString = s := by
  unfold Name.toString Name.toStringWithToken
  exact render _

private theorem mainPrinted : (`main : Name).toString = "main" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

private theorem projectPrinted : (`project : Name).toString = "project" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

private theorem pad_names_eq (q : PairProgram.Invocation) (extras : List (Name × Bool)) :
    ((pairRow q.steps ::
        (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++
          [projectRow q.first])).toArray.map (·.name)).toList =
      `main :: (extras.map Prod.fst ++ [`project]) := by
  simp [pairRow, entryRow, projectRow, List.map_map, Function.comp_def]

private theorem pad_findIdx?_main (q : PairProgram.Invocation) (extras : List (Name × Bool)) :
    (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++
        [projectRow q.first])).toArray.findIdx? (·.name == `main) = some 0 := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp, ?_, ?_⟩
  · simp [pairRow, entryRow]
  · intro _ hj
    omega

private theorem pad_names_nodup (extras : List (Name × Bool))
    (hNodup : (extras.map Prod.fst).Nodup)
    (hMain : `main ∉ extras.map Prod.fst)
    (hProj : `project ∉ extras.map Prod.fst) :
    (`main :: (extras.map Prod.fst ++ [`project])).Nodup := by
  have hNe : (`main : Name) ≠ `project := by decide
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp [hMain, hNe]
  · rw [List.nodup_append]
    refine ⟨hNodup, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro hEq
    subst hEq
    exact hProj ha

private theorem array_findIdx?_getElem_of_nodup
    (fs : Array Fir.Wasm.Function) (hNodup : (fs.toList.map (·.name)).Nodup)
    {k : Nat} (hk : k < fs.size) :
    fs.findIdx? (·.name == fs[k].name) = some k := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨hk, by simp, ?_⟩
  intro j hj hEq
  have hNameEq : fs[j].name = fs[k].name := beq_iff_eq.mp hEq
  have hIdxEq : j = k := by
    apply (List.nodup_iff_eq_of_getElem_eq.mp hNodup) j k
      (by simpa using Nat.lt_trans hj hk)
      (by simpa using hk)
    simpa using hNameEq
  omega

private theorem list_filterMap_eq_map {α β : Type} (l : List α)
    (f : α → Option β) (h : α → β) (hf : ∀ x ∈ l, f x = some (h x)) :
    l.filterMap f = l.map h := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.map_cons, hf x List.mem_cons_self]
    exact congrArg (h x :: ·) (ih fun y hy => hf y (List.mem_cons_of_mem x hy))

private theorem map_fst_zipIdx {α : Type} (l : List α) (n : Nat) :
    (l.zipIdx n).map Prod.fst = l := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih => simp [List.zipIdx_cons, ih]

private theorem filterMap_exports_of_nodup
    (fs : Array Fir.Wasm.Function) (impSize : Nat)
    (hNodup : (fs.toList.map (·.name)).Nodup) :
    ((fs.map (·.name)).toList.filterMap fun name =>
      (fs.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := impSize + index : Wasm.Export }) =
      fs.toList.zipIdx.map fun (fn, index) =>
        { name := fn.name.toString, funcIdx := impSize + index : Wasm.Export } := by
  have hEq : (fs.map (·.name)).toList = fs.toList.zipIdx.map (fun p => p.1.name) := by
    rw [Array.toList_map]
    conv => lhs; rw [← map_fst_zipIdx fs.toList 0]
    rw [List.map_map]
    rfl
  rw [hEq, List.filterMap_map]
  apply list_filterMap_eq_map
  intro p hMem
  rcases p with ⟨fn, idx⟩
  have ⟨_, hLt, hAt⟩ := List.mem_zipIdx hMem
  have hLt' : idx < fs.size := by simpa using hLt
  have hAt' : fs[idx] = fn := by simpa using hAt.symm
  have hFind : fs.findIdx? (·.name == fn.name) = some idx := by
    rw [← hAt']
    exact array_findIdx?_getElem_of_nodup fs hNodup hLt'
  simp [hFind]

/-- The `filterMap` export list constructed by `FirTalos.adapt sym` has
`{ name := "main", funcIdx := (pairModule q).imports.size }` as its first
element, unconditionally on `extras`. -/
theorem pad_adapted_exports_cons (q : PairProgram.Invocation) (extras : List (Name × Bool)) :
    let fs : Array Fir.Wasm.Function := (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).toArray
    let sym : Fir.Wasm.Module := { pairModule q with functions := fs, exports := fs.map (·.name) }
    (sym.exports.toList.filterMap fun name =>
      (sym.functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := sym.imports.size + index : Wasm.Export }) =
      { name := "main", funcIdx := (pairModule q).imports.size : Wasm.Export } ::
        ((extras.map Prod.fst ++ [`project]).filterMap fun name =>
          (sym.functions.findIdx? (·.name == name)).map fun index =>
            { name := name.toString, funcIdx := sym.imports.size + index : Wasm.Export }) := by
  dsimp only
  rw [pad_names_eq q extras, List.filterMap_cons, pad_findIdx?_main q extras]
  simp only [Option.map_some, mainPrinted, Nat.add_zero]

/-- Any `Wasm.Module` whose `exports` match the `filterMap` export expression
of `FirTalos.adapt sym` resolves `"main"` to `(pairModule q).imports.size`. -/
theorem pad_findExport_main (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (m : Wasm.Module)
    (hExports :
      let fs : Array Fir.Wasm.Function := (pairRow q.steps ::
        (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).toArray
      let sym : Fir.Wasm.Module := { pairModule q with functions := fs, exports := fs.map (·.name) }
      m.exports = sym.exports.toList.filterMap fun name =>
        (sym.functions.findIdx? (·.name == name)).map fun index =>
          { name := name.toString, funcIdx := sym.imports.size + index : Wasm.Export }) :
    m.findExport "main" = some (pairModule q).imports.size := by
  unfold Wasm.Module.findExport
  rw [hExports, pad_adapted_exports_cons q extras]
  simp [List.find?]

/-- When the extra function names are duplicate-free and disjoint from `` `main ``
and `` `project ``, the adapted export list indexes every function of `sym` in
declaration order without requiring `Name.toString` injectivity. -/
theorem pad_adapted_exports_eq_zipIdx (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hNodup : (extras.map Prod.fst).Nodup)
    (hMain : `main ∉ extras.map Prod.fst)
    (hProj : `project ∉ extras.map Prod.fst) :
    let fs : Array Fir.Wasm.Function := (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).toArray
    let sym : Fir.Wasm.Module := { pairModule q with functions := fs, exports := fs.map (·.name) }
    (sym.exports.toList.filterMap fun name =>
      (sym.functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := sym.imports.size + index : Wasm.Export }) =
      fs.toList.zipIdx.map fun (fn, index) =>
        { name := fn.name.toString, funcIdx := (pairModule q).imports.size + index : Wasm.Export } := by
  dsimp only
  apply filterMap_exports_of_nodup
  rw [← Array.toList_map, pad_names_eq q extras]
  exact pad_names_nodup extras hNodup hMain hProj

/-- Explicit positional export list for the padded module under distinctness of
`extras` names from each other and from `` `main `` and `` `project ``. -/
theorem pad_adapted_exports_eq (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hNodup : (extras.map Prod.fst).Nodup)
    (hMain : `main ∉ extras.map Prod.fst)
    (hProj : `project ∉ extras.map Prod.fst) :
    let fs : Array Fir.Wasm.Function := (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).toArray
    let sym : Fir.Wasm.Module := { pairModule q with functions := fs, exports := fs.map (·.name) }
    (sym.exports.toList.filterMap fun name =>
      (sym.functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := sym.imports.size + index : Wasm.Export }) =
      { name := "main", funcIdx := (pairModule q).imports.size : Wasm.Export } ::
        ((extras.zipIdx 1).map (fun (e, index) =>
            { name := e.1.toString, funcIdx := (pairModule q).imports.size + index : Wasm.Export }) ++
          [{ name := "project",
             funcIdx := (pairModule q).imports.size + (extras.length + 1) : Wasm.Export }]) := by
  dsimp only
  rw [pad_adapted_exports_eq_zipIdx q extras hNodup hMain hProj]
  simp only [List.zipIdx_cons, List.zipIdx_append, List.zipIdx_map,
    List.zipIdx_nil, List.map_cons, List.map_append, List.map_map, List.map_nil,
    List.length_map, pairRow, entryRow, projectRow, mainPrinted, projectPrinted,
    Nat.add_zero, Function.comp_def]
  congr 2
  rw [Nat.add_comm 1 extras.length]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

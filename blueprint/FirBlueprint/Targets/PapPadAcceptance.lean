import FirBlueprint.Targets.PapPadResult
import FirBlueprint.Targets.PapPhysicalCheck
import Batteries.Tactic.OpenPrivate

/-! Physical validation and printed-export uniqueness for padded filtered pair
modules (`paddedModule q extras` / `paddedPhysical q i extras`).

Discharges all four Talos `Wasm.Module.validate` obligations for the actual
compiler output `paddedPhysical q i extras`:
- Instruction references (`PhysicalRef`), branch depth (`checkBranchDepth`),
  and straight-line operand-stack typing (`checkFuncStraight`) hold
  unconditionally for every balanced `q : Invocation`, `i : ScheduleIndices q`,
  and arbitrary padding list `extras : List (Name × Bool)`.
- Module interface validation (`checkInterface`) — and therefore full physical
  validation (`validate`) and `FirTalos.adapt` acceptance — succeeds under
  distinct symbolic names if and only if the printed export list
  `("main" :: (extras.map (fun e => e.1.toString) ++ ["project"])).Nodup` holds.

Includes both a positive control and a duplicate-printed-name rejection control
(`dupA ≠ dupB` with `dupA.toString = dupB.toString = "a.b._hyg.0"`) proving
that symbolic `Name` uniqueness alone does not imply Talos adaptation. -/

set_option autoImplicit false

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open private PhysicalRef PhysicalRef.get PhysicalRef.set PhysicalRef.ret PhysicalRef.call
  forIn_ok numericTape from FirBlueprint.Targets.CoreFragmentAcceptance
open private validate_function_module from FirBlueprint.Targets.PairPhysicalValidation
open private checkBranchDepth_nil checkBranchDepth_localGet checkBranchDepth_localSet
  checkBranchDepth_call checkBranchDepth_ret checkBranchDepth_counts
  from FirBlueprint.Targets.PairPhysicalDepth
open private checkBranchDepth_pairDispatchTape from FirBlueprint.Targets.PapPhysicalDepth
open private retained_fixed_callIndex from FirBlueprint.Targets.PapPhysicalTypes
open private forall₂_mem_right from FirBlueprint.Targets.PapPhysicalCounts

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

/-- Printed export names produced by `FirTalos.adapt (paddedModule q extras)`
under distinct symbolic names. -/
def paddedPrintedExports (extras : List (Name × Bool)) : List String :=
  "main" :: (extras.map (fun e => e.1.toString) ++ ["project"])

private theorem paddedPhysical_imports_eq
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    (paddedPhysical q i extras).imports =
      (pairModule q).imports.toList.map FirTalos.importDecl :=
  rfl

private theorem paddedPhysical_imports_length
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    (paddedPhysical q i extras).imports.length = (pairModule q).imports.size :=
  pairModule_adaptedImports_length q

private theorem paddedPhysical_funcs_length
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    (paddedPhysical q i extras).funcs.length = extras.length + 2 := by
  simp [paddedPhysical]

/-- Every internal function in `paddedPhysical q i extras` has physical
signature `[.i32, .i32] -> [.i32]`. -/
theorem paddedPhysical_funcSig?_internal
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool))
    {k : Nat} (hk : k < extras.length + 2) :
    (paddedPhysical q i extras).funcSig? ((pairModule q).imports.size + k) =
      some { params := [.i32, .i32], results := [.i32] } := by
  unfold _root_.Wasm.Module.funcSig?
  have hLen := paddedPhysical_imports_length q i extras
  have hImp : (paddedPhysical q i extras).imports[(pairModule q).imports.size + k]? = none :=
    List.getElem?_eq_none (by omega)
  rw [hImp, hLen, Nat.add_sub_cancel_left]
  cases k with
  | zero =>
      rfl
  | succ k' =>
      dsimp only [paddedPhysical]
      by_cases hLt : k' < extras.length
      · rw [List.getElem?_cons_succ, List.getElem?_append_left (by simp [hLt]),
          List.getElem?_map, List.getElem?_eq_getElem hLt]
        rfl
      · have hEq : k' = extras.length := by omega
        subst hEq
        rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp),
          List.length_map, Nat.sub_self]
        rfl

/-- The relocated `project` target at `(pairModule q).imports.size + (extras.length + 1)`
has physical signature `[.i32, .i32] -> [.i32]`. -/
theorem paddedPhysical_funcSig?_project
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    (paddedPhysical q i extras).funcSig? ((pairModule q).imports.size + (extras.length + 1)) =
      some { params := [.i32, .i32], results := [.i32] } :=
  paddedPhysical_funcSig?_internal q i extras (by omega)

/-- Every scheduled count-update import in `i.counts` has physical signature
`[.i32] -> []` in `paddedPhysical q i extras`. -/
theorem paddedPhysical_funcSig?_counts
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    ∀ id ∈ i.counts,
      (paddedPhysical q i extras).funcSig? id = some { params := [.i32], results := [] } := by
  intro id hMem
  obtain ⟨step, _, hCall⟩ := forall₂_mem_right (retained_counts q i) hMem
  exact pairModule_funcSig?_step q (m := paddedPhysical q i extras) rfl hCall

/-- All four fixed `` `project `` runtime import slots carried by `i` have
physical signature `[.i32] -> [.i32]` in `paddedPhysical q i extras`. -/
theorem paddedPhysical_proj_sigs
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    (paddedPhysical q i extras).funcSig? i.projMatch0 =
        some { params := [.i32], results := [.i32] } ∧
    (paddedPhysical q i extras).funcSig? i.projPartial =
        some { params := [.i32], results := [.i32] } ∧
    (paddedPhysical q i extras).funcSig? i.projMatch1 =
        some { params := [.i32], results := [.i32] } ∧
    (paddedPhysical q i extras).funcSig? i.projField =
        some { params := [.i32], results := [.i32] } := by
  have hImp := paddedPhysical_imports_eq q i extras
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact pairModule_funcSig?_closureMatches q hImp
      (retained_fixed_callIndex q (by simp) i.hProjMatch0)
  · exact pairModule_funcSig?_partialOp q hImp
      (retained_fixed_callIndex q (by simp) i.hProjPartial)
  · exact pairModule_funcSig?_closureMatches q hImp
      (retained_fixed_callIndex q (by simp) i.hProjMatch1)
  · exact pairModule_funcSig?_fieldOp q hImp
      (retained_fixed_callIndex q (by simp) i.hProjField)

/-- Under symbolic distinctness of `extras` from each other and from `` `main ``
and `` `project ``, the physical export names of `paddedPhysical q i extras` are
exactly `paddedPrintedExports extras`. -/
theorem paddedPhysical_export_names
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool))
    (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst)
    (fresh : `project ∉ extras.map Prod.fst) :
    (paddedPhysical q i extras).exports.map (·.name) = paddedPrintedExports extras := by
  have hExps :
      (paddedPhysical q i extras).exports =
        { name := "main", funcIdx := (pairModule q).imports.size : Wasm.Export } ::
          ((extras.zipIdx 1).map (fun (e, index) =>
              { name := e.1.toString, funcIdx := (pairModule q).imports.size + index : Wasm.Export }) ++
            [{ name := "project",
               funcIdx := (pairModule q).imports.size + (extras.length + 1) : Wasm.Export }]) :=
    pad_adapted_exports_eq q extras distinct caller fresh
  rw [hExps]
  simp only [paddedPrintedExports, List.map_cons, List.map_append, List.map_map,
    List.map_nil, Function.comp_def]
  congr 2
  have hZip : ∀ (l : List (Name × Bool)) (n : Nat),
      (l.zipIdx n).map (fun x => x.1.1.toString) = l.map (fun e => e.1.toString) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro n
        simp [List.zipIdx_cons, ih (n + 1)]
  exact hZip extras 1

/-- Every export in `paddedPhysical q i extras` resolves to a declared function
signature (even without printed-name uniqueness). -/
theorem paddedPhysical_exports_funcSig?_isSome
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool))
    (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst)
    (fresh : `project ∉ extras.map Prod.fst) :
    ∀ exp ∈ (paddedPhysical q i extras).exports,
      ∃ s, (paddedPhysical q i extras).funcSig? exp.funcIdx = some s := by
  have hExps := pad_adapted_exports_eq q extras distinct caller fresh
  intro exp hMem
  change exp ∈ _ at hMem
  rw [show (paddedPhysical q i extras).exports = _ from hExps] at hMem
  rcases List.mem_cons.mp hMem with rfl | hTail
  · exact ⟨_, by simpa using paddedPhysical_funcSig?_internal q i extras (k := 0) (by omega)⟩
  · rcases List.mem_append.mp hTail with hMid | hLast
    · obtain ⟨⟨e, idx⟩, hZip, rfl⟩ := List.mem_map.mp hMid
      have ⟨hGe, hLt, _⟩ := List.mem_zipIdx hZip
      exact ⟨_, paddedPhysical_funcSig?_internal q i extras (k := idx) (by omega)⟩
    · simp only [List.mem_singleton] at hLast
      subst hLast
      exact ⟨_, paddedPhysical_funcSig?_project q i extras⟩

/-- Exact interface validation equation for `paddedPhysical q i extras` under
symbolic name distinctness: all function indices resolve, and interface
validation succeeds if and only if `paddedPrintedExports extras` is duplicate-free,
failing with `"duplicate export name"` otherwise. -/
theorem paddedPhysical_checkInterface_eq
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool))
    (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst)
    (fresh : `project ∉ extras.map Prod.fst) :
    (paddedPhysical q i extras).checkInterface =
      if (paddedPrintedExports extras).Nodup then .ok () else .error "duplicate export name" := by
  let m := paddedPhysical q i extras
  have hExportsOk :
      (forIn m.exports PUnit.unit fun item _ => do
        if (m.funcSig? item.funcIdx).isNone then throw "unknown function"
        pure (.yield PUnit.unit) : Except String PUnit) = .ok PUnit.unit := by
    apply forIn_ok
    intro exp hMem
    obtain ⟨s, hSig⟩ := paddedPhysical_exports_funcSig?_isSome q i extras distinct caller fresh exp hMem
    simp [m, hSig, pure, Except.pure]
  have hNames := paddedPhysical_export_names q i extras distinct caller fresh
  change m.checkInterface = _
  simp only [_root_.Wasm.Module.checkInterface,
    show m.globalExports = [] from rfl,
    show m.tableExports = [] from rfl,
    show m.memoryExports = [] from rfl,
    List.forIn_nil, List.map_nil, List.append_nil,
    Bind.bind, Except.bind, pure, Except.pure]
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hExportsOk
  erw [hExportsOk]
  dsimp only
  rw [hNames]
  by_cases hNodup : (paddedPrintedExports extras).Nodup
  · simp [hNodup, _root_.Wasm.Module.checkStart, show m.startFunc = none from rfl]
  · simp [hNodup]
    rfl

/-- Printed export uniqueness is necessary and sufficient for
`(paddedPhysical q i extras).checkInterface = .ok ()` under symbolic distinctness. -/
theorem paddedPhysical_checkInterface_iff
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool))
    (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst)
    (fresh : `project ∉ extras.map Prod.fst) :
    (paddedPhysical q i extras).checkInterface = .ok () ↔
      (paddedPrintedExports extras).Nodup := by
  rw [paddedPhysical_checkInterface_eq q i extras distinct caller fresh]
  by_cases h : (paddedPrintedExports extras).Nodup <;> simp [h]

/-! ### Unconditional discharge of function-body physical validation obligations -/

/-- All local and function indices referenced by `paddedBody q i extras.length`
are in scope inside `paddedPhysical q i extras`. -/
theorem paddedPhysical_entry_refs
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    ∀ x ∈ (paddedBody q i extras.length).allInstrs,
      PhysicalRef (paddedPhysical q i extras) 4 x := by
  let m := paddedPhysical q i extras
  obtain ⟨hMatch0, hPartial, hMatch1, hField⟩ := paddedPhysical_proj_sigs q i extras
  have hProject := paddedPhysical_funcSig?_project q i extras
  have hCounts := paddedPhysical_funcSig?_counts q i extras
  change ∀ x ∈ _root_.Wasm.Program.allInstrs
      ((([_, _, _] ++ i.counts.flatMap _) ++
        pairDispatchTape i.projMatch0 i.projPartial i.projMatch1 i.projField
          ((pairModule q).imports.size + (extras.length + 1))) ++
        [.localSet 3, .localGet 3, .ret]),
    PhysicalRef m 4 x
  refine physical_refs_append (physical_refs_append (physical_refs_append ?_
    (physical_count_refs fun j hj => ⟨_, hCounts j hj⟩)) ?_) ?_
  · intro x hx
    rw [numericTape] at hx
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact PhysicalRef.get (by decide)
    · exact PhysicalRef.call hPartial
    · exact PhysicalRef.set (by decide)
  · apply filtered_pairDispatch_refs
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hMatch0⟩
    · exact ⟨_, hPartial⟩
    · exact ⟨_, hMatch1⟩
    · exact ⟨_, hField⟩
    · exact ⟨_, hProject⟩
  · intro x hx
    rw [numericTape] at hx
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact PhysicalRef.set (by decide)
    · exact PhysicalRef.get (by decide)
    · exact PhysicalRef.ret

/-- Every function in `paddedPhysical q i extras` satisfies `PhysicalRef`. -/
theorem paddedPhysical_refs
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    ∀ f ∈ (paddedPhysical q i extras).funcs,
      ∀ x ∈ f.body.allInstrs,
        PhysicalRef (paddedPhysical q i extras) (f.params.length + f.locals.length) x := by
  intro f hf
  simp only [paddedPhysical, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | ⟨e, _, rfl⟩ | rfl
  · exact paddedPhysical_entry_refs q i extras
  · exact projectionFunc_physicalRefs (paddedPhysical q i extras) e.2
  · exact projectionFunc_physicalRefs (paddedPhysical q i extras) q.first

/-- Physical branch-depth validation succeeds at any nesting depth for
`paddedBody q i n`. -/
theorem paddedBody_checkBranchDepth (depth : Nat) (q : Invocation)
    (i : ScheduleIndices q) (n : Nat) :
    _root_.Wasm.Program.checkBranchDepth depth (paddedBody q i n) = .ok () := by
  unfold paddedBody
  rw [List.append_assoc, List.append_assoc]
  have hRet :
      _root_.Wasm.Program.checkBranchDepth depth [.localSet 3, .localGet 3, .ret] = .ok () :=
    checkBranchDepth_localSet depth 3 _ <|
    checkBranchDepth_localGet depth 3 _ <|
    checkBranchDepth_ret depth _ <|
    checkBranchDepth_nil depth
  have hDispatch :=
    checkBranchDepth_pairDispatchTape depth
      i.projMatch0 i.projPartial i.projMatch1 i.projField
      ((pairModule q).imports.size + (n + 1))
      [.localSet 3, .localGet 3, .ret] hRet
  have hCounts := checkBranchDepth_counts depth i.counts _ hDispatch
  simp only [List.cons_append, List.nil_append]
  exact
    checkBranchDepth_localGet depth 0 _ <|
    checkBranchDepth_call depth i.projPartial _ <|
    checkBranchDepth_localSet depth 2 _ hCounts

/-- Every function in `paddedPhysical q i extras` passes branch-depth checking. -/
theorem paddedPhysical_branchDepth
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    ∀ f ∈ (paddedPhysical q i extras).funcs,
      _root_.Wasm.Program.checkBranchDepth 0 f.body = .ok () := by
  intro f hf
  simp only [paddedPhysical, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | ⟨e, _, rfl⟩ | rfl
  · exact paddedBody_checkBranchDepth 0 q i extras.length
  · exact projectionFunc_checkBranchDepth e.2
  · exact projectionFunc_checkBranchDepth q.first

/-- Full physical operand-stack type checking of `paddedBody q i extras.length`
in `paddedPhysical q i extras` succeeds and reaches the exact return transfer state. -/
theorem paddedPhysical_entry_types
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    _root_.Wasm.Program.checkTypes (paddedPhysical q i extras)
      [.i32, .i32, .i32, .i32] [.i32]
      [(1, some [.i32])] (paddedBody q i extras.length)
      { stack := [], initialized := [0, 1] } =
      .ok (some { stack := [], initialized := [3, 2, 0, 1],
                  unreachable := true, transfers := [0] }) := by
  let m := paddedPhysical q i extras
  let labels : List _root_.Wasm.LabelType := [(1, some [.i32])]
  obtain ⟨hMatch0, hPartial, hMatch1, hField⟩ := paddedPhysical_proj_sigs q i extras
  have hProjDecl := paddedPhysical_funcSig?_project q i extras
  have hCounts := paddedPhysical_funcSig?_counts q i extras
  have hDispatch := physical_branch_types (m := m) (labels := labels) (init := [2, 0, 1])
    hMatch0 hPartial hMatch1 hField hProjDecl
    (physical_unreachable_types m ((0, some []) :: (0, some []) :: labels) [2, 0, 1])
    rfl rfl [.localGet 3, .localSet 3, .localGet 3, .ret]
  change _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
    ((([.localGet 0, .call i.projPartial, .localSet 2] ++
      i.counts.flatMap (fun id => [_root_.Wasm.Instruction.localGet 2, .call id])) ++
      pairDispatchTape i.projMatch0 i.projPartial i.projMatch1 i.projField
        ((pairModule q).imports.size + (extras.length + 1))) ++
      [.localSet 3, .localGet 3, .ret])
    { stack := [], initialized := [0, 1] } = _
  rw [List.append_assoc, List.append_assoc,
    physical_capture_types hPartial,
    physical_count_types hCounts,
    pairDispatchTape, List.append_assoc]
  exact hDispatch.trans (physical_return_tail_types m labels)

/-- Every function in `paddedPhysical q i extras` passes `checkFuncStraight`. -/
theorem paddedPhysical_checkFuncStraight
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool)) :
    ∀ f ∈ (paddedPhysical q i extras).funcs,
      (paddedPhysical q i extras).checkFuncStraight f = .ok () := by
  intro f hf
  simp only [paddedPhysical, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | ⟨e, _, rfl⟩ | rfl
  · exact q.physical_entry_straight (paddedPhysical q i extras) (paddedBody q i extras.length)
      (paddedPhysical_entry_types q i extras) rfl rfl
  · exact projectionFunc_checkFuncStraight (paddedPhysical q i extras) e.2
  · exact projectionFunc_checkFuncStraight (paddedPhysical q i extras) q.first

/-! ### Exact physical validation and compiler acceptance theorems -/

/-- Exact physical validation equation for `paddedPhysical q i extras`:
all instruction-reference, branch-depth, and stack-typing checks succeed
unconditionally, so `validate` reduces completely to printed export uniqueness. -/
theorem paddedPhysical_validate_eq
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool))
    (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst)
    (fresh : `project ∉ extras.map Prod.fst) :
    (paddedPhysical q i extras).validate =
      if (paddedPrintedExports extras).Nodup then .ok () else .error "duplicate export name" := by
  by_cases hNodup : (paddedPrintedExports extras).Nodup
  · rw [ite_eq_left hNodup]
    have hIface : (paddedPhysical q i extras).checkInterface = .ok () :=
      (paddedPhysical_checkInterface_iff q i extras distinct caller fresh).mpr hNodup
    exact validate_function_module (paddedPhysical q i extras)
      rfl rfl rfl rfl rfl rfl hIface
      (paddedPhysical_refs q i extras)
      (paddedPhysical_branchDepth q i extras)
      (paddedPhysical_checkFuncStraight q i extras)
  · rw [ite_eq_right hNodup]
    have hIface : (paddedPhysical q i extras).checkInterface = .error "duplicate export name" := by
      simpa [hNodup] using paddedPhysical_checkInterface_eq q i extras distinct caller fresh
    unfold _root_.Wasm.Module.validate
    rw [hIface]
    rfl

/-- Physical validation of `paddedPhysical q i extras` succeeds if and only if
its printed export names are unique. -/
theorem paddedPhysical_validate_iff
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool))
    (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst)
    (fresh : `project ∉ extras.map Prod.fst) :
    (paddedPhysical q i extras).validate = .ok () ↔
      (paddedPrintedExports extras).Nodup := by
  rw [paddedPhysical_validate_eq q i extras distinct caller fresh]
  by_cases h : (paddedPrintedExports extras).Nodup <;> simp [h]

/-- Exact Talos adaptation criterion for `paddedModule q extras`: under
symbolic name distinctness, `FirTalos.adapt (paddedModule q extras)` succeeds
if and only if the printed export names `paddedPrintedExports extras` are unique. -/
theorem padded_adapt_iff_printed_nodup
    (q : Invocation) (extras : List (Name × Bool))
    (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst)
    (fresh : `project ∉ extras.map Prod.fst) :
    (∃ t, FirTalos.adapt (paddedModule q extras) = .ok t) ↔
      (paddedPrintedExports extras).Nodup := by
  obtain ⟨i, _⟩ := q.numeric_schedule
  exact (padded_adapt_iff q i extras distinct caller fresh).1.trans
    (paddedPhysical_validate_iff q i extras distinct caller fresh)

/-- Positive adaptation acceptance under explicit printed export uniqueness:
`FirTalos.adapt (paddedModule q extras)` succeeds and produces the exact
validated physical module `paddedPhysical q i extras`. -/
theorem padded_adapt_of_printed_nodup
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool))
    (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst)
    (fresh : `project ∉ extras.map Prod.fst)
    (printed : (paddedPrintedExports extras).Nodup) :
    ∃ t, FirTalos.adapt (paddedModule q extras) = .ok t ∧
      t.wasmModule = paddedPhysical q i extras ∧
      t.wasmModule.validate = .ok () := by
  obtain ⟨hIff, hEq⟩ := padded_adapt_iff q i extras distinct caller fresh
  have hVal : (paddedPhysical q i extras).validate = .ok () :=
    (paddedPhysical_validate_iff q i extras distinct caller fresh).mpr printed
  obtain ⟨t, hAdapt⟩ := hIff.mpr hVal
  exact ⟨t, hAdapt, hEq t hAdapt, by rw [hEq t hAdapt]; exact hVal⟩

/-- Duplicate printed export rejection: when symbolic names are distinct yet
their printed forms collide, symbolic validation still succeeds while both
Talos physical validation and `FirTalos.adapt` fail with `"duplicate export name"`. -/
theorem padded_adapt_rejects_duplicate_printed
    (q : Invocation) (i : ScheduleIndices q) (extras : List (Name × Bool))
    (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst)
    (fresh : `project ∉ extras.map Prod.fst)
    (dup : ¬ (paddedPrintedExports extras).Nodup) :
    validateModule (paddedModule q extras) = .ok () ∧
    (paddedPhysical q i extras).validate = .error "duplicate export name" ∧
    FirTalos.adapt (paddedModule q extras) =
      .error (.targetValidation "duplicate export name") := by
  have hSymValid : validateModule (paddedModule q extras) = .ok () :=
    padded_valid q extras distinct caller fresh
  have hFuncs :
      (paddedModule q extras).functions.toList.mapM (FirTalos.function (paddedModule q extras)) =
        .ok (paddedPhysical q i extras).funcs :=
    padded_functions q i extras fresh
  have hGlobals : FirTalos.globalDecls (paddedModule q extras) = [] :=
    globalDecls_padModule q extras
  have hPhysErr :
      (paddedPhysical q i extras).validate = .error "duplicate export name" := by
    simpa [dup] using paddedPhysical_validate_eq q i extras distinct caller fresh
  refine ⟨hSymValid, hPhysErr, ?_⟩
  unfold FirTalos.adapt
  simp only [hSymValid, hFuncs, hGlobals, pure, Except.pure, Bind.bind, Except.bind]
  change (match (paddedPhysical q i extras).validate with
    | .ok _ => _
    | .error msg => throw (FirTalos.AdapterError.targetValidation msg)) = _
  rw [hPhysErr]
  rfl

/-- Full compiler acceptance and end-to-end source/target execution for padded
filtered pair programs, discharging the open physical validation condition of
`padded_export` from the explicit printed-export-uniqueness assumption. -/
theorem padded_export_accepted (first : Bool) (steps : List (Bool × Nat))
    {owners : Nat} (balance : rcBalance 1 steps = some owners)
    (extras : List (Name × Bool)) (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst) (fresh : `project ∉ extras.map Prod.fst)
    (printed : (paddedPrintedExports extras).Nodup) :
    let template : Invocation := ⟨first, steps, 0, 0, owners, balance⟩
    let prog := resumeFilteredProgram first steps extras
    let sym := paddedModule template extras
    ∃ (i : ScheduleIndices template) (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts),
      lowerSupportedWithClosureTargets prog (targets prog) = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      target.wasmModule = paddedPhysical template i extras ∧
      target.wasmModule.validate = .ok () ∧
      target.wasmModule.findExport "main" = some sym.imports.size ∧
      ∀ (a b : UInt64) (provider : ConcreteExternalImpl) (share : Bool) (impl : ExternalImpl),
        let q : Invocation := ⟨first, steps, a, b, owners, balance⟩
        let start := initialStore sym target.wasmModule provider
        ∃ (heap : MemoryState) (x y : Word32) (final : Wasm.Store Host),
          let ax := physicalOfLane (.word32 x)
          let bx := physicalOfLane (.word32 y)
          let out := if first then ax else bx
          prepareTags start.host.runtime.heap share a b = .ok (heap, x, y) ∧
          (∀ fuel obs, runProgram fuel impl prog `main q.args = .done obs ↔
            steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation q.consumed q.answer) ∧
          (∀ tail, RefinedReturnPost q.consumed q.answer .tobject tail final (out :: tail)) ∧
          ∀ tail fuel, Wasm.run fuel target.wasmModule sym.imports.size (replaceHeap start heap)
            (bx :: ax :: tail) hosts.env =
            if fuel < 4 then .OutOfFuel else .Success (out :: tail) final := by
  intro template prog sym
  obtain ⟨i, hosts, hLower, hValid, hResolved, _, hRun⟩ :=
    padded_export first steps balance extras distinct caller fresh
  obtain ⟨target, hAdapt, hModEq, hPhysValid⟩ :=
    padded_adapt_of_printed_nodup template i extras distinct caller fresh printed
  obtain ⟨hMainExport, hExec⟩ := hRun target hAdapt
  exact ⟨i, target, hosts, hLower, hValid, hAdapt, hResolved, hModEq, hPhysValid, hMainExport, hExec⟩

/-! ### Positive and duplicate-printed-name rejection controls -/

private theorem sameBoolRec (b : Bool) :
    Bool.rec (motive := fun _ => Bool) true true b = true := by
  cases b <;> rfl

private theorem namePrinted {n : Name} {s : String}
    (render : ∀ escape : Bool, Name.toStringWithSep "." escape n = s) : n.toString = s := by
  unfold Name.toString Name.toStringWithToken
  exact render _

/-- Positive padding control with two distinct helper declarations whose
printed names `"helper0"`, `"helper1"` are distinct from `"main"` and `"project"`. -/
def positiveExtras : List (Name × Bool) :=
  [(`helper0, true), (`helper1, false)]

private theorem helper0Printed : (`helper0 : Name).toString = "helper0" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

private theorem helper1Printed : (`helper1 : Name).toString = "helper1" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

theorem positiveExtras_printed_nodup : (paddedPrintedExports positiveExtras).Nodup := by
  have hEq : paddedPrintedExports positiveExtras = ["main", "helper0", "helper1", "project"] := by
    simp [paddedPrintedExports, positiveExtras, helper0Printed, helper1Printed]
  rw [hEq]
  decide

/-- Positive control: for any balanced `Invocation`, padding with
`positiveExtras` passes lowering, symbolic validation, host resolution,
Talos physical validation, and `FirTalos.adapt`. -/
theorem positive_printed_export_control (q : Invocation) (i : ScheduleIndices q) :
    (positiveExtras.map Prod.fst).Nodup ∧
    `main ∉ positiveExtras.map Prod.fst ∧
    `project ∉ positiveExtras.map Prod.fst ∧
    (paddedPrintedExports positiveExtras).Nodup ∧
    lowerSupportedWithClosureTargets
        (resumeFilteredProgram q.first q.steps positiveExtras)
        (targets (resumeFilteredProgram q.first q.steps positiveExtras)) =
      .ok (paddedModule q positiveExtras) ∧
    validateModule (paddedModule q positiveExtras) = .ok () ∧
    (∃ hosts, FirTalos.Concrete.resolveHosts (paddedModule q positiveExtras) = .ok hosts) ∧
    ∃ target,
      FirTalos.adapt (paddedModule q positiveExtras) = .ok target ∧
      target.wasmModule = paddedPhysical q i positiveExtras ∧
      target.wasmModule.validate = .ok () ∧
      target.wasmModule.findExport "main" = some (pairModule q).imports.size := by
  have hDist : (positiveExtras.map Prod.fst).Nodup := by decide
  have hCaller : `main ∉ positiveExtras.map Prod.fst := by decide
  have hFresh : `project ∉ positiveExtras.map Prod.fst := by decide
  have hLower := padded_lower q positiveExtras hFresh
  have hValid := padded_valid q positiveExtras hDist hCaller hFresh
  obtain ⟨hosts, hPairRes, _⟩ := pairModule_resolved q (pairModule_valid q)
  have hRes : FirTalos.Concrete.resolveHosts (paddedModule q positiveExtras) = .ok hosts :=
    (resolveHosts_eq_of_imports_eq hValid (pairModule_valid q) rfl).trans hPairRes
  obtain ⟨target, hAdapt, hModEq, hPhysValid⟩ :=
    padded_adapt_of_printed_nodup q i positiveExtras hDist hCaller hFresh
      positiveExtras_printed_nodup
  refine ⟨hDist, hCaller, hFresh, positiveExtras_printed_nodup, hLower, hValid, ⟨hosts, hRes⟩,
    target, hAdapt, hModEq, hPhysValid, ?_⟩
  rw [hModEq]
  exact pad_findExport_main q positiveExtras (paddedPhysical q i positiveExtras) rfl

/-- Two distinct `Lean.Name`s carrying macro-scope suffixes (`._hyg.0`) that
print to the identical string `"a.b._hyg.0"`. -/
def dupNameA : Name := Name.num (Name.str (Name.str (Name.str .anonymous "a") "b") "_hyg") 0
def dupNameB : Name := Name.num (Name.str (Name.str .anonymous "a.b") "_hyg") 0

def duplicatePrintedExtras : List (Name × Bool) :=
  [(dupNameA, true), (dupNameB, false)]

theorem dupNameA_ne_dupNameB : dupNameA ≠ dupNameB := by decide

theorem dupNameA_printed : dupNameA.toString = "a.b._hyg.0" := by
  have hMacro : dupNameA.hasMacroScopes = true := by cbv
  unfold Name.toString Name.toStringWithToken
  rw [hMacro]
  simp only [Bool.not_true, Bool.and_false, Bool.false_and]
  cbv

theorem dupNameB_printed : dupNameB.toString = "a.b._hyg.0" := by
  have hMacro : dupNameB.hasMacroScopes = true := by cbv
  unfold Name.toString Name.toStringWithToken
  rw [hMacro]
  simp only [Bool.not_true, Bool.and_false, Bool.false_and]
  cbv

theorem duplicatePrintedExtras_not_nodup :
    ¬ (paddedPrintedExports duplicatePrintedExtras).Nodup := by
  have hEq :
      paddedPrintedExports duplicatePrintedExtras =
        ["main", "a.b._hyg.0", "a.b._hyg.0", "project"] := by
    simp [paddedPrintedExports, duplicatePrintedExtras, dupNameA_printed, dupNameB_printed]
  rw [hEq]
  decide

/-- Duplicate-printed-name rejection control: for any balanced `Invocation`,
`duplicatePrintedExtras` has distinct symbolic `Lean.Name`s disjoint from
`` `main `` and `` `project `` so lowering, symbolic validation, and host
resolution all succeed, while Talos physical validation and `FirTalos.adapt`
reject the module with `"duplicate export name"`. -/
theorem duplicate_printed_export_rejection_control (q : Invocation) (i : ScheduleIndices q) :
    (duplicatePrintedExtras.map Prod.fst).Nodup ∧
    `main ∉ duplicatePrintedExtras.map Prod.fst ∧
    `project ∉ duplicatePrintedExtras.map Prod.fst ∧
    ¬ (paddedPrintedExports duplicatePrintedExtras).Nodup ∧
    lowerSupportedWithClosureTargets
        (resumeFilteredProgram q.first q.steps duplicatePrintedExtras)
        (targets (resumeFilteredProgram q.first q.steps duplicatePrintedExtras)) =
      .ok (paddedModule q duplicatePrintedExtras) ∧
    validateModule (paddedModule q duplicatePrintedExtras) = .ok () ∧
    (∃ hosts, FirTalos.Concrete.resolveHosts (paddedModule q duplicatePrintedExtras) = .ok hosts) ∧
    (paddedPhysical q i duplicatePrintedExtras).checkInterface =
      .error "duplicate export name" ∧
    (paddedPhysical q i duplicatePrintedExtras).validate =
      .error "duplicate export name" ∧
    FirTalos.adapt (paddedModule q duplicatePrintedExtras) =
      .error (.targetValidation "duplicate export name") := by
  have hDist : (duplicatePrintedExtras.map Prod.fst).Nodup := by decide
  have hCaller : `main ∉ duplicatePrintedExtras.map Prod.fst := by decide
  have hFresh : `project ∉ duplicatePrintedExtras.map Prod.fst := by decide
  have hNotNodup := duplicatePrintedExtras_not_nodup
  have hLower := padded_lower q duplicatePrintedExtras hFresh
  have hIface :
      (paddedPhysical q i duplicatePrintedExtras).checkInterface =
        .error "duplicate export name" := by
    simpa [hNotNodup] using
      paddedPhysical_checkInterface_eq q i duplicatePrintedExtras hDist hCaller hFresh
  obtain ⟨hSymValid, hPhysErr, hAdaptErr⟩ :=
    padded_adapt_rejects_duplicate_printed q i duplicatePrintedExtras hDist hCaller hFresh hNotNodup
  obtain ⟨hosts, hPairRes, _⟩ := pairModule_resolved q (pairModule_valid q)
  have hRes : FirTalos.Concrete.resolveHosts (paddedModule q duplicatePrintedExtras) = .ok hosts :=
    (resolveHosts_eq_of_imports_eq hSymValid (pairModule_valid q) rfl).trans hPairRes
  exact ⟨hDist, hCaller, hFresh, hNotNodup, hLower, hSymValid, ⟨hosts, hRes⟩,
    hIface, hPhysErr, hAdaptErr⟩

/-- Symbolic `Name` distinctness alone does not imply `FirTalos.adapt`
acceptance for padded modules: printed export uniqueness is a genuine
adaptation assumption. -/
theorem padded_adapt_not_of_name_nodup_only :
    ¬ (∀ (q : Invocation) (extras : List (Name × Bool)),
        (extras.map Prod.fst).Nodup →
        `main ∉ extras.map Prod.fst →
        `project ∉ extras.map Prod.fst →
        ∃ t, FirTalos.adapt (paddedModule q extras) = .ok t) := by
  intro hAll
  let q : Invocation := ⟨true, [], 0, 0, 1, rfl⟩
  obtain ⟨i, _⟩ := q.numeric_schedule
  obtain ⟨hDist, hCaller, hFresh, _, _, _, _, _, _, hErr⟩ :=
    duplicate_printed_export_rejection_control q i
  obtain ⟨t, hOk⟩ := hAll q duplicatePrintedExtras hDist hCaller hFresh
  rw [hErr] at hOk
  cases hOk

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

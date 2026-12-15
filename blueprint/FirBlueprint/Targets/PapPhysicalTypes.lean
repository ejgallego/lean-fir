import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.PapCheckRelocation
import FirBlueprint.Targets.PapCheckImports
import FirBlueprint.Targets.PairPhysicalEntryTypes

/-! Physical operand-stack type-checking (`Wasm.Program.checkTypes`) for the
filtered caller body `filteredBody q i` in the filtered physical module
`filteredPhysical q (filteredBody q i)`.

All four fixed `` `project `` runtime import signatures are derived directly
from `retained_callIndex`, `ScheduleIndices`, and `PapCheckImports`, leaving
only the shifted `` `project `` declaration signature and the scheduled count
import signatures as explicit hypotheses. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem filteredPhysical_imports_eq
    (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).imports =
      (pairModule q).imports.toList.map FirTalos.importDecl :=
  rfl

private theorem retained_fixed_callIndex
    (q : Invocation) {op : Fir.Wasm.RuntimeOp} {idx : Nat}
    (hFixed : op ∈ [partialOp `project, .closureMatches `project 2 0,
      .closureMatches `project 2 1, fieldOp `project])
    (hSym : FirTalos.callIndex? q.symbolicModule (.runtime op) = some idx) :
    FirTalos.callIndex? (pairModule q) (.runtime op) = some idx :=
  (retained_callIndex q ((mem_pairModule_runtimeOperations_iff q op).mpr (.inl hFixed))).trans hSym

/-- In `filteredPhysical q b`, all four fixed `` `project `` runtime import
slots carried by `i : ScheduleIndices q` have physical signature
`[.i32] -> [.i32]`. -/
theorem filteredPhysical_proj_sigs
    (q : Invocation) (i : ScheduleIndices q) (b : Wasm.Program) :
    (filteredPhysical q b).funcSig? i.projMatch0 =
        some { params := [.i32], results := [.i32] } ∧
    (filteredPhysical q b).funcSig? i.projPartial =
        some { params := [.i32], results := [.i32] } ∧
    (filteredPhysical q b).funcSig? i.projMatch1 =
        some { params := [.i32], results := [.i32] } ∧
    (filteredPhysical q b).funcSig? i.projField =
        some { params := [.i32], results := [.i32] } := by
  have hImp := filteredPhysical_imports_eq q b
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact pairModule_funcSig?_closureMatches q hImp
      (retained_fixed_callIndex q (by simp) i.hProjMatch0)
  · exact pairModule_funcSig?_partialOp q hImp
      (retained_fixed_callIndex q (by simp) i.hProjPartial)
  · exact pairModule_funcSig?_closureMatches q hImp
      (retained_fixed_callIndex q (by simp) i.hProjMatch1)
  · exact pairModule_funcSig?_fieldOp q hImp
      (retained_fixed_callIndex q (by simp) i.hProjField)

/-- Full physical type checking of `filteredBody q i` in
`filteredPhysical q (filteredBody q i)` succeeds and ends in the exact return
transfer state matching `PairPhysicalEntryTypes.physical_entry_types`, given
only the shifted `` `project `` declaration signature and the scheduled count
import signatures. -/
theorem filteredPhysical_entry_types
    (q : Invocation) (i : ScheduleIndices q)
    (hProjDecl :
      (filteredPhysical q (filteredBody q i)).funcSig? (pairModule q).imports.size =
        some { params := [.i32, .i32], results := [.i32] })
    (hCounts :
      ∀ id ∈ i.counts,
        (filteredPhysical q (filteredBody q i)).funcSig? id =
          some { params := [.i32], results := [] }) :
    Wasm.Program.checkTypes (filteredPhysical q (filteredBody q i))
      [.i32, .i32, .i32, .i32] [.i32]
      [(1, some [.i32])] (filteredBody q i)
      { stack := [], initialized := [0, 1] } =
      .ok (some { stack := [], initialized := [3, 2, 0, 1],
                  unreachable := true, transfers := [0] }) := by
  let m := filteredPhysical q (filteredBody q i)
  let labels : List Wasm.LabelType := [(1, some [.i32])]
  obtain ⟨hMatch0, hPartial, hMatch1, hField⟩ :=
    filteredPhysical_proj_sigs q i (filteredBody q i)
  have hDispatch := physical_branch_types (m := m) (labels := labels) (init := [2, 0, 1])
    hMatch0 hPartial hMatch1 hField hProjDecl
    (physical_unreachable_types m ((0, some []) :: (0, some []) :: labels) [2, 0, 1])
    rfl rfl [.localGet 3, .localSet 3, .localGet 3, .ret]
  change Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
    ((([.localGet 0, .call i.projPartial, .localSet 2] ++
      i.counts.flatMap (fun id => [Wasm.Instruction.localGet 2, .call id])) ++
      pairDispatchTape i.projMatch0 i.projPartial i.projMatch1 i.projField
        (pairModule q).imports.size) ++
      [.localSet 3, .localGet 3, .ret])
    { stack := [], initialized := [0, 1] } = _
  rw [List.append_assoc, List.append_assoc,
    physical_capture_types hPartial,
    physical_count_types hCounts,
    pairDispatchTape, List.append_assoc]
  exact hDispatch.trans (physical_return_tail_types m labels)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

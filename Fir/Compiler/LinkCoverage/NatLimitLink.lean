import Fir.Compiler.LinkCoverage.NatLimit
import Fir.Compiler.LinkCoverage.LiteralFailure

/-!
# Where an oversized natural literal fails

The one-entry witness hits the resident allocation check while the first
rewrite plan is still probing its runtime operations. Encoding and the final
check of the byte length have not run at this point.
-/

namespace Fir.Compiler.LinkCoverageGeneral.NatLimit
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open LiteralFailure

def exports : Array Name := #[`main]
def policy (n : Nat) := closedReportPolicy (rawSource n) exports

def installed (n : Nat) : Fir.Wasm.Module :=
  { rawSource n with
    functions := #[fn n, ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]
    exports := #[`main, ResidentPanicReport.resetName]
    memory := some ResidentRuntime.residentMemory }

theorem lowered (n : Nat) (big : Concrete.maxImmediatePayload < n) :
    lowerWithTailCalls (program n) = .ok (rawSource n) ∧
    validateModule (rawSource n) = .ok () := by
  obtain ⟨acc,sup⟩ := admission (fun _ _ => (none : Option (Unit × Unit))) n big
  obtain ⟨raw, _, raw_ok, valid, _, _⟩ :=
    lowerWithTailCalls_ok_of_supported sup.1.1 (Coverage.accepted_program_names_unique acc)
  have heq := rawEq n raw_ok
  subst raw
  refine ⟨?_, valid⟩
  change Fir.Wasm.lower (program n) = .ok (rawSource n) at raw_ok
  rw [Coverage.lowerWithTailCalls_eq_of_valid raw_ok valid]
  rfl'

theorem prepared (n : Nat) : BinaryNames.prepare (rawSource n) = rawSource n := by
  have names : (bnTable (rawSource n)).isEmpty = true := by
    simp [bnTable, bnRegister, rawSource, fn, Fir.Compiler.LinkCoverage.main_binaryPlain]
  have loc : (rawSource n).functions.all bnFunctionLocalsPlain = true := by
    simp [rawSource, bnFunctionLocalsPlain, fn, uPlain, xPlain, bnInstrsLocalsPlain]
  simp [BinaryNames.prepare, names, loc]

theorem install (n : Nat) (big : Concrete.maxImmediatePayload < n) :
    ResidentPanicReport.installFunctions {capacity := floorReportBytes} (rawSource n) =
      .ok (installed n, floorReportDescriptor) ∧ validateModule (installed n) = .ok () := by
  have result := installFunctions_ok_of_valid_no_panic (lowered n big).2 rfl rfl
    (by intro i hi; simp [rawSource] at hi; subst i; exact ResidentPanicReport.isPanicImport_runtimeImport _ _)
    (by intro i hi; simp [rawSource] at hi; subst i; exact ⟨nofun,nofun,nofun⟩)
    (by intro f hf; simp [rawSource] at hf; subst f; simp only [fn] <;> decide +kernel)
    (by intro e he; simp [rawSource] at he; subst e; simp [mainString])
  exact ⟨result.1, result.2.1⟩

theorem specialized (n : Nat) (big : Concrete.maxImmediatePayload < n) :
    ResidentRelease.specializeCheckedDecrements (installed n) = installed n := by
  have ops : collectRuntimeOps (installed n).functions = #[op n] := by
    simpa only [Array.append_empty] using actual _ (op n) (install n big).2 rfl rfl #[] rfl
  have fs : (installed n).functions.map ResidentRelease.specializeCheckedDecrementFunction =
      (installed n).functions := Array.ext (by simp) fun i _ _ => by
        simp [ResidentRelease.specializeCheckedDecrementFunction_eq]
  simp only [ResidentRelease.specializeCheckedDecrements, fs, ops]
  rfl'

def failAt (limbs : Nat) : Source.CompileError :=
  .manifest s!"failed to internalize resident immediate Naturals: {repr (builderError limbs)}"

def failure (limbs : Nat) := reprStr (ResidentPanicReport.Error.linker (failAt limbs))

-- Evaluation distinguishes the rendered messages. The standard pretty printer is partial.
#guard failure firstOverflow != binaryTooLargeError
#guard failure UInt32.size != binaryTooLargeError

private def allocator := ResidentAllocator.functions 0

private def probeStage (n : Nat) : Fir.Wasm.Module :=
  { probeInput (op n) (installed n) with
    functions := skeletons (installed n) ++ #[probe (op n)] ++ allocator
    exports := (installed n).exports ++ ResidentAllocator.helperNames
    globals := #[rprHeapStartGlobal] }

private theorem single (n : Nat) : Single (op n) (installed n) :=
  ⟨rfl, rfl, rfl, by rfl'⟩

private theorem start (n : Nat) :
    let m := probeInput (op n) (installed n)
    let p := probeStage n
    rlApplyStep false .getObjTagNatAvailable m = .ok m ∧
    rlApplyStep false .readProjections m = .ok m ∧
    rlApplyStep false .allocator m = .ok p ∧
    rlApplyStep false .closureProjections p = .ok p ∧
    rlApplyStep false .closureMatches p = .ok p := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl'

private theorem alloc (n : Nat) :
    (probeStage n).functions.any (·.name == ResidentAllocator.allocateName) = true := by
  change ((skeletons (installed n) ++ #[probe (op n)]) ++ allocator).any _ = _
  rw [Array.any_append]
  exact Bool.or_eq_true_iff.mpr (.inr (by decide +kernel))

private theorem constructors (n : Nat) : rlApplyStep false .constructors (probeStage n) =
    .ok (probeStage n) := by
  let p := probeStage n
  change rlApplyStep false .constructors p = .ok p
  let ns : Std.HashMap RuntimeOp Name := Std.HashMap.emptyWithCapacity 0
  let rwMap := fun f : Function => { f with body := f.body.map (Instruction.mapCalls id ns.get?) }
  have eq : p.functions.map rwMap = p.functions :=
    Array.ext (by simp) fun i _ _ => by
      rw [Array.getElem_map]
      exact emptyCalls ns (by simp [ns]) _
  let ops := updateRuntimeOps p.runtimeOperations #[] #[]
  have idle : ops = p.runtimeOperations := by
    unfold ops updateRuntimeOps
    rw [collectRuntimeOpsFrom_eq_of_noRuntimeOp _ _ (by simp)]
    rw [Array.filter_eq_self]
    intro o _
    simp
  let out := fun fns : Array Function => ({ p with
    functions := fns
    imports := ops.mapIdx runtimeImport ++ p.imports.filter (·.operation?.isNone)
    runtimeOperations := ops } : Fir.Wasm.Module)
  have noChange : out p.functions = p := by unfold out; rw [idle]; rfl'
  have mem : (p.memory == some ResidentRuntime.residentMemory) = true := by rfl'
  have installedAllocator : p.functions.any (·.name == ResidentAllocator.allocateName) = true := alloc n
  have zero : p.runtimeOperations.filter ResidentConstructor.isConstructor = #[] := by rfl'
  unfold rlApplyStep rlTransform ResidentConstructor.internalizeConstructors
  simp only [installedAllocator, mem, Bool.false_eq_true, ↓reduceIte, zero, Array.mapM_eq_mapM_toList,
    List.toList_toArray, List.zipIdx_nil, List.mapM_nil, Bind.bind, Except.bind, Functor.map,
    Except.map, pure, Except.pure, Array.foldlM_empty,
    Array.map_empty, Array.size_empty, Except.mapError]
  change Except.ok (ε := Source.CompileError) (out (p.functions.map rwMap)) = _
  rw [eq,noChange]

private theorem rejectLiteral (n : Nat) (big : Concrete.maxImmediatePayload < n)
    (count : firstOverflow ≤ (Concrete.naturalLimbs n).length) :
    rlApplyStep false .immediateNaturals (probeStage n) = .error (failAt (Concrete.naturalLimbs n).length) := by
  have yes : ResidentLiteral.isNaturalLiteral (op n) = true := by
    simp [op, ResidentLiteral.isNaturalLiteral, ResidentLiteral.isBigNatural, big]
  have ops : (probeStage n).runtimeOperations.filter ResidentLiteral.isNaturalLiteral = #[op n] := by
    change (#[op n] : Array RuntimeOp).filter _ = _
    simp [yes]
  have rejected := LiteralFailure.reject ResidentLiteral.isNaturalLiteral ops rfl (alloc n)
    (by rfl') (by rfl') (by rfl') (overflowAt n big count 0)
  unfold rlApplyStep rlTransform ResidentLiteral.internalizeImmediateNaturals
  simp only [rejected]
  rfl

private theorem planFailure (n : Nat) (big : Concrete.maxImmediatePayload < n)
    (count : firstOverflow ≤ (Concrete.naturalLimbs n).length) :
    rlApplyStepsPlanned (installed n).functions.size (policy n).steps.toList #[] (installed n) =
      .error (failAt (Concrete.naturalLimbs n).length) := by
  have one : rlApplyPersistentPlan first (installed n) = .error (failAt (Concrete.naturalLimbs n).length) := by
    apply (single n).fail _ (by rfl)
    obtain ⟨a,b,c,d,e⟩ := start n
    simp only [first, List.toList_toArray, rlApplySteps, a, b, c, d, e, constructors,
      rejectLiteral n big count, Bind.bind, Except.bind]
  unfold policy
  rw [applyStepsPlanned_closedApp_split]
  have noG : (rawSource n).runtimeOperations.contains .getTag = false := by rfl'
  have noS : (rawSource n).runtimeOperations.contains .isShared = false := by rfl'
  simp only [noG, noS, Bool.false_eq_true, ↓reduceIte, Array.empty_append]
  unfold first at one
  rw [one]
  rfl

theorem compile_overflow (n : Nat) (big : Concrete.maxImmediatePayload < n)
    (count : firstOverflow ≤ (Concrete.naturalLimbs n).length) :
    compileBinaryArtifact (program n) exports =
      .error (failure (Concrete.naturalLimbs n).length) := by
  exact LiteralFailure.propagate (by decide +kernel) (lowered n big).1 (prepared n)
    (install n big).1 (install n big).2 (by rfl') (by rfl') (by rfl') rfl
    (specialized n big) rfl (by rfl') (planFailure n big count)

/-- Every overflowing limb count occurs in an admitted source. The error reaches
the backend before export lookup, including when the count itself overflows. -/
theorem admitted_failure {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi))
    (k : Nat) (over : firstOverflow ≤ k) :
    ∃ n, (Concrete.naturalLimbs n).length = k ∧
      Accepted (source n) `main ∧ (binaryBackend lookup).Supported (program n) exports ∧
      `main ∈ exports ∧ (binaryBackend lookup).compile (program n) exports =
        .error (failure k) := by
  obtain ⟨n, big, count⟩ := limb_counts (k - 1)
  have size : (Concrete.naturalLimbs n).length = k :=
    count.trans (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ firstOverflow) over))
  obtain ⟨acc, sup⟩ := admission lookup n big
  refine ⟨n, size, acc, sup, by simp [exports], ?_⟩
  have high : firstOverflow ≤ (Concrete.naturalLimbs n).length := by rw [size]; exact over
  simp only [binaryBackend, compile_overflow n big high, size, Bind.bind, Except.bind]

end Fir.Compiler.LinkCoverageGeneral.NatLimit

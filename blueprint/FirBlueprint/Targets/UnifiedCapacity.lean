import FirBlueprint.Targets.UnifiedMeasuredExecution

/-! A single compiled entry with a runtime choice of Array capacity.
Its first push separates successful validation from in-place eligibility. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ArrayFragment
open private emptyDecl pushDecl sizeDecl param letValue from FirBlueprint.Targets.ArrayFragmentPreservation
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.Capacity

def entry : Name := `pushCapacity

def body : LCNF.Code .impure :=
  letValue `empty (.fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`capacity⟩]) <|
  letValue `pushed (.fap ``Array.push #[.erased, .fvar ⟨`empty⟩, .fvar ⟨`capacity⟩]) <|
  letValue `length (.fap ``Array.size #[.erased, .fvar ⟨`pushed⟩]) <|
  .return ⟨`length⟩

def decl : LCNF.Decl .impure :=
  { name := entry, type := LCNF.ImpureType.tobject, inlineAttr? := none, levelParams := [],
    params := #[param `capacity], value := .code body }

def program : ImpureProgram := ⟨#[decl, emptyDecl, pushDecl, sizeDecl]⟩

theorem admitted : UnifiedProgram program entry := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

def args (capacity : UInt64) : Array Value := #[.object (.tagged capacity)]

def final (capacity : UInt64) : RuntimeState :=
  let item := Value.object (.tagged capacity)
  let array := Value.object (.heap 0)
  { heap := [(0, semanticArrayCell #[item] capacity.toNat)]
    nextLocation := 1
    trace := #[
      ⟨``Array.emptyWithCapacity, #[.erased, item], array⟩,
      ⟨``Array.push, #[.erased, array, item], array⟩,
      ⟨``Array.size, #[.erased, array], .object (.tagged 1)⟩] }

/-- In nonzero capacity a single push fits. Exactly one Array is allocated,
the pushed value is the original capacity and the returned size is one. -/
theorem onePush {capacity : UInt64} (positive : 0 < capacity.toNat) :
    UnifiedExecutionBudget program [] {} [(⟨`capacity⟩, .object (.tagged capacity))]
      body (final capacity) (.returned (.object (.tagged 1))) (residentArrayAllocationBytes capacity.toNat) := by
  let item := Value.object (.tagged capacity)
  let array := Value.object (.heap 0)
  let before : RuntimeState :=
    { heap := [(0, semanticArrayCell #[] capacity.toNat)], nextLocation := 1,
      trace := #[⟨``Array.emptyWithCapacity, #[.erased, item], array⟩] }
  let after : RuntimeState :=
    { before with
      heap := [(0, semanticArrayCell #[item] capacity.toNat)]
      trace := before.trace.push ⟨``Array.push, #[.erased, array, item], array⟩ }
  have empty : LiveArray before 0 (semanticArrayCell #[] capacity.toNat) #[] capacity.toNat :=
    ⟨rfl, rfl, rfl, Nat.zero_le _⟩
  have pushed : LiveArray after 0 (semanticArrayCell #[item] capacity.toNat) #[item] capacity.toNat :=
    ⟨rfl, rfl, rfl, positive⟩
  refine .letBind (tailBytes := 0)
    (.arrayExternal (target := emptyDecl) (op := .emptyWithCapacity) rfl (by cbv) rfl rfl rfl
      (.empty (.tagged capacity))) ?_
  refine .letBind (tailBytes := 0)
    (.arrayExternal (target := pushDecl) (op := .push) rfl (by cbv) rfl rfl rfl
      (.push (item := item) empty rfl rfl positive rfl)) ?_
  refine .letBind (tailBytes := 0)
    (.arrayExternal (target := sizeDecl) (op := .size) rfl (by cbv) rfl rfl rfl (.size pushed)) ?_
  exact .ret (lookup_bind_self ..)

/-- At zero capacity the source grows the Array, invalidating the first
location and allocating a two-slot receiver at the next location. -/
def grown : RuntimeState :=
  let zero := Value.object (.tagged 0)
  let old := Value.object (.heap 0)
  let fresh := Value.object (.heap 1)
  { heap := [(1, semanticArrayCell #[zero] 2), (0, { semanticArrayCell #[] 0 with rc := 0, live := false })]
    nextLocation := 2
    trace := #[
      ⟨``Array.emptyWithCapacity, #[.erased, zero], old⟩,
      ⟨``Array.push, #[.erased, old, zero], fresh⟩,
      ⟨``Array.size, #[.erased, fresh], .object (.tagged 1)⟩] }

set_option maxRecDepth 8192 in
theorem zeroReturns :
    runProgram 12 validationExternals program entry (args 0) {} =
      .done (ReturnedObservation grown (.object (.tagged 1))) := by cbv

open private FirBlueprint.Targets.CoreFragment.emptyStore from FirBlueprint.Targets.CoreFragmentPreservation

def initial : Wasm.Store Host :=
  { FirBlueprint.Targets.CoreFragment.emptyStore with
    host := { FirBlueprint.Targets.CoreFragment.emptyStore.host with externals := unifiedProvider } }

/-- The first 1024 bytes are reserved, the Array header occupies 32 bytes,
and each slot occupies eight. This is a bound on the model's address space. -/
theorem budget_iff (capacity : Nat) :
    initial.host.runtime.heap.AddressSpaceBudget (residentArrayAllocationBytes capacity) ↔
      capacity ≤ 536870780 := by
  have size : residentArrayAllocationBytes capacity = 32 + 8 * capacity := by
    change ((32 + 8 * capacity + 7) / 8) * 8 = _
    omega
  rw [size]
  constructor
  · intro budget
    have le := budget.endWithinAddressSpace
    change 1024 + (32 + 8 * capacity) ≤ 4294967296 at le
    omega
  · intro le
    refine ⟨by decide +kernel, ?_⟩
    change 1024 + (32 + 8 * capacity) ≤ 4294967296
    omega

private theorem immediate {capacity : UInt64} (fits : capacity.toNat ≤ 536870780) :
    capacity.toNat ≤ maxImmediatePayload := by
  unfold maxImmediatePayload
  omega

/-- One successful compilation covers the entire positive capacity range
of the initial heap. The size result is fixed while the input, allocated
Array and external trace all vary with the requested capacity. -/
theorem onePushAllCapacities :
    ∃ symbolic target hosts, lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ (capacity : UInt64), 0 < capacity.toNat → ∀ fits : capacity.toNat ≤ 536870780,
        (∃ limit, ∀ fuel ≥ limit, runProgram fuel validationExternals program entry (args capacity) {} =
          .done (ReturnedObservation (final capacity) (.object (.tagged 1)))) ∧
        ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial
          [physicalOfLane (.word32 (Word32.encodeImmediate capacity.toNat (immediate fits)))]
          (RefinedReturnPost (final capacity) (.object (.tagged 1)) .tobject []) := by
  obtain ⟨sym, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution (decl := decl) (body := body) (paramKinds := #[.tobject])
      (resultKind := .tobject) admitted rfl rfl (by decide) (by cbv) (by cbv)
  refine ⟨sym, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro capacity positive fits
  have state : ExecutionState unifiedProvider {} initial (initialWitness #[] #[])
      (residentArrayAllocationBytes capacity.toNat) :=
    ⟨ConcreteRuntimeRel.moduleInitial #[] #[] [], by simp [FirBlueprint.Targets.CoreFragment.AllObjectFields],
      rfl, rfl, ⟨rfl, rfl⟩, (budget_iff _).mpr fits⟩
  exact agree (args := args capacity)
    (physical := [physicalOfLane (.word32 (Word32.encodeImmediate capacity.toNat (immediate fits)))])
    state rfl (.cons (.word32 (.tobject (.tagged (.immediate capacity (immediate fits))))) .nil)
    (onePush positive)

set_option maxRecDepth 8192 in
/-- The first four advances reach the push. Its input violates the
spare-slot rule, independently of any later steps. -/
theorem zeroRejected {fuel : Nat} (enough : 5 ≤ fuel) :
    measuredProgram fuel program entry (args 0) {} = none := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le enough
  rw [Nat.add_comm]
  cbv

theorem zeroUnsafe {fuel reserve : Nat} (enough : 5 ≤ fuel) :
    ¬SafeInvocation fuel reserve program entry (args 0) {} := by
  intro safe
  obtain ⟨_, _, measured⟩ := (SourceMeter.safe_iff localCharge?_exact).mp safe
  cases (zeroRejected enough).symm.trans measured

/-- Returning successfully under validation alone does not imply a
unified derivation, even allowing a different final state and result. -/
theorem zeroNoDerivation {runtime value bytes} (small : bytes < UInt32.size) :
    ¬UnifiedExecutionBudget program [] {} [(⟨`capacity⟩, .object (.tagged 0))]
      body runtime (.returned value) bytes := by
  intro execution
  obtain ⟨_, _, steps, terminal⟩ := execution.entryCharged (decl := decl) (name := entry)
    (args := args 0) admitted rfl rfl (by decide) rfl small
  have measured := steps.finished localCharge?_exact terminal (steps.count_lt_of_done zeroReturns)
  exact zeroUnsafe (fuel := 12) (reserve := bytes) (by decide)
    ((SourceMeter.sufficient_iff localCharge?_exact measured).mpr (Nat.le_refl _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem positiveRun {capacity : UInt64} (positive : 0 < capacity.toNat)
    (fits : capacity.toNat ≤ 536870780) :
    runProgram 12 validationExternals program entry (args capacity) {} =
      .done (ReturnedObservation (final capacity) (.object (.tagged 1))) := by
  have limit : ¬4294967295 < capacity.1.1.1 := by change ¬4294967295 < capacity.toNat; omega
  cbv
  rw [ite_eq_right limit]
  cbv
  rw [ite_eq_left (show 0 < capacity.1.1.1 from positive)]
  cbv
  rw [ite_eq_right (show ¬capacity.1.1.1 < 1 from Nat.not_lt_of_ge positive)]
  cbv

/-- For every capacity in the initial address range, validation succeeds
at 12 fuel. The exact conditions for safety concern both the argument and
the allocation reserve. -/
theorem capacityBoundary (capacity : UInt64) (fits : capacity.toNat ≤ 536870780)
    {fuel reserve : Nat} (enough : 12 ≤ fuel) :
    (∃ result, runProgram fuel validationExternals program entry (args capacity) {} =
      .done (ReturnedObservation result (.object (.tagged 1)))) ∧
    (SafeInvocation fuel reserve program entry (args capacity) {} ↔
      0 < capacity.toNat ∧ residentArrayAllocationBytes capacity.toNat ≤ reserve) := by
  by_cases positive : 0 < capacity.toNat
  · have done := SourceFuel.done_mono (positiveRun positive fits) enough
    refine ⟨⟨_, done⟩, ?_⟩
    have small : residentArrayAllocationBytes capacity.toNat < UInt32.size := by
      have budget := ((budget_iff _).mpr fits).endWithinAddressSpace
      change 1024 + residentArrayAllocationBytes capacity.toNat ≤ UInt32.size at budget
      omega
    obtain ⟨_, _, steps, terminal⟩ := (onePush positive).entryCharged (decl := decl) (name := entry)
      (args := args capacity) admitted rfl rfl (by decide) rfl small
    have measured := steps.finished localCharge?_exact terminal (steps.count_lt_of_done done)
    exact (SourceMeter.sufficient_iff localCharge?_exact measured).trans (and_iff_right positive).symm
  · have eq : capacity = 0 := UInt64.toNat_inj.mp (show capacity.toNat = 0 by omega)
    subst capacity
    exact ⟨⟨_, SourceFuel.done_mono zeroReturns enough⟩, iff_of_false
      (zeroUnsafe (by omega)) (fun h => positive h.1)⟩

end FirBlueprint.Targets.UnifiedFragment.Capacity

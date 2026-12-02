import FirBlueprint.Targets.ReuseFragmentTrackedLowering
import FirBlueprint.Targets.ReuseFragmentPreservation
import FirTalos.ConcreteReuseCapacityCorrectness

/-! Local constructor allocation makes the production reuse check applicable. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Correctness FirTalos.Concrete
open FirBlueprint.Contracts.ReuseFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.ReuseFragment

/-- A successful reuse of a capacity-related retained token spends zero
constructor bytes. This keeps the entire incoming address-space budget
available to the continuation. -/
theorem trackedReuseRetainedHostBudget
    {initial final : Wasm.Store Host} {witness : RefinementWitness} {runtime : RuntimeState}
    {bytes available location : Nat} {token : Word32} {info : LCNF.CtorInfo}
    {fieldKinds : Array AbiKind} {updateHeader : Bool}
    {args results : List Wasm.Value} {fields : List Word32}
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (tracked : ReuseCapacityValueRel initial.host.runtime.heap witness (.retainedAtLeast available)
      .reuseToken (.word32 token) (.reuseToken (some location)))
    (budget : initial.host.runtime.heap.AddressSpaceBudget bytes)
    (arity : args.length = fieldKinds.size + 1)
    (decoded : decodeReuseWords args = .ok (token, fields))
    (stepped : reuseStep info updateHeader fieldKinds .tobject initial args = .Return results final) :
    final.host.runtime.heap.heapCursor = initial.host.runtime.heap.heapCursor ∧
      final.host.runtime.heap.AddressSpaceBudget bytes := by
  have mapped := valueRel_reuseToken_some_mapped tracked.valueRelated
  have address := runtimeRelated.heap.witnessWellFormed.locationHeap location token mapped
  have nonzero : (token == Word32.zero) = false := by
    change (token.value == 0) = false
    apply beq_eq_false_iff_ne.mpr
    intro zero
    simp [Word32.classify, zero] at address
  simp only [reuseStep, arity, ↓reduceIte, decoded, clearFailure] at stepped
  change (match reuseObject initial.host.runtime.heap token info updateHeader fields.toArray with
    | .ok (heap, word) => .Return [.i32 (UInt32.ofNat word.value)] (replaceHeap (clearFailure initial) heap)
    | .error failure => trap (clearFailure initial) (.runtime failure.toTrap)) =
      Wasm.HostResult.Return results final at stepped
  cases operation : reuseObject initial.host.runtime.heap token info updateHeader fields.toArray with
  | error failure => simp [operation, trap] at stepped
  | ok pair =>
    rcases pair with ⟨heap, word⟩
    simp only [operation, Wasm.HostResult.Return.injEq] at stepped
    rw [← stepped.2]
    have cursor := reuseObject_nonzero_preserves_heapCursor nonzero operation
    exact ⟨cursor, budget.of_heapCursor_eq cursor⟩

end FirBlueprint.Targets.ReuseFragment

namespace FirBlueprint.Targets.ReuseFragment.Examples

open private parameter bindLet declaration someInfo noneInfo pairInfo
  from FirBlueprint.Targets.ReuseFragmentAcceptance

private abbrev obj := LCNF.ImpureType.tobject

def trackedOptionEntry : Name := `trackedOptionReuse

private def trackedOptionBody : LCNF.Code .impure :=
  let cell : FVarId := ⟨`cell⟩
  bindLet `cell (.ctor someInfo #[.fvar ⟨`input⟩]) <|
  .cases ⟨``Option, obj, cell, #[
    .ctorAlt someInfo (bindLet `x (.oproj 0 cell) <|
      .inc ⟨`x⟩ 1 true false <|
      bindLet `slot (.reset 1 cell) <|
      bindLet `one (.lit (.nat 1)) <|
      bindLet `y (.fap ``Nat.add #[.fvar ⟨`x⟩, .fvar ⟨`one⟩]) <|
      .dec ⟨`x⟩ 1 true false none <|
      bindLet `out (.reuse ⟨`slot⟩ someInfo true #[.fvar ⟨`y⟩]) <|
      .return ⟨`out⟩),
    .default (bindLet `none (.ctor noneInfo #[]) <| .return ⟨`none⟩)]⟩

def trackedOptionProgram : ImpureProgram :=
  ⟨#[declaration trackedOptionEntry #[parameter `input] (.code trackedOptionBody),
    declaration ``Nat.add #[parameter `left, parameter `right]
      (.extern { entries := [.standard `all "lean_nat_add"] })]⟩

def trackedPairEntry : Name := .num .anonymous 1

private def keepPairName : Name := .num .anonymous 2

private def trackedPairBody : LCNF.Code .impure :=
  let cell : FVarId := ⟨`cell⟩
  let fields : Array (LCNF.Arg .impure) := #[.fvar ⟨`right⟩, .fvar ⟨`left⟩]
  bindLet `cell (.ctor pairInfo #[.fvar ⟨`a⟩, .fvar ⟨`b⟩]) <|
  bindLet `left (.oproj 0 cell) <|
  bindLet `right (.oproj 1 cell) <|
  .inc ⟨`left⟩ 1 true false <|
  .inc ⟨`right⟩ 1 true false <|
  .cases ⟨``Bool, obj, ⟨`shared⟩, #[
    .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }
      (bindLet `alias (.fap keepPairName #[.fvar cell]) <|
        .inc cell 1 true false <|
        bindLet `sharedSlot (.reset 2 cell) <|
        bindLet `fresh (.reuse ⟨`sharedSlot⟩ pairInfo true fields) <|
        .dec ⟨`alias⟩ 1 true false none <|
        .return ⟨`fresh⟩),
    .default (bindLet `uniqueSlot (.reset 2 cell) <|
      bindLet `retained (.reuse ⟨`uniqueSlot⟩ pairInfo true fields) <|
      .return ⟨`retained⟩)]⟩

def trackedPairProgram : ImpureProgram :=
  ⟨#[declaration trackedPairEntry #[parameter `shared, parameter `a, parameter `b]
      (.code trackedPairBody),
    declaration keepPairName #[parameter `pair] (.code (.return ⟨`pair⟩))]⟩

theorem trackedOptionSource :
    TrackedReuseProgram trackedOptionProgram trackedOptionEntry ∧
      CanonicalReuseProgram trackedOptionProgram := by
  constructor <;> decide +kernel

theorem trackedPairSource :
    TrackedReuseProgram trackedPairProgram trackedPairEntry ∧
      CanonicalReuseProgram trackedPairProgram := by
  constructor <;> decide +kernel

open private nat ctorCell immediate fixtureBase ConcreteReuseObservation observeConcreteReuse
  ConcreteReuseObservation.mk from FirBlueprint.Targets.ReuseFragmentPreservation

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 1000000

private def optionFinal : RuntimeState :=
  { heap := [(0, ctorCell someInfo #[nat 8])]
    nextLocation := 1
    trace := #[{ name := ``Nat.add, args := #[nat 7, nat 1], result := nat 8 }] }

/-- The option returns location zero containing `some 8`. Its source cursor
advanced only for the initial constructor. -/
theorem trackedOptionSourceExecution :
    ExecEvaluates validationExternals
      (initialState trackedOptionProgram trackedOptionEntry #[nat 7])
      (ReturnedObservation optionFinal (.object (.heap 0))) := by
  apply run_done_sound _ _ 32
  cbv

private def pairFinal (shared : Bool) : RuntimeState :=
  { heap := if shared then
      [(1, ctorCell pairInfo #[nat 11, nat 7]),
        (0, { ctorCell pairInfo #[nat 7, nat 11] with rc := 0, live := false })]
      else [(0, ctorCell pairInfo #[nat 11, nat 7])]
    nextLocation := if shared then 2 else 1 }

/-- The shared path returns a fresh pair and releases the alias after reuse.
The original cell retains its field order. The unique path returns the
original location with its fields swapped. -/
theorem trackedPairSourceExecution (shared : Bool) :
    ExecEvaluates validationExternals
      (initialState trackedPairProgram trackedPairEntry
        #[nat (if shared then 1 else 0), nat 7, nat 11])
      (ReturnedObservation (pairFinal shared) (.object (.heap (if shared then 1 else 0)))) := by
  apply run_done_sound _ _ 40
  cases shared <;> cbv

/-- The locally allocated option's retained address is reused with zero
constructor bytes, with the new natural installed in its object field. -/
theorem trackedOptionReuseRuntime :
    observeConcreteReuse someInfo #[immediate 7] #[immediate 8] false =
      .ok (ConcreteReuseObservation.mk fixtureBase fixtureBase fixtureBase 0 1
        [immediate 8] [immediate 8]) :=
  optionInPlaceIncUniqueRuntime

/-- The unique pair swap reuses its address. At rc two, reset leaves the
original pair at rc one, and reuse allocates a fresh pair. -/
theorem trackedPairReuseRuntime (shared : Bool) :
    observeConcreteReuse pairInfo #[immediate 7, immediate 11] #[immediate 11, immediate 7]
      shared = .ok (ConcreteReuseObservation.mk fixtureBase
        (if shared then 0 else fixtureBase)
        (if shared then fixtureBase + constructorAllocationBytes pairInfo else fixtureBase)
        (if shared then constructorAllocationBytes pairInfo else 0)
        1
        (if shared then [immediate 7, immediate 11] else [immediate 11, immediate 7])
        [immediate 11, immediate 7]) := by
  cases shared
  · exact pairSwapInPlaceRuntime
  · cbv

end FirBlueprint.Targets.ReuseFragment.Examples

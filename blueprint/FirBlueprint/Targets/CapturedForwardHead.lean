import FirBlueprint.Targets.CapturedSumSpine
import FirBlueprint.Targets.ResidentSharedSum

/-! A source heap whose dangling head becomes readable during recursion.
This heap cannot satisfy the concrete relation. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Correctness FirTalos.Concrete FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private FirBlueprint.Targets.CoreFragment.Examples.findCellListed from FirBlueprint.Targets.CoreFragmentPreservation
open FirBlueprint.Targets.ResidentSharedSum
open private Body addHead addLarge from FirBlueprint.Targets.ResidentSharedSum
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ForwardHead

private def cons (head rest : Value) : HeapCell :=
  { object := .ctor ⟨1, #[head, rest], #[], []⟩ }

/-- The outer head points at the next free location. -/
def start (n : Nat) : RuntimeState :=
  { heap := [(0, cons (ptr 3) (ptr 1)), (1, cons (ptr 2) (.object (.tagged 0))),
       (2, { object := .natural n })]
    nextLocation := 3 }

theorem fresh (n : Nat) :
    ∀ l c, findCell? (start n).heap l = some c → l < (start n).nextLocation := by
  intro l c found
  have member := FirBlueprint.Targets.CoreFragment.Examples.findCellListed found
  simp [start] at member
  change l < 3
  rcases member with rfl | rfl | rfl <;> decide

theorem rejected (n : Nat) :
    SumSpine.read? (start n) (ptr 0) = none ∧ ¬ HeadsBefore (start n) ∧
    ∀ heap w, ¬ LiveHeapRel heap w (start n) := by
  have bad : ¬ HeadsBefore (start n) := fun below =>
    Nat.lt_irrefl 3 (below (ptr 0) 3 rfl)
  exact ⟨rfl, bad, fun _ _ related => bad (headsBefore related)⟩

def finish (n : Nat) : RuntimeState :=
  { heap := [(4, { object := .natural (n + n) }),
       (3, { object := .natural n, rc := 0, live := false })] ++ (start n).heap
    nextLocation := 5
    trace := #[⟨``Nat.add, #[ptr 2, .object (.tagged 0)], ptr 3⟩,
      ⟨``Nat.add, #[ptr 3, ptr 3], ptr 4⟩] }

private def middle (n : Nat) : RuntimeState :=
  { start n with
    heap := (3, { object := .natural n }) :: (start n).heap
    nextLocation := 4
    trace := #[⟨``Nat.add, #[ptr 2, .object (.tagged 0)], ptr 3⟩] }

/-- In the inner addition, adding zero to a large natural allocates
location 3. The outer addition then reads its two operands there. -/
theorem returns_iff {n fuel obs} (large : maxTaggedPayload < n) :
    runProgram fuel validationExternals capturedListSum ``sourceListSum #[ptr 0] (start n) =
      .done obs ↔ 27 ≤ fuel ∧ obs = ReturnedObservation (finish n) (ptr 4) := by
  let zero := Value.object (.tagged 0)
  have nil : Body (start n) zero (start n) zero 0 0 :=
    CountedRC.caseOf ⟨_, 0, rfl, rfl, rfl⟩ (.literal (n := 0) rfl (.ret (lookup_bind_self ..)))
  have one : Body (start n) (ptr 1) (middle n) (ptr 3) (sumBytes [n]) 1 := by
    refine addHead rfl rfl rfl nil (.heap 2 _ n rfl rfl) (.tagged 0) large ?_
    erw [addLarge _ _ _ _ large]
    rfl
  have twice : maxTaggedPayload < n + n := by omega
  have both : Body (start n) (ptr 0) (finish n) (ptr 4) (sumBytes [n, n]) 2 := by
    refine addHead rfl rfl rfl one (.heap 3 _ n rfl rfl) (.heap 3 _ n rfl rfl) twice ?_
    erw [addLarge _ _ _ _ twice]
    rfl
  unfold Body at both
  exact both.run_iff sumDecl.findDecl sumDecl.body (by decide) rfl

end FirBlueprint.Targets.CapturedRealAlgorithms.ForwardHead

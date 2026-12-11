import FirBlueprint.Targets.ResidentListAgreement

/-! A trace of the captured recursive sum with a shared bignum operand. -/

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Correctness
open FirBlueprint.Targets.CapturedRealAlgorithms
open FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
open FirBlueprint.Targets.UnifiedFragment.Captures
open private codeOf evalOne evalTwo from FirBlueprint.Targets.CoreFragmentPreservation
open FirTalos.Concrete FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private counted from FirBlueprint.Targets.CapturedMeasured
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.ResidentSharedSum

def ptr (i : Nat) : Value := .object (.heap i)

private def cons (head next : Value) : HeapCell :=
  { object := .ctor { tag := 1, objectFields := #[head, next], usizeFields := #[], scalarFields := [] } }

/-- The two last cons cells share one natural at location 146. The
locations of the four inputs correspond to byte addresses divided by eight. -/
def start (n : Nat) : RuntimeState :=
  { heap := [(128, cons (tagged 1) (ptr 134)), (134, cons (ptr 146) (ptr 140)),
      (140, cons (ptr 146) (tagged 0)), (146, { object := .natural n })]
    nextLocation := 147 }

def finish (n : Nat) : RuntimeState :=
  { heap := [(149, { object := .natural (1 + (n + n)) }),
      (148, { object := .natural (n + n), rc := 0, live := false }),
      (147, { object := .natural n, rc := 0, live := false })] ++ (start n).heap
    nextLocation := 150
    trace := #[⟨``Nat.add, #[ptr 146, tagged 0], ptr 147⟩,
      ⟨``Nat.add, #[ptr 146, ptr 147], ptr 148⟩,
      ⟨``Nat.add, #[tagged 1, ptr 148], ptr 149⟩] }

private def Body (runtime : RuntimeState) (input : Value) (final : RuntimeState)
    (value : Value) (bytes length : Nat) : Prop :=
  CountedRC capturedListSum runtime [(sumDecl.params[0].fvarId, input)] (codeOf sumDecl)
    final value bytes (11 * length + 3)

private theorem addHead {runtime current final : RuntimeState}
    {input tail head partialValue : Value} {x y bytes length : Nat}
    (tag : getTag runtime input = .ok 1)
    (first : getObjectField runtime input 0 = .ok head)
    (second : getObjectField runtime input 1 = .ok tail)
    (recursive : Body runtime tail current partialValue bytes length)
    (left : NatArgument current head x)
    (right : NatArgument current partialValue y)
    (large : maxTaggedPayload < x + y)
    (released : decValue (NatFragment.additionRuntime current head partialValue (x + y))
       partialValue 1 true = .ok final) :
    Body runtime input final (ptr current.nextLocation) (bytes + naturalAllocationBytes (x + y))
      (length + 1) := by
  unfold Body at *
  refine .caseOf ⟨_, 1, rfl, tag, rfl⟩ (.proj rfl rfl first (.proj rfl rfl second ?_))
  refine .call (ticks := 5) (bytes := naturalAllocationBytes (x + y)) (target := sumDecl)
    rfl (evalOne rfl) sumDecl.findDecl rfl (by decide) rfl recursive ?_
  refine .add (bytes := 0) (target := sumAddDecl) rfl (evalTwo rfl rfl) sumAddDecl.findDecl
    rfl rfl left right (.dec rfl released (.ret ?_))
  rw [lookup_bind_self]
  simp [literal, Nat.not_le.mpr large, alloc, ptr]

private def first (n : Nat) : RuntimeState :=
  { start n with
    heap := (147, { object := .natural n }) :: (start n).heap
    nextLocation := 148
    trace := #[⟨``Nat.add, #[ptr 146, tagged 0], ptr 147⟩] }

private def second (n : Nat) : RuntimeState :=
  { first n with
    heap := (148, { object := .natural (n + n) }) ::
      (147, { object := .natural n, rc := 0, live := false }) :: (start n).heap
    nextLocation := 149
    trace := (first n).trace.push ⟨``Nat.add, #[ptr 146, ptr 147], ptr 148⟩ }

private theorem addLarge (runtime : RuntimeState) (x y : Value) (n : Nat)
    (large : maxTaggedPayload < n) :
    NatFragment.additionRuntime runtime x y n =
      { runtime with
        heap := (runtime.nextLocation, { object := .natural n }) :: runtime.heap
        nextLocation := runtime.nextLocation + 1
        trace := runtime.trace.push ⟨``Nat.add, #[x, y], ptr runtime.nextLocation⟩ } := by
  simp only [NatFragment.additionRuntime, semanticExternalRuntimeAfter,
    semanticNaturalExternalResponse, literal, Nat.not_le.mpr large, ↓reduceIte]
  rfl

private theorem sharedBody {n : Nat} (big : maxTaggedPayload < n) :
    Body (start n) (ptr 128) (finish n) (ptr 149) (sumBytes [1, n, n]) 3 := by
  have nil : Body (start n) (tagged 0) (start n) (tagged 0) 0 0 :=
    CountedRC.caseOf ⟨_, 0, rfl, rfl, rfl⟩ (.literal (n := 0) rfl (.ret (lookup_bind_self ..)))
  have one : Body (start n) (ptr 140) (first n) (ptr 147) (sumBytes [n]) 1 := by
    refine addHead rfl rfl rfl nil (.heap 146 _ n rfl rfl) (.tagged 0) big ?_
    erw [addLarge _ _ _ _ big]
    rfl
  have twice : maxTaggedPayload < n + n := by omega
  have two : Body (start n) (ptr 134) (second n) (ptr 148) (sumBytes [n, n]) 2 := by
    refine addHead rfl rfl rfl one (.heap 146 _ n rfl rfl) (.heap 147 _ n rfl rfl) twice ?_
    erw [addLarge _ _ _ _ twice]
    rfl
  have answer : maxTaggedPayload < 1 + (n + n) := by omega
  refine addHead rfl rfl rfl two (.tagged 1) (.heap 148 _ (n + n) rfl rfl) answer ?_
  erw [addLarge _ _ _ _ answer]
  rfl

/-- Three distinct allocations. The sum is computed from right to left,
so the two intermediate cells hold n and n+n. -/
def bytes (n : Nat) : Nat :=
  naturalAllocationBytes n + naturalAllocationBytes (n + n) + naturalAllocationBytes (1 + (n + n))

theorem sharedRun_iff {n fuel obs} (big : maxTaggedPayload < n) :
    runProgram fuel validationExternals capturedListSum ``sourceListSum #[ptr 128] (start n) =
      .done obs ↔ 38 ≤ fuel ∧ obs = ReturnedObservation (finish n) (ptr 149) := by
  have proof := sharedBody big
  unfold Body at proof
  exact proof.run_iff sumDecl.findDecl sumDecl.body (by decide) rfl

theorem sharedMeasured {n : Nat} (big : maxTaggedPayload < n)
    (fits : bytes n < UInt32.size) :
    NatArgument (finish n) (ptr 149) (1 + (n + n)) ∧
      MeasuredReturn capturedListSum ``sourceListSum #[ptr 128] (start n)
        (finish n) (ptr 149) 38 (bytes n) := by
  have proof := sharedBody big
  unfold Body at proof
  have cost : sumBytes [1, n, n] = bytes n := by
    simp [sumBytes, bytes, show naturalAllocationBytes 0 = 0 from rfl]
  rw [cost] at proof
  refine ⟨.heap 149 _ _ rfl rfl, counted capturedListSum_unifiedProgram sumDecl.findDecl
    sumDecl.body (by decide) rfl ?_ proof fits⟩
  intro add found
  obtain rfl := Option.some.inj (found.symm.trans sumAddDecl.findDecl)
  exact ⟨by cbv, by cbv⟩

theorem twoLimbBytes : bytes (2 ^ 64) = 144 := by decide +kernel

theorem carryBytes : bytes (2 ^ 128 - 1) = 160 := by decide +kernel

end FirBlueprint.Targets.ResidentSharedSum

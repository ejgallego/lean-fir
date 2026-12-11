import FirBlueprint.Targets.ResidentListInput
import FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
import FirBlueprint.Targets.CapturedMeasured

/-! A resident list read supplies the input to both the named source run
and the decoded Wasm binary. The interpreter retains its full addition
trace and the binary runs without a host. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedRealAlgorithms FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.UnifiedFragment.Captures
open private codeOf evalOne evalTwo from FirBlueprint.Targets.CoreFragmentPreservation
open private FirBlueprint.Targets.CoreFragment.Examples.findCellListed
  from FirBlueprint.Targets.CoreFragmentPreservation
open private lookupCell sourceCell from FirBlueprint.Targets.ResidentListInput
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private counted from FirBlueprint.Targets.CapturedMeasured
open private validationExternals from Fir.Validation.LCNF
open private Algorithm.binary Algorithm.executeDecoded from
  FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes

namespace FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes

variable {runtime : RuntimeState} {input : Value} {xs : List Nat} {n : Nat}

def tagged (n : Nat) : Value := .object (.tagged (UInt64.ofNat n))

private theorem argument (runtime : RuntimeState) (small : n ≤ maxTaggedPayload) :
    NatArgument runtime (tagged n) n := by
  have fits : n < UInt64.size := Nat.lt_of_le_of_lt small (by decide)
  simpa only [tagged, UInt64.toNat_ofNat_of_lt' fits] using
    (NatArgument.tagged (before := runtime) (UInt64.ofNat n))

private def ImmediateOnly (runtime : RuntimeState) : Prop :=
  ∀ {value n}, NatArgument runtime value n → value = tagged n

private theorem projectedImmediate (mem : Wasm.Mem) (addr : UInt32) (length : Nat) :
    ImmediateOnly (sourceRuntime mem addr length) := by
  intro value n natural
  cases natural with
  | tagged payload => simp [tagged]
  | heap location cell number live object =>
    unfold getLiveCell at live
    split at live
    · rename_i selected found
      split at live
      · cases live
        have member := FirBlueprint.Targets.CoreFragment.Examples.findCellListed found
        simp [sourceRuntime] at member
        have same := Option.some.inj (found.symm.trans (lookupCell (mem := mem) member))
        rw [same] at object
        contradiction
      · contradiction
    · contradiction

/-- Addition is observed on return from the tail. Length adds one to the
tail length and sum adds the head to the tail sum. -/
def Algorithm.trace (a : Algorithm) (events : Array ExternalEvent) : List Nat → Array ExternalEvent
  | [] => events
  | h :: ns =>
    let operands := match a with
      | .length => #[tagged ns.length, tagged 1]
      | .sum => #[tagged h, tagged ns.sum]
    (a.trace events ns).push ⟨``Nat.add, operands, tagged (a.result (h :: ns))⟩

def Algorithm.final (a : Algorithm) (runtime : RuntimeState) (xs : List Nat) : RuntimeState :=
  { runtime with trace := a.trace runtime.trace xs }

@[simp] theorem Algorithm.trace_size (a : Algorithm) (events : Array ExternalEvent) (xs : List Nat) :
    (a.trace events xs).size = events.size + xs.length := by
  induction xs with
  | nil => simp [trace]
  | cons h t ih => simp [trace, ih, Nat.add_assoc]

private theorem addition (before : RuntimeState) (left right : Nat)
    (small : left + right ≤ maxTaggedPayload) :
    NatFragment.additionRuntime before (tagged left) (tagged right) (left + right) =
      { before with trace := before.trace.push ⟨``Nat.add, #[tagged left, tagged right], tagged (left + right)⟩ } := by
  simp only [NatFragment.additionRuntime, semanticExternalRuntimeAfter,
    semanticNaturalExternalResponse, literal, small, ↓reduceIte]
  rfl

private theorem lengthTrace (encoded : EncodedNatList runtime input xs)
    (fits : xs.length ≤ maxImmediatePayload) :
    CountedRC capturedRecursiveLength runtime [(recursiveLengthDecl.params[0].fvarId, input)]
      (codeOf recursiveLengthDecl) (Algorithm.length.final runtime xs)
      (tagged xs.length) 0 (11 * xs.length + 3) := by
  induction encoded with
  | nil =>
    exact .caseOf ⟨_, 0, rfl, rfl, rfl⟩ (.literal (n := 0) rfl (.ret (lookup_bind_self ..)))
  | @cons input headValue tailValue n ns tag head tail natural rest ih =>
    have short := Nat.le_trans (Nat.le_succ ns.length) fits
    refine .caseOf ⟨_, 1, rfl, tag, rfl⟩ (.proj rfl rfl tail ?_)
    refine .call (ticks := 6) (bytes := 0) (target := recursiveLengthDecl) rfl (evalOne rfl)
      recursiveLengthDecl.findDecl rfl (by decide) rfl (ih short) (.literal (n := 1) (bytes := 0) rfl ?_)
    change CountedRC _ (Algorithm.length.final runtime ns) _ _ _ _ _ _
    have cost : naturalAllocationBytes (ns.length + 1) + 0 = 0 := (naturalBytes_zero_iff _).mpr fits
    conv => arg 7; rw [← cost]
    refine .add (bytes := 0) (target := lengthAddDecl) rfl (evalTwo rfl rfl) lengthAddDecl.findDecl
      rfl rfl (argument _ (Nat.le_trans short (by decide : maxImmediatePayload ≤ maxTaggedPayload))) (argument _ (n := 1) (by decide)) ?_
    have small : ns.length + 1 ≤ maxTaggedPayload := Nat.le_trans fits (by decide)
    erw [addition _ _ _ small]
    simp only [literal, small, ↓reduceIte]
    exact .dec rfl rfl (.ret (lookup_bind_self ..))

private theorem sumTrace (encoded : EncodedNatList runtime input xs)
    (immediate : ImmediateOnly runtime) (fits : xs.sum ≤ maxTaggedPayload) :
    CountedRC capturedListSum runtime [(sumDecl.params[0].fvarId, input)]
      (codeOf sumDecl) (Algorithm.sum.final runtime xs)
      (tagged xs.sum) (sumBytes xs) (11 * xs.length + 3) := by
  induction encoded with
  | nil =>
    exact .caseOf ⟨_, 0, rfl, rfl, rfl⟩ (.literal (n := 0) rfl (.ret (lookup_bind_self ..)))
  | @cons input headValue tailValue n ns tag head tail natural rest ih =>
    rw [List.sum_cons] at fits
    have short := Nat.le_trans (Nat.le_add_left _ _) fits
    have smallHead := Nat.le_trans (Nat.le_add_right _ _) fits
    rw [immediate natural] at head
    refine .caseOf ⟨_, 1, rfl, tag, rfl⟩ (.proj rfl rfl head (.proj rfl rfl tail ?_))
    refine .call (ticks := 5) (bytes := naturalAllocationBytes (n + ns.sum)) (target := sumDecl) rfl (evalOne rfl)
      sumDecl.findDecl rfl (by decide) rfl (ih short) ?_
    refine .add (bytes := 0) (target := sumAddDecl) rfl (evalTwo rfl rfl) sumAddDecl.findDecl
      rfl rfl (argument _ smallHead) (argument _ short) ?_
    rw [addition _ _ _ fits]
    simp only [literal, fits, ↓reduceIte]
    exact .dec rfl rfl (.ret (lookup_bind_self ..))

/-- Count the additions whose suffix sum must be promoted on Wasm32. -/
def promotions : List Nat → Nat
  | [] => 0
  | h :: ns => promotions ns + if h + ns.sum ≤ maxImmediatePayload then 0 else 1

theorem promotedBytes {mem : Wasm.Mem} {addr : UInt32}
    (input : ResidentImmediateNatList mem addr xs) :
    sumBytes xs = 40 * promotions xs := by
  induction input with
  | nil => rfl
  | cons small cell rest ih =>
    have fits := (ResidentImmediateNatList.cons small cell rest).sum_tagged
    rw [List.sum_cons] at fits
    rw [sumBytes, promotions, ih, Nat.mul_add, naturalAllocationBytes, ite_eq_left fits]
    split <;> rfl

/-- All recognized sums, including those outside the immediate range on
Wasm32, return source tags without changing the source heap. -/
theorem sumRun_iff {mem : Wasm.Mem} {addr : UInt32} {fuel : Nat} {obs : Observation}
    (read : readList? mem addr = some xs) :
    let runtime := sourceRuntime mem addr xs.length
    runProgram fuel validationExternals capturedListSum ``sourceListSum #[sourceInput addr] runtime =
      .done obs ↔ 11 * xs.length + 5 ≤ fuel ∧
        obs = ReturnedObservation (Algorithm.sum.final runtime xs) (tagged xs.sum) := by
  have represented := readList?_iff.mp read
  have proof := sumTrace represented.encoded (projectedImmediate _ _ _) represented.sum_tagged
  exact proof.run_iff sumDecl.findDecl sumDecl.body (by decide) rfl

/-- Only promoted suffixes cost space for a list of immediate heads. -/
theorem sumMetered {mem : Wasm.Mem} {addr : UInt32}
    (read : readList? mem addr = some xs)
    (fits : 40 * promotions xs < UInt32.size) :
    MeasuredReturn capturedListSum ``sourceListSum #[sourceInput addr] (sourceRuntime mem addr xs.length)
      (Algorithm.sum.final (sourceRuntime mem addr xs.length) xs) (tagged xs.sum) (11 * xs.length + 5) (40 * promotions xs) := by
  have represented := readList?_iff.mp read
  have proof := sumTrace represented.encoded (projectedImmediate _ _ _) represented.sum_tagged
  rw [promotedBytes represented] at proof
  intro fuel obs cost
  refine counted (args := #[sourceInput addr]) capturedListSum_unifiedProgram sumDecl.findDecl sumDecl.body
    (by decide) rfl ?_ proof fits
  intro add found
  obtain rfl := Option.some.inj (found.symm.trans sumAddDecl.findDecl)
  exact ⟨by cbv, by cbv⟩

/-- The expected tag, unchanged heap, and ordered suffix additions for
a result which also fits the target immediate representation. -/
def Algorithm.SourceResult (a : Algorithm) (mem : Wasm.Mem) (addr : UInt32) (xs : List Nat) : Prop :=
  let before := sourceRuntime mem addr xs.length
  let after := a.final before xs
  let value := tagged (a.result xs)
  (∀ {fuel obs}, runProgram fuel validationExternals a.source a.entry #[sourceInput addr] before =
    .done obs ↔ 11 * xs.length + 5 ≤ fuel ∧ obs = ReturnedObservation after value) ∧
  MeasuredReturn a.source a.entry #[sourceInput addr] before after value (11 * xs.length + 5) 0

/-- Only sum needs a result-size premise. Every list recognized in memory
already has a length small enough for an immediate result. -/
theorem Algorithm.sourceResult (a : Algorithm) {mem : Wasm.Mem} {addr : UInt32}
    (read : readList? mem addr = some xs) (bound : a = .sum → xs.sum ≤ maxImmediatePayload) :
    a.SourceResult mem addr xs := by
  have represented := readList?_iff.mp read
  cases a with
  | length =>
    have proof := lengthTrace represented.encoded represented.length_fits
    refine ⟨fun {_ _} => proof.run_iff recursiveLengthDecl.findDecl recursiveLengthDecl.body
      (by decide) rfl, counted capturedRecursiveLength_unifiedProgram recursiveLengthDecl.findDecl
      recursiveLengthDecl.body (by decide) rfl ?_ proof (by decide)⟩
    intro add found
    obtain rfl := Option.some.inj (found.symm.trans lengthAddDecl.findDecl)
    exact ⟨by cbv, by cbv⟩
  | sum =>
    have free := (promotedBytes represented).symm.trans ((sumBytes_zero_iff _).mpr (bound rfl))
    refine ⟨fun {_ _} => sumRun_iff read, ?_⟩
    intro fuel obs cost
    have measured := @sumMetered xs mem addr read (by rw [free]; decide) fuel obs cost
    rw [free] at measured
    exact measured

/-- For either capture one closed production binary agrees with the
source on all recognized inputs in its immediate result range. The
decoder reads the actual calling memory. No separate source list,
source execution or independent length bound is supplied. -/
theorem Algorithm.agreement (a : Algorithm) :
    ∃ bytes decoded, lowerSupported a.source = .ok a.symbolic ∧
      ResidentLinker.linkModule a.policy a.symbolic = .ok a.linked ∧
      validateModule a.linked = .ok () ∧ FirTalos.adapt a.linked = .ok a.target ∧
      ProductionBinary a bytes decoded ∧
      ∀ (s : Wasm.Store Host) (addr : UInt32) (xs : List Nat), readList? s.mem addr = some xs →
        (a = .sum → xs.sum ≤ maxImmediatePayload) →
        a.SourceResult s.mem addr xs ∧
        Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 s [.i32 addr]
          (fun final out => final = s ∧ out = [.i32 (natWord (a.result xs))]) := by
  obtain ⟨bytes, decoded, binary⟩ := Algorithm.binary a
  refine ⟨bytes, decoded, a.lowered, a.linkedByProduction, a.valid, a.adapted, binary, ?_⟩
  intro s addr xs read bound
  have encoded := readList?_iff.mp read
  refine ⟨a.sourceResult read bound, Algorithm.executeDecoded a binary encoded ?_⟩
  cases a with
  | length => exact encoded.length_fits
  | sum => exact bound rfl

end FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes

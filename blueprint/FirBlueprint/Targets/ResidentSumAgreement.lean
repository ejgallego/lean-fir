import FirBlueprint.Targets.ResidentSharedSum
import FirBlueprint.Targets.ResidentListSumBignumWasmBytes

/-! The three closed bignum list-sum executions, related to the captured
source interpreter. The meter predicts the actual frontier change,
including intermediate allocation followed by release. -/

open Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirBlueprint.Targets.CapturedRealAlgorithms
open FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
open FirBlueprint.Targets.ResidentSharedSum
open FirBlueprint.Targets.UnifiedFragment.Captures

namespace FirBlueprint.Targets.ResidentListSumBignumWasmBytes

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Mathematical content of a result object already verified to be a
live natural. Read the limb count from its header and each limb from memory. -/
def payload (mem : Wasm.Mem) (addr : UInt32) : Nat :=
  let count := (mem.read32 (addr + 20)).toNat
  naturalLimbsValue ((List.range count).map fun i => mem.read64 (addr + UInt32.ofNat (32 + 8 * i)))

theorem payload_eq {mem addr marker flags refs extent n}
    (live : LiveNatural mem addr marker flags refs extent (naturalLimbs n))
    (small : (naturalLimbs n).length < UInt32.size) :
    payload mem addr = n := by
  obtain ⟨_, _, _, _, _, count, limbs⟩ := live
  simp only [payload, count, UInt32.toNat_ofNat_of_lt' small, limbs, naturalLimbs_value]

/-- The adapted output is one address, its object encodes the source
answer, and the two Wasm32 cursors differ by exactly the metered cost. -/
def Output (before after : Wasm.Store Unit) (out : List Wasm.Value) (answer charge : Nat) : Prop :=
  ∃ addr first last, out = [.i32 addr] ∧ payload after.mem addr = answer ∧
    before.globals.globals[0]? = some (.i32 first) ∧ after.globals.globals[0]? = some (.i32 last) ∧
    last.toNat = first.toNat + charge

def Agreement (decoded : Wasm.Module) (store : Wasm.Store Unit) (runtime : RuntimeState)
    (arg : Value) (final : RuntimeState) (value : Value) (answer charge : Nat)
    (post : Wasm.Store Unit → List Wasm.Value → Prop) : Prop :=
  NatArgument final value answer ∧
  MeasuredReturn capturedListSum ``sourceListSum #[arg] runtime final value 38 charge ∧
  Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 store [.i32 1024]
    (fun after out => post after out ∧ Output store after out answer charge)

private theorem addOutput {decoded : Wasm.Module} {store : Wasm.Store Unit}
    {post : Wasm.Store Unit → List Wasm.Value → Prop} {answer charge : Nat}
    (terminates : Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 store [.i32 1024] post)
    (correct : ∀ after out, post after out → Output store after out answer charge) :
    Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 store [.i32 1024]
      (fun after out => post after out ∧ Output store after out answer charge) := by
  obtain ⟨limit, success⟩ := terminates
  refine ⟨limit, fun fuel enough => ?_⟩
  obtain ⟨out, after, run, done⟩ := success fuel enough
  exact ⟨out, after, run, done, correct _ _ done⟩

def overflowInput : List Nat := [1, 1, 2147483647]

theorem overflowRead : readList? overflowStore.mem 1024 = some overflowInput := by
  apply readList?_iff.mpr
  refine .cons (tail := 1072) (by decide) ?_ (.cons (tail := 1120) (by decide) ?_
    (.cons (by decide) ?_ .nil))
  all_goals constructor <;> first | rfl | cbv

/-- The shared operand is read through both cons slots in memory. -/
def SharedInput (s : Wasm.Store Unit) (n : Nat) : Prop :=
  ConsCell s.mem 1024 (natWord 1) 1072 ∧ ConsCell s.mem 1072 1168 1120 ∧
    ConsCell s.mem 1120 1168 1 ∧ LiveNatural s.mem 1168 bigNaturalMarker liveFlag 1 48 (naturalLimbs n)

theorem twoLimbInput : SharedInput twoLimbStore (2 ^ 64) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> first | rfl | cbv
  · constructor <;> first | rfl | cbv
  · constructor <;> first | rfl | cbv
  · cbv
    repeat' first | rfl | apply And.intro

theorem carryInput : SharedInput carryStore (2 ^ 128 - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> first | rfl | cbv
  · constructor <;> first | rfl | cbv
  · constructor <;> first | rfl | cbv
  · cbv
    repeat' first | rfl | apply And.intro

/-- The immediate inputs promote two suffix sums. Their persistent cells
account for the entire 80-byte change. -/
theorem overflowAgreement {wire decoded} (binary : ProductionBinary wire decoded) :
    let runtime := sourceRuntime overflowStore.mem 1024 3
    Agreement decoded overflowStore runtime (sourceInput 1024)
      (Algorithm.sum.final runtime overflowInput) (tagged overflowInput.sum) overflowInput.sum 80 OverflowPost := by
  refine ⟨.tagged 2147483649, ?_, addOutput (capturedListSumOverflowWasmBytes binary) ?_⟩
  · intro fuel obs cost
    exact @sumMetered overflowInput _ _ overflowRead (by decide +kernel) fuel obs cost
  · rintro after out ⟨word, cursor, _, live⟩
    exact ⟨1208, 1168, 1248, word, payload_eq live (by decide +kernel), rfl, cursor, rfl⟩

theorem twoLimbAgreement {wire decoded} (binary : ProductionBinary wire decoded) :
    Agreement decoded twoLimbStore (start (2^64)) (ptr 128) (finish (2^64))
      (ptr 149) (1 + (2^64 + 2^64)) 144 TwoLimbPost := by
  have source := sharedMeasured (n := 2^64) (by decide +kernel) (by rw [twoLimbBytes]; decide)
  rw [twoLimbBytes] at source
  refine ⟨source.1, source.2, addOutput (capturedListSumTwoLimbReleaseWasmBytes binary) ?_⟩
  rintro after out ⟨word, cursor, _, live, _⟩
  exact ⟨1312, 1216, 1360, word, payload_eq live (by decide +kernel), rfl, cursor, rfl⟩

theorem carryAgreement {wire decoded} (binary : ProductionBinary wire decoded) :
    let n := 2^128 - 1
    Agreement decoded carryStore (start n) (ptr 128) (finish n)
      (ptr 149) (1 + (n + n)) 160 CarryPost := by
  have source := sharedMeasured (n := 2^128 - 1) (by decide +kernel) (by rw [carryBytes]; decide)
  rw [carryBytes] at source
  refine ⟨source.1, source.2, addOutput (capturedListSumThreeLimbCarryWasmBytes binary) ?_⟩
  rintro after out ⟨word, cursor, _, live, _⟩
  exact ⟨1320, 1216, 1376, word, payload_eq live (by decide +kernel), rfl, cursor, rfl⟩

end FirBlueprint.Targets.ResidentListSumBignumWasmBytes

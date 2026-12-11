import FirBlueprint.Targets.ResidentListSumBignumWasmBytesModule
import FirTalos.ConcreteResidentBigNumeric
import FirTalos.ConcreteResidentRelease

/-! The captured list sum exercises allocation and leaf release on decoded
production Wasm, with no imported functions. -/

namespace FirBlueprint.Targets.ResidentListSumBignumWasmBytes

open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirBlueprint.Targets.CapturedRealAlgorithms
open FirTalos.Concrete (ResidentMemoryRel)
open FirTalos.Concrete.ResidentRelease
open FirTalos.Concrete.ResidentBigNumeric (heapWord_selected)
open FirTalos.Correctness
open FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
open FirBlueprint.Targets.ResidentBignumNatAddWasmBytes (terminatesWith_of_decodedCoreModule)
open private writeCons from FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesMemory

set_option maxRecDepth 8192
set_option pp.maxSteps 180
set_option maxHeartbeats 1500000
set_option cbv.maxSteps 2000000

private def env : Wasm.HostEnv Unit := Wasm.HostEnv.empty

/-- Fixed three-cons region with two shared references permitted to point at
the same input natural. The frontier starts after all seeded objects. -/
def listStore (head second third : UInt32) (seedWords : List UInt32) : Wasm.Store Unit :=
  let mem := Wasm.Mem.empty 1
  let mem := writeCons (writeCons (writeCons mem 1024 head 1072) 1072 second 1120) 1120 third 1
  let mem := seedWords.zipIdx.foldl (fun mem (word, i) =>
    mem.write32 (1168 + UInt32.ofNat (4 * i)) word) mem
  { mem, globals := { globals := [.i32 (1168 + UInt32.ofNat (4 * seedWords.length))] },
    globalIds := [0], functionIds := List.range 30, memoryIds := [0], memoryCaps := [65536],
    host := () }

def overflowStore : Wasm.Store Unit :=
  listStore (natWord 1) (natWord 1) (natWord 2147483647) []

private def seededBignumStore (words : List UInt32) : Wasm.Store Unit :=
  listStore (natWord 1) 1168 1168
    ((Header.forAllocation .natural 48 false bigNaturalMarker 2).words ++ words)

def twoLimbStore : Wasm.Store Unit := seededBignumStore [0, 0, 1, 0]

def carryStore : Wasm.Store Unit := seededBignumStore (List.replicate 4 0xffffffff)

/-- Read the live natural header and the little-endian 64-bit limbs. -/
def LiveNatural (mem : Wasm.Mem) (address marker flags refs bytes : UInt32)
    (limbs : List UInt64) : Prop :=
  mem.read32 address = ObjectKind.natural.code ∧
  mem.read32 (address + 4) = flags ∧ mem.read32 (address + 8) = refs ∧
  mem.read32 (address + 12) = bytes ∧ mem.read32 (address + 16) = marker ∧
  mem.read32 (address + 20) = UInt32.ofNat limbs.length ∧
  (List.range limbs.length).map (fun i => mem.read64 (address + UInt32.ofNat (32 + 8 * i))) = limbs

/-- The release clears the header while retaining the allocation size. -/
def ReleasedLeaf (mem : Wasm.Mem) (address bytes : UInt32) : Prop :=
  mem.read32 address = ObjectKind.freed.code ∧
  ([4, 8, 16, 20, 24, 28] : List UInt32).map (fun off => mem.read32 (address + off)) =
    [0, 0, 0, 0, 0, 0] ∧
  mem.read32 (address + 12) = bytes

def OverflowPost (final : Wasm.Store Unit) (out : List Wasm.Value) : Prop :=
  out = [.i32 1208] ∧ final.globals.globals[0]? = some (.i32 1248) ∧
  LiveNatural final.mem 1168 promotedTagMarker (persistentFlag + liveFlag) 0 40
    (naturalLimbs ([1, 2147483647] : List Nat).sum) ∧
  LiveNatural final.mem 1208 promotedTagMarker (persistentFlag + liveFlag) 0 40
    (naturalLimbs ([1, 1, 2147483647] : List Nat).sum)

def TwoLimbPost (final : Wasm.Store Unit) (out : List Wasm.Value) : Prop :=
  out = [.i32 1312] ∧ final.globals.globals[0]? = some (.i32 1360) ∧
  LiveNatural final.mem 1168 bigNaturalMarker liveFlag 1 48 [0, 1] ∧
  LiveNatural final.mem 1312 bigNaturalMarker liveFlag 1 48
    (naturalLimbs ([1, 2^64, 2^64] : List Nat).sum) ∧
  ReleasedLeaf final.mem 1216 48 ∧
  ReleasedLeaf final.mem 1264 48 ∧ final.mem.read64 1296 = 0 ∧ final.mem.read64 1304 = 2

def CarryPost (final : Wasm.Store Unit) (out : List Wasm.Value) : Prop :=
  out = [.i32 1320] ∧ final.globals.globals[0]? = some (.i32 1376) ∧
  LiveNatural final.mem 1168 bigNaturalMarker liveFlag 1 48 (naturalLimbs (2^128 - 1)) ∧
  LiveNatural final.mem 1320 bigNaturalMarker liveFlag 1 56
    (naturalLimbs ([1, 2^128 - 1, 2^128 - 1] : List Nat).sum) ∧
  ReleasedLeaf final.mem 1216 48 ∧ ReleasedLeaf final.mem 1264 56

private theorem runChecked {s : Wasm.Store Unit} {post : Wasm.Store Unit → List Wasm.Value → Prop}
    (fuel : Nat)
    (checked : match Wasm.run fuel physical 0 s [.i32 1024] env with
      | .Success values final => post final values
      | _ => False) :
    Wasm.TerminatesWith env physical 0 s [.i32 1024] post := by
  cases h : Wasm.run fuel physical 0 s [.i32 1024] env <;> rw [h] at checked
  · exact Wasm.TerminatesWith.of_run fuel _ _ h checked
  all_goals contradiction

attribute [local cbv_opaque] Wasm.runTail Wasm.execOne Wasm.run Wasm.exec Wasm.TerminatesWith
attribute [local cbv_eval] Wasm.run.eq_1 Wasm.exec.eq_1 Wasm.exec.eq_2 Wasm.execOne.eq_def

private theorem overflowRun :
    Wasm.TerminatesWith env physical 0 overflowStore [.i32 1024] OverflowPost := by
  apply runChecked 80
  cbv
  repeat' first | rfl | apply And.intro

private theorem twoLimbRun :
    Wasm.TerminatesWith env physical 0 twoLimbStore [.i32 1024] TwoLimbPost := by
  apply runChecked 80
  cbv
  repeat' first | rfl | apply And.intro

private theorem carryRun :
    Wasm.TerminatesWith env physical 0 carryStore [.i32 1024] CarryPost := by
  apply runChecked 80
  cbv
  repeat' first | rfl | apply And.intro

/-- Summing `[1, 1, 2147483647]` promotes the inner sum at the immediate
boundary and returns the next promoted natural from the decoded binary. -/
theorem capturedListSumOverflowWasmBytes {bytes decoded}
    (binary : ProductionBinary bytes decoded) :
    Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 overflowStore [.i32 1024] OverflowPost :=
  terminatesWith_of_decodedCoreModule binary.agreement overflowRun

/-- Summing `[1, 2^64, 2^64]` returns `2^65 + 1`. The two temporary
headers are freed and the shared input retains its original payload and count. -/
theorem capturedListSumTwoLimbReleaseWasmBytes {bytes decoded}
    (binary : ProductionBinary bytes decoded) :
    Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 twoLimbStore [.i32 1024] TwoLimbPost :=
  terminatesWith_of_decodedCoreModule binary.agreement twoLimbRun

/-- Two full two-limb operands carry into a third limb, and both
intermediate bignum headers are freed. -/
theorem capturedListSumThreeLimbCarryWasmBytes {bytes decoded}
    (binary : ProductionBinary bytes decoded) :
    Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 carryStore [.i32 1024] CarryPost :=
  terminatesWith_of_decodedCoreModule binary.agreement carryRun

private noncomputable def decrementInstallation {ds : Array (Array Fir.Wasm.AbiKind)}
    (empty : ds = #[]) : DecrementOnceInstallation linked physical ds where
  sourceFunction := linked.functions[5]!
  targetFunction := physical.funcs[5]!
  index := 5
  releaseHeaderTarget := physical.funcs[4]!
  releaseHeaderIndex := 4
  generated := by rw [empty]; cbv
  adapted := by cbv
  selfFound := by cbv
  notImport := rfl
  installed := rfl
  releaseHeaderAdapted := by cbv
  releaseHeaderFound := by cbv
  releaseHeaderNotImport := rfl
  releaseHeaderInstalled := rfl

private def releaseWrapper : Wasm.Function := {
  params := [.i32], locals := [], results := []
  body := [.localGet 0, .eqz, .localGet 0, .const 1, .and, .or,
    .iff 0 0 [] [.localGet 0, .const 1, .call 5], .ret] }

/-- The wrapper called by the list entry implements the shared count-one
leaf-decrement refinement on its decoded production module. -/
theorem releaseWrapperLeafWasmBytes {bytes decoded} (binary : ProductionBinary bytes decoded)
    {host : Type} {store : Wasm.Store host} {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : RuntimeState} {location : Location} {address : Word32}
    {cell : HeapCell} {fuel : Nat}
    (descriptors : witness.closureDescriptors = #[])
    (related : LiveHeapRel state witness runtime)
    (memory : ResidentMemoryRel state store.mem)
    (headers : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : findCell? runtime.heap location = some cell)
    (live : cell.live = true) (leaf : NonrecursiveCell cell)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (semantic : decLocationFuel (fuel + 1) runtime location = .ok nextRuntime) :
    Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv host) decoded 6 store
      [.i32 (UInt32.ofNat address.value)]
      (fun final out => (∃ result,
        DecrementOnceSuccess (fuel + 1) state witness nextRuntime address true result final) ∧
        out = []) := by
  obtain ⟨_, cellFound, cellRelated⟩ := related.concreteToSemantic location address mapped
  rw [found] at cellFound
  cases Option.some.inj cellFound
  have cellLive := cellRelated.live_of_eq_true live
  obtain ⟨header, read, _, _, _, _⟩ := cellLive.ownershipHeader
  have heap := (MemoryState.PrefixExtension.readLiveHeader_facts state address header read).1
  have low := heapWord_selected address heap
  have nonzero : UInt32.ofNat address.value ≠ 0 := by
    intro zero
    have addrNat := UInt32.toNat_ofNat_of_lt' (by
      simpa [UInt32.size, wordModulus] using address.isLt)
    rw [zero] at addrNat
    have zeroValue : address.value = 0 := addrNat.symm
    simp [Word32.classify, zeroValue] at heap
  let install := decrementInstallation descriptors
  obtain ⟨_, _, _, _, _, _, _, release⟩ :=
    LiveCellRel.terminatesWith_installedReleaseHeader install cellLive related.frontier memory
      (headers mapped)
  have decrement := LiveHeapRel.terminatesWith_installedDecrementLeaf install related memory
    headers mapped found live leaf ordinary one true 1 semantic release []
  change Wasm.TerminatesWith Wasm.HostEnv.empty physical 5 store
    [.i32 1, .i32 (UInt32.ofNat address.value)] _ at decrement
  apply terminatesWith_of_decodedCoreModule binary.agreement
  apply terminatesWith_of_wp_body_at (function := releaseWrapper) (by rfl) (by rfl)
  simp [releaseWrapper, Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.Locals.get,
    nonzero, low]
  apply Wasm.wp_iff_cons rfl
  simp [Wasm.Locals.get]
  apply Wasm.wp_call_tw decrement
  rintro final _ ⟨result, rfl⟩
  simpa [FunctionBodyPost, Wasm.Function.numParams, releaseWrapper] using result

/-- One production binary implements both the immediate-overflow and
multi-limb release executions of the captured recursive list sum. -/
theorem capturedListSumBignumReleaseWasmBytes :
    ∃ symbolic bytes decoded,
      Fir.Wasm.lowerSupported capturedListSum = .ok symbolic ∧
      Fir.Wasm.Emit.ResidentLinker.linkModule policy symbolic = .ok linked ∧
      Fir.Wasm.validateModule linked = .ok () ∧ FirTalos.adapt linked = .ok target ∧
      ProductionBinary bytes decoded ∧
      Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 overflowStore [.i32 1024] OverflowPost ∧
      Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 twoLimbStore [.i32 1024] TwoLimbPost ∧
      Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 carryStore [.i32 1024] CarryPost := by
  obtain ⟨bytes, decoded, binary⟩ := productionBinary
  exact ⟨_, bytes, decoded, lowered, linkedByProduction, valid, adapted, binary,
    capturedListSumOverflowWasmBytes binary, capturedListSumTwoLimbReleaseWasmBytes binary,
    capturedListSumThreeLimbCarryWasmBytes binary⟩

end FirBlueprint.Targets.ResidentListSumBignumWasmBytes

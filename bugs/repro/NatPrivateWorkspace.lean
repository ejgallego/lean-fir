import NatHeadroomReplay
import Fir.Compiler.NatBankPlan
import Batteries.Tactic.OpenPrivate

/-!
# Isolated workspace experiment for the wide arithmetic bug

Use the real linker with a private prefix, then specialize the arithmetic
helpers symbolically before validating and encoding. The compiler and its
public headroom definition are unchanged. The experiment uses closed wrappers
with no pre-existing data or callbacks, including mixed operations.

A multiplication has at most one result. Division needs one temporary remainder.
Reuse the production limb code and redirect only temporary allocations.
The final result must not alias a private slot.
-/

set_option autoImplicit false
namespace NatHeadroom.Experiment

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.NatBanks
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit Fir.Wasm.Emit.ResidentNatArithmetic
open private leftParam rightParam leftCountLocal rawLocal indexLocal divOutLocal
  resultLocal wordLocal divMultiLimbBody divSingleLimbBody naturalCount divReturnFreshLeft
  powDispatch powSingleBit powGeneric from Fir.Wasm.Emit.ResidentNatArithmetic

private def ptr : FVarId := ⟨`bankPointer⟩
private def size : FVarId := ⟨`bankSize⟩
private def bit : FVarId := ⟨`powerBit⟩
private def fallback : FVarId := ⟨`leaveBanks⟩
private def nextBit : FVarId := ⟨`nextPowerBit⟩

private def beginScope : List Instruction :=
  [.i32Const .uint32 (UInt32.ofNat selector), .i32Const .uint32 (UInt32.ofNat first), .i32Store .uint32 0]

/-- Every path sets the selector before use. The bound check precedes
the first write to the destination. No free-list operations are involved. -/
private def takeSlot : Function := {
  name := `fir_trial_slot
  params := #[(size, .uint32)]
  locals := #[(ptr, .uint32)]
  results := #[.uint32]
  body := [
    .localGet size, .i32Const .uint32 (UInt32.ofNat floorBytes), .i32GtU,
    .ifElse [.unreachable] [],
    .i32Const .uint32 (UInt32.ofNat selector), .i32Load .uint32 0, .localSet ptr,
    .i32Const .uint32 (UInt32.ofNat selector), .localGet ptr,
    .i32Const .uint32 (UInt32.ofNat floorBytes), .i32Xor, .i32Store .uint32 0,
    .localGet ptr, .ret] }

/-- A private slot has no free-list entry. Release ordinary blocks normally. -/
private def retire : Function := {
  name := `fir_trial_retire
  params := #[(ptr, .tobject), (size, .uint32)]
  locals := #[]
  results := #[]
  body := [.localGet ptr, .i32Const .tobject (UInt32.ofNat first),
    .i32Ne, .ifElse [.localGet ptr, .localGet size,
      .call (.declaration ResidentRelease.decrementOnceName)] [], .ret] }

private def renamed (n : Name) : Name :=
  if n == ResidentAllocator.allocateName then takeSlot.name
  else if n == ResidentRelease.decrementOnceName then retire.name
  else if n == ResidentBigNumeric.allocateName then `fir_trial_big
  else if n == ResidentNumeric.makeNaturalName then `fir_trial_make
  else if n == ResidentNumeric.allocateOneLimbName then `fir_trial_one
  else n

private def scratch (f : Function) (name := renamed f.name) : Function :=
  { f with name, body := f.body.map (Instruction.mapCalls renamed (fun _ => none)) }

/-- A public result is an immediate or a fresh copy. Reuse the ordinary
exact-size copy path including the validation of its input count. -/
private def publish : Function := {
  name := `fir_trial_publish
  params := #[(leftParam, .tobject)]
  results := #[.tobject]
  locals := #[(leftCountLocal, .uint32), (indexLocal, .uint32), (divOutLocal, .uint32)]
  body := naturalCount leftParam leftCountLocal ++ divReturnFreshLeft "publish" }

private def multiply := scratch (ResidentNatMultiplication.function `fir_trial_product)

/-- Check the largest possible product size before writing anything.
A larger operation leaves the scope and starts the original algorithm
with the two unchanged source arguments. -/
private def times (rhs : FVarId) : List Instruction := [
  .localGet resultLocal, .call (.declaration ResidentBigNumeric.naturalCountName),
  .localGet rhs, .call (.declaration ResidentBigNumeric.naturalCountName),
  .i32Add, .i32Const .uint32 (UInt32.ofNat maxLimbs), .i32GtU,
  .ifElse [.br fallback] [],
  .localGet resultLocal, .localGet rhs, .call (.declaration multiply.name), .localSet resultLocal]

/-- Scan the bits below the leading one, most significant first.
For a positive exponent y, 0x40000000 >> clz(y) is the second bit's
mask, or zero when y = 1. -/
private def power : Function := {
  powFunction with
  locals := powFunction.locals.push (bit, .uint32)
  body := powDispatch ++ powSingleBit ++ [
    .block fallback ([
      .localGet rightParam, .i32Const .uint32 1, .i32And, .i32Eqz,
      .ifElse [.br fallback] []] ++ beginScope ++
      ResidentBigNumeric.immediateNaturalPayload rightParam ++ [
      .localSet wordLocal, .localGet leftParam, .localSet resultLocal,
      .i32Const .uint32 0x40000000, .localGet wordLocal, .i32Clz, .i32ShrU, .localSet bit,
      .loop nextBit ([
        .localGet bit, .i32Eqz,
        .ifElse [.localGet resultLocal, .call (.declaration publish.name), .ret] []] ++
        times resultLocal ++ [
        .localGet bit, .localGet wordLocal, .i32And,
        .ifElse (times leftParam) [],
        .localGet bit, .i32Const .uint32 1, .i32ShrU, .localSet bit, .br nextBit])])
  ] ++ powGeneric }

/-- Only the divisor-sized temporary uses the half-floor slot. A larger
request (outside the proved small-run bound) uses the regular allocator. -/
private def remainderSlot : Function := {
  takeSlot with
  name := `fir_trial_remainder_slot
  locals := #[]
  body := [
    .localGet size, .i32Const .uint32 (UInt32.ofNat remainderBytes), .i32LeU,
    .ifElse [.i32Const .uint32 (UInt32.ofNat first), .ret] [],
    .localGet size, .call (.declaration ResidentAllocator.allocateName), .ret] }

/-- Quotient and remainder share one allocator. Keep the two-slot power
allocator separate even when the operations share a physical prefix. -/
private def remainderAllocate : Function :=
  let f := ResidentBigNumeric.allocateFunction
  let redirect := fun n => if n == ResidentAllocator.allocateName then remainderSlot.name else n
  { f with
    name := `fir_trial_remainder_big
    body := f.body.map (Instruction.mapCalls redirect (fun _ => none)) }

/-- In the production multi-limb branch the sole top-level allocation is
the remainder buffer. All answer allocations, including the short path,
are nested. Check that decomposition before specializing it. -/
private def division (f : Function) (quotient : Bool) : Except String (Function × Array Function) := do
  let multi := divMultiLimbBody quotient
  let alloc := Instruction.call (.declaration ResidentBigNumeric.allocateName)
  unless (multi.filter (· == alloc)).length == 1 &&
      multi.any (· == .localSet rawLocal) do throw "unexpected division workspace"
  let body := multi.map fun i =>
    if i == alloc then Instruction.call (.declaration remainderAllocate.name)
    else i.mapCalls (fun n => if n == ResidentRelease.decrementOnceName then retire.name else n)
      (fun _ => none)
  let original := Instruction.ifElse (divSingleLimbBody quotient) multi
  unless (f.body.filter (· == original)).length == 1 do throw "unexpected division dispatch"
  let code := f.body.map fun i => if i == original then .ifElse (divSingleLimbBody quotient) body else i
  let worker := { f with name := if quotient then `fir_trial_divide else `fir_trial_modulo, body := code }
  -- An untrimmed remainder may be returned in the temporary itself.
  -- All other answers are already final and must not be copied.
  let wrapper := { f with body := [
    .localGet leftParam, .localGet rightParam, .call (.declaration worker.name), .localSet leftParam,
    .localGet leftParam, .i32Const .tobject (UInt32.ofNat first), .i32Eq,
    .ifElse [.localGet leftParam, .call (.declaration publish.name), .ret] [],
    .localGet leftParam, .ret] }
  return (wrapper, #[worker])

private def powerHelpers : Array Function :=
  #[takeSlot, scratch ResidentBigNumeric.allocateFunction, scratch ResidentNumeric.allocateOneLimbFunction,
    scratch ResidentNumeric.makeNaturalFunction, multiply]

/-- Share the publication path once per module and each private allocator
once per family. The planner visits only retained rows. -/
def specialize (p : Plan) : Except String Plan := do
  if p.area.isNone then return p
  let shared := if retained p.linked.functions .division then
      #[publish, remainderSlot, remainderAllocate, retire]
    else #[publish]
  p.specialize (fun
    | .power => .ok (power, powerHelpers)
    | .quotient => division divGenericFunction true
    | .remainder => division modGenericFunction false) shared

def trial (m : Spec.Module) : Except String (Fir.Wasm.Module × ResidentPanicReport.Descriptor) := do
  let base := BinaryNames.prepare (← lowerWithTailCalls m.program)
  let policy := ResidentLinker.closedApplicationAvailablePolicy base #[Symbol.binaryName `zero]
  let p ← specialize (← Plan.link policy base)
  unless p.linked.imports.isEmpty do throw "unexpected imports"
  return (p.linked, p.descriptor)

open FirTalos.Binary.BinaryModel FirTalos.Binary
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode

/-- Compare the private layout at each counterexample's actual frontier
using the same seed, caller shares, operand addresses and report reset.
No imports or cached addresses occur in these wrappers. -/
def returns (source : Spec.Module) (data : Except ConcreteError TargetInit)
    (left expected fuel : Nat) : Bool := Id.run do
  let .ok seed := data | return false
  let .ok (out, desc) := trial source | return false
  let .ok bytes := Fir.Wasm.Emit.encode out | return false
  let .ok m := decodeWasmModule bytes | return false
  let some (idx, _) := typedExportLookup bytes (Symbol.binaryName `zero) | return false
  let cursor := wordModulus - left
  unless m.imports.isEmpty && (reportDescriptor m).start == desc.start &&
      (reportDescriptor m).finish == desc.finish && desc.finish == linkedReportFinish out &&
      desc.finish ≤ Replay.start && seed.state.mem.memory.size ≤ cursor &&
      m.funcs.all (fun fn => FirTalos.ExecSteps.fits 0 fn.body) do return false
  let before := Replay.initial m [] seed cursor
  let .Success [.i32 addr] st :=
    Wasm.run fuel m idx before (binaryEntryArgs seed) {} | return false
  let .ok (reports, false) := readPanicReports st.mem (reportDescriptor m) | return false
  unless reports.isEmpty && (List.range (seed.state.mem.heapCursor - Replay.start)).all
      (fun i => st.mem.bytes (Replay.start + i) == before.mem.bytes (Replay.start + i)) do
    return false
  if expected ≤ maxImmediatePayload then
    return addr.toNat == 2 * expected + 1 && readFrontier m st 0 == cursor
  -- Both non-immediate results in this experiment have exactly two limbs.
  let word := fun off => st.mem.read32 (addr + UInt32.ofNat off)
  let low := st.mem.read64 (addr + UInt32.ofNat headerBytes)
  let high := st.mem.read64 (addr + UInt32.ofNat (headerBytes + naturalLimbBytes))
  return addr.toNat == cursor && readFrontier m st 0 == cursor + 48 &&
    word headerKindOffset == ObjectKind.natural.code && word headerFlagsOffset == liveFlag &&
    word headerRefCountOffset == 1 && word headerAllocationBytesOffset == 48 &&
    word headerAux0Offset == bigNaturalMarker && word headerAux1Offset == 2 &&
    word headerAux2Offset == 0 && word headerAux3Offset == 0 &&
    high != 0 && low.toNat + high.toNat * UInt64.size == expected

#guard returns NatHeadroom.pow (.ok Replay.tagged) 64 (3 ^ 41) 256
#guard returns NatHeadroom.div Replay.operands 64 (2 ^ 64) 512
#guard returns NatHeadroom.mod Replay.operands 8 1 512

def emit : IO Unit := do
  let dir : System.FilePath := ".deps/nat-headroom/banks"
  IO.FS.createDirAll dir
  for (name, m) in [(``Nat.div, NatHeadroom.div), (``Nat.mod, NatHeadroom.mod),
      (``Nat.pow, NatHeadroom.pow)] do
    let (trialModule, desc) ← IO.ofExcept (trial m)
    let bytes ← IO.ofExcept ((Fir.Wasm.Emit.encode trialModule).mapError reprStr)
    IO.FS.writeBinFile (dir / (name.toString ++ ".wasm")) bytes
    IO.println s!"{name}: {bytes.size} bytes, report at {desc.start}, frontier at {desc.finish}"
    unless desc.finish == linkedReportFinish trialModule && desc.start == linkedReportStart trialModule do
      throw (IO.userError "inconsistent report layout")
    IO.FS.writeFile (dir / (name.toString ++ ".tsv")) s!"{selector}\t{first}\t{desc.start}\t{desc.finish}\n"

end NatHeadroom.Experiment

#eval NatHeadroom.Experiment.emit

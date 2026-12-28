import NatPowerExhaustion
import Fir.Compiler.NatBanks
import Batteries.Tactic.OpenPrivate

/-!
# Isolated workspace experiment for the wide arithmetic bug

Use the real linker with a private prefix, then specialize the arithmetic
helpers symbolically before validating and encoding. The compiler and its
public headroom definition are unchanged. This experiment takes only the
three simple wrappers with no pre-existing data or callbacks.

A multiplication has at most one result. Division can hold a remainder
buffer and the result. Reuse the production limb code and redirect *only*
temporary allocations to alternating slots. Neither slot is ever published.
-/

set_option autoImplicit false
namespace NatHeadroom.Experiment

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.NatBanks
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit Fir.Wasm.Emit.ResidentNatArithmetic
open private leftParam rightParam leftCountLocal rightCountLocal indexLocal divOutLocal
  resultLocal wordLocal validateInputs naturalCount divReturnFreshLeft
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

/-- In the division helper only the first slot, containing the temporary
remainder, can be released. A different pointer is an experiment failure. -/
private def retire : Function := {
  name := `fir_trial_retire
  params := #[(ptr, .tobject), (size, .uint32)]
  locals := #[]
  results := #[]
  body := [.localGet ptr, .i32Const .tobject (UInt32.ofNat first),
    .i32Ne, .ifElse [.unreachable] [], .ret] }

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

/-- Divisor and result each fit in one slot. The original implementation
continues to handle the single-limb case and arbitrarily large arguments. -/
private def divide (f privateFn : Function) : Function :=
  { f with body := validateInputs ++ naturalCount leftParam leftCountLocal ++
      naturalCount rightParam rightCountLocal ++ [
      .localGet rightCountLocal, .i32Const .uint32 1, .i32GtU,
      .localGet rightCountLocal, .i32Const .uint32 (UInt32.ofNat maxLimbs), .i32LeU, .i32And,
      .localGet leftCountLocal, .i32Const .uint32 (UInt32.ofNat maxLimbs), .i32LeU, .i32And,
      .ifElse (beginScope ++ [.localGet leftParam, .localGet rightParam,
        .call (.declaration privateFn.name), .call (.declaration publish.name), .ret]) []] ++ f.body }

private def helpers : Array Function :=
  #[takeSlot, scratch ResidentBigNumeric.allocateFunction,
    scratch ResidentNumeric.allocateOneLimbFunction, scratch ResidentNumeric.makeNaturalFunction, publish]

/-- Place the report using the linker's supported reserved prefix.
Add the end marker after reservation, when the memory has its final size.
The output must independently validate before it can be encoded. -/
def trial (m : Spec.Module) : Except String (Fir.Wasm.Module × ResidentPanicReport.Descriptor) := do
  let source ← lowerWithTailCalls m.program
  let base := BinaryNames.prepare source
  unless base.dataSegments.isEmpty do throw "requires empty static data"
  let exports := #[Symbol.binaryName `zero]
  let (linked, desc) ← (ResidentPanicReport.link
    { capacity := floorReportBytes, reservedPrefix := finish }
    (ResidentLinker.closedApplicationAvailablePolicy base exports) base).mapError reprStr
  unless linked.dataSegments.isEmpty && linked.imports.isEmpty && desc.start == finish do
    throw "unexpected link layout"
  let (replace, added) ←
    if linked.functions.any (·.name == powFunction.name) then pure (power, #[multiply])
    else
      let f := if linked.functions.any (·.name == modGenericName) then modGenericFunction else divGenericFunction
      let privateFn := scratch f `fir_trial_divide
      pure (divide f privateFn, #[privateFn, retire])
  unless linked.functions.any (·.name == replace.name) do throw "missing operation"
  let functions := linked.functions.map fun f => if f.name == replace.name then replace else f
  let out := {linked with functions := functions ++ helpers ++ added, dataSegments := #[marker]}
  let _ ← (validateModule out).mapError reprStr
  return (out, desc)

open FirTalos.Binary.BinaryModel FirTalos.Binary
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode

/-- Run the private layout at precisely the public counterexample's
frontier with the same arguments, sparse initial bytes and report reset.
Check the decoded descriptor, exported result and the exact heap cost.
This trial has no imported functions or cached addresses. -/
def powerResult (fuel : Nat) : Bool := Id.run do
  let .ok (out, desc) := trial NatHeadroom.pow | return false
  let .ok bytes := Fir.Wasm.Emit.encode out | return false
  let .ok m := decodeWasmModule bytes | return false
  let some (idx, _) := typedExportLookup bytes (Symbol.binaryName `zero) | return false
  unless m.imports.isEmpty && (reportDescriptor m).start == desc.start &&
      (reportDescriptor m).finish == desc.finish && desc.finish == linkedReportFinish out &&
      m.funcs.all (fun fn => FirTalos.ExecSteps.fits 0 fn.body) do return false
  let .Success [.i32 addr] st :=
    Wasm.run fuel m idx (PowTrap.initial m []) [.i32 83, .i32 7] {} | return false
  let .ok (reports, false) := readPanicReports st.mem (reportDescriptor m) | return false
  let word := fun off => st.mem.read32 (addr + UInt32.ofNat off)
  let low := st.mem.read64 (addr + UInt32.ofNat headerBytes)
  let high := st.mem.read64 (addr + UInt32.ofNat (headerBytes + naturalLimbBytes))
  return reports.isEmpty && addr.toNat == PowTrap.frontier &&
    readFrontier m st 0 == PowTrap.frontier + 48 &&
    word headerRefCountOffset == 1 && word headerAllocationBytesOffset == 48 &&
    word headerAux1Offset == 2 && low.toNat + high.toNat * UInt64.size == 3 ^ 41

#guard powerResult 256

def emit : IO Unit := do
  let dir : System.FilePath := ".deps/nat-headroom/banks"
  IO.FS.createDirAll dir
  for m in [NatHeadroom.div, NatHeadroom.mod, NatHeadroom.pow] do
    let name := m.program.decls[1]!.name
    let (trialModule, desc) ← IO.ofExcept (trial m)
    let bytes ← IO.ofExcept ((Fir.Wasm.Emit.encode trialModule).mapError reprStr)
    IO.FS.writeBinFile (dir / (name.toString ++ ".wasm")) bytes
    IO.println s!"{name}: {bytes.size} bytes, report at {desc.start}, frontier at {desc.finish}"
    unless desc.finish == linkedReportFinish trialModule && desc.start == linkedReportStart trialModule do
      throw (IO.userError "inconsistent report layout")
  IO.FS.writeFile (dir / "layout.tsv") s!"{selector}\t{first}\t{second}\t{finish}\t{finish + align8 (8 + floorReportBytes)}\n"

end NatHeadroom.Experiment

#eval NatHeadroom.Experiment.emit

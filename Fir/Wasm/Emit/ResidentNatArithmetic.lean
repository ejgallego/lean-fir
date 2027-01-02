module

public import Fir.Wasm.Emit.ResidentBigNumeric
public import Fir.Wasm.Emit.ResidentNatMultiplication
public import Fir.Wasm.Emit.ResidentCallSite
public import Fir.Wasm.Emit.ResidentNatShift
public import Fir.Wasm.Emit.ResidentReferenceCount
public import Fir.Wasm.Emit.ResidentRelease
meta import Fir.Wasm.Emit.ResidentBigNumeric
meta import Fir.Wasm.Emit.ResidentNatMultiplication
meta import Fir.Wasm.Emit.ResidentCallSite
meta import Fir.Wasm.Emit.ResidentNatShift
meta import Fir.Wasm.Emit.ResidentReferenceCount
meta import Fir.Wasm.Emit.ResidentRelease

@[expose] public section

namespace Fir.Wasm.Emit.ResidentNatArithmetic

open Fir.Wasm
open Fir.Wasm.Concrete
open Lean
open Lean.Compiler

/-!
# Generic Wasm-resident Nat arithmetic

This family closes the arithmetic frontier exercised by the production
lean-zip Level-1 entry without narrowing Lean Naturals to wasm32. It reuses the
accepted arbitrary-limb resident layout and the existing stack-safe Nat
add/sub/compare helpers. Small 32-bit multiplication takes a direct word path;
larger multiplication uses base-2^32 schoolbook accumulation over the existing
64-bit limbs. Division checks short quotients by a streaming subtraction
before falling back to the structured bit walker.
-/

inductive LinkError where
  | invalidInput (error : SymbolicError)
  | missingHelper (name : Name)
  | reservedDeclaration (name : Name)
  | incompatibleExternal (name : Name)
  | incompatibleMemory
  | invalidOutput (error : SymbolicError)
  | callSite (error : ResidentCallSite.Error)
  deriving Inhabited, Repr

private def u32 (value : Nat) : UInt32 := UInt32.ofNat value

def externalDeclarations : Array Name := #[
  `Nat.mul, `Nat.pow, `Nat.land, `Nat.lor, `Nat.div, `Nat.mod, `Nat.shiftLeft,
  `Int.mul]

def externalName (declaration : Name) : Name :=
  ResidentNumeric.externalName declaration

def externalHelperNames : Array Name := externalDeclarations.map externalName

def mulGenericName : Name := `fir_nat_mul_generic
def divGenericName : Name := `fir_nat_div_generic
def modGenericName : Name := `fir_nat_mod_generic
def internalHelperNames : Array Name := #[mulGenericName, divGenericName, modGenericName]

private def leftParam : FVarId := ⟨`left⟩
private def rightParam : FVarId := ⟨`right⟩
private def valueParam : FVarId := ⟨`value⟩
private def indexParam : FVarId := ⟨`index⟩
private def countParam : FVarId := ⟨`count⟩
private def resultParam : FVarId := ⟨`resultAddress⟩

private def leftCountLocal : FVarId := ⟨`leftCount⟩
private def rightCountLocal : FVarId := ⟨`rightCount⟩
private def countLocal : FVarId := ⟨`countValue⟩
private def indexLocal : FVarId := ⟨`indexValue⟩
private def partCountLocal : FVarId := ⟨`partCount⟩
private def partIndexLocal : FVarId := ⟨`partIndex⟩
private def limbIndexLocal : FVarId := ⟨`limbIndex⟩
private def bitIndexLocal : FVarId := ⟨`bitIndex⟩
private def wordLocal : FVarId := ⟨`word⟩
private def lowLocal : FVarId := ⟨`lowValue⟩
private def highLocal : FVarId := ⟨`highValue⟩
private def leftLowLocal : FVarId := ⟨`leftLow⟩
private def leftHighLocal : FVarId := ⟨`leftHigh⟩
private def rightLowLocal : FVarId := ⟨`rightLow⟩
private def rightHighLocal : FVarId := ⟨`rightHigh⟩
private def carryLocal : FVarId := ⟨`carry⟩
private def lastLocal : FVarId := ⟨`lastNonzero⟩
private def scaledLocal : FVarId := ⟨`scaled⟩
private def rawLocal : FVarId := ⟨`raw⟩
private def raw64Local : FVarId := ⟨`raw64⟩
private def savedScratchLocal : FVarId := ⟨`savedScratch⟩
private def objectResultLocal : FVarId := ⟨`objectResult⟩
private def resultLocal : FVarId := ⟨`resultValue⟩
private def inlineLeftLocal : FVarId := ⟨`_fir_inline_Nat_binary_left⟩
private def inlineRightLocal : FVarId := ⟨`_fir_inline_Nat_binary_right⟩
private def inlineLeftPayloadLocal : FVarId :=
  ⟨`_fir_inline_Nat_binary_left_payload⟩
private def inlineRightPayloadLocal : FVarId :=
  ⟨`_fir_inline_Nat_binary_right_payload⟩
private def inlineProductLocal : FVarId := ⟨`_fir_inline_Nat_mul_product⟩
private def inlineResultLocal : FVarId := ⟨`_fir_inline_Nat_binary_result⟩
private def temporaryLocal : FVarId := ⟨`temporary⟩
private def addendLocal : FVarId := ⟨`addend⟩
private def multiplierLocal : FVarId := ⟨`multiplier⟩
private def factorLocal : FVarId := ⟨`factor⟩
private def remainderLocal : FVarId := ⟨`remainder⟩
private def quotientLocal : FVarId := ⟨`quotient⟩
private def comparisonLocal : FVarId := ⟨`comparison⟩


private def mulSmallLoop : FVarId := ⟨`natMulSmallLoop⟩
private def landScanLoop : FVarId := ⟨`natLandScanLoop⟩
private def landWriteLoop : FVarId := ⟨`natLandWriteLoop⟩
private def lorWriteLoop : FVarId := ⟨`natLorWriteLoop⟩
private def powPartLoop : FVarId := ⟨`natPowPartLoop⟩
private def powBitLoop : FVarId := ⟨`natPowBitLoop⟩

private def equalsConst (kind : AbiKind) (value : UInt32) : List Instruction :=
  [.i32Const kind value, .i32Eq]

private def trapWhenTrue (condition : List Instruction) : List Instruction :=
  condition ++ [.ifElse [.unreachable] []]

private def scale8 (source destination : FVarId) : List Instruction := [
  .localGet source,
  .localGet source,
  .i32Add,
  .localSet destination,
  .localGet destination,
  .localGet destination,
  .i32Add,
  .localSet destination,
  .localGet destination,
  .localGet destination,
  .i32Add,
  .localSet destination]

private def limbStore (result index scaled value : FVarId) (offset : Nat) :
    List Instruction :=
  scale8 index scaled ++ [
    .localGet result,
    .i32Const .uint32 (u32 headerBytes),
    .i32Add,
    .localGet scaled,
    .i32Add,
    .localGet value,
    .i32Store .uint32 (u32 offset)]

private def retypeRawResult : List Instruction := [
  .localSet rawLocal,
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet rawLocal,
  .i32Store .uint32 0,
  .i32Const .uint32 0,
  .i32Load .tobject 0,
  .localSet objectResultLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0,
  .localGet objectResultLocal,
  .ret]

private def returnImmediate (word : UInt32) : List Instruction := [
  .i32Const .tobject word,
  .ret]

private def makeNaturalResult (low high : FVarId) : List Instruction := [
  .localGet low,
  .localGet high,
  .call (.declaration ResidentNumeric.makeNaturalName)] ++ retypeRawResult

private def releaseLocal (value : FVarId) : List Instruction :=
  ResidentRelease.checkedDecrementLocal value

private def naturalCount (value destination : FVarId) : List Instruction := [
  .localGet value,
  .call (.declaration ResidentBigNumeric.naturalCountName),
  .localSet destination]

private def naturalPart (value part destination : FVarId) : List Instruction := [
  .localGet part,
  .i32Const .uint32 1,
  .i32And,
  .ifElse
    [.localGet value,
      .localGet part,
      .i32Const .uint32 1,
      .i32ShrU,
      .call (.declaration ResidentBigNumeric.naturalHighName),
      .localSet destination]
    [.localGet value,
      .localGet part,
      .i32Const .uint32 1,
      .i32ShrU,
      .call (.declaration ResidentBigNumeric.naturalLowName),
      .localSet destination]]

private def validateInputs : List Instruction := [
  .localGet leftParam,
  .call (.declaration ResidentBigNumeric.validateNaturalName),
  .localGet rightParam,
  .call (.declaration ResidentBigNumeric.validateNaturalName)]

private def compareValues (left right destination : FVarId) : List Instruction := [
  .localGet left,
  .i32Const .uint32 0,
  .localGet right,
  .i32Const .uint32 0,
  .call (.declaration ResidentBigNumeric.compareName),
  .localSet destination]

private def smallMulBody : List Instruction := [
  .localGet leftParam,
  .i32Const .uint32 0,
  .call (.declaration ResidentBigNumeric.naturalLowName),
  .localSet leftLowLocal,
  .i32Const .uint32 0,
  .localSet leftHighLocal,
  .localGet rightParam,
  .i32Const .uint32 0,
  .call (.declaration ResidentBigNumeric.naturalLowName),
  .localSet wordLocal,
  .i32Const .uint32 0,
  .localSet lowLocal,
  .i32Const .uint32 0,
  .localSet highLocal,
  .loop mulSmallLoop [
    .localGet wordLocal,
    .i32Const .uint32 0,
    .i32Eq,
    .ifElse (makeNaturalResult lowLocal highLocal) [],
    .localGet wordLocal,
    .i32Const .uint32 1,
    .i32And,
    .ifElse [
      .localGet lowLocal,
      .localGet leftLowLocal,
      .i32Add,
      .localSet rightLowLocal,
      .localGet rightLowLocal,
      .localGet lowLocal,
      .i32LtU,
      .localSet carryLocal,
      .localGet highLocal,
      .localGet leftHighLocal,
      .i32Add,
      .localGet carryLocal,
      .i32Add,
      .localSet highLocal,
      .localGet rightLowLocal,
      .localSet lowLocal] [],
    .localGet wordLocal,
    .i32Const .uint32 1,
    .i32ShrU,
    .localSet wordLocal,
    .localGet leftLowLocal,
    .i32Const .uint32 31,
    .i32ShrU,
    .localSet carryLocal,
    .localGet leftLowLocal,
    .localGet leftLowLocal,
    .i32Add,
    .localSet leftLowLocal,
    .localGet leftHighLocal,
    .localGet leftHighLocal,
    .i32Add,
    .localGet carryLocal,
    .i32Add,
    .localSet leftHighLocal,
    .br mulSmallLoop]]

def mulGenericFunction : Function :=
  ResidentNatMultiplication.function mulGenericName

private def callGenericMul : List Instruction := [
  .localGet leftParam,
  .localGet rightParam,
  .call (.declaration mulGenericName),
  .ret]

private def immediateMulBody : List Instruction :=
  ResidentBigNumeric.immediateNaturalPayload leftParam ++ [
    .i64ExtendI32U .uint64] ++
  ResidentBigNumeric.immediateNaturalPayload rightParam ++ [
    .i64ExtendI32U .uint64,
    .i64Mul,
    .localSet raw64Local,
    .localGet raw64Local,
    .i32WrapI64 .uint32,
    .localSet lowLocal,
    .localGet raw64Local,
    .i64Const .uint64 32,
    .i64ShrU,
    .i32WrapI64 .uint32,
    .localSet highLocal] ++
  makeNaturalResult lowLocal highLocal

private def checkedMulBody : List Instruction :=
  validateInputs ++ naturalCount leftParam leftCountLocal ++
    naturalCount rightParam rightCountLocal ++ [
    .localGet leftCountLocal,
    .i32Const .uint32 1,
    .i32Eq,
    .localGet rightCountLocal,
    .i32Const .uint32 1,
    .i32Eq,
    .i32And,
    .ifElse ([
      .localGet leftParam,
      .i32Const .uint32 0,
      .call (.declaration ResidentBigNumeric.naturalHighName),
      .i32Const .uint32 0,
      .i32Eq,
      .localGet rightParam,
      .i32Const .uint32 0,
      .call (.declaration ResidentBigNumeric.naturalHighName),
      .i32Const .uint32 0,
      .i32Eq,
      .i32And,
      .ifElse smallMulBody callGenericMul]) callGenericMul]

@[no_expose] def mulFunction : Function := {
  name := externalName `Nat.mul
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := #[(leftCountLocal, .uint32), (rightCountLocal, .uint32),
    (countLocal, .uint32), (partCountLocal, .uint32),
    (partIndexLocal, .uint32), (bitIndexLocal, .uint32),
    (wordLocal, .uint32), (leftLowLocal, .uint32),
    (leftHighLocal, .uint32), (rightLowLocal, .uint32),
    (lowLocal, .uint32), (highLocal, .uint32), (carryLocal, .uint32),
    (resultLocal, .tobject), (temporaryLocal, .tobject),
    (addendLocal, .tobject), (multiplierLocal, .tobject),
    (rawLocal, .uint32), (raw64Local, .uint64),
    (savedScratchLocal, .uint32),
    (objectResultLocal, .tobject)]
  body := ResidentBigNumeric.withImmediateNaturalPair leftParam rightParam
    immediateMulBody checkedMulBody }

@[no_expose] def intMulFunction : Function :=
  ResidentNatMultiplication.integerFunction (externalName `Int.mul)

private def landParts : List Instruction := [
  .localGet leftParam,
  .localGet indexLocal,
  .call (.declaration ResidentBigNumeric.naturalLowName),
  .localGet rightParam,
  .localGet indexLocal,
  .call (.declaration ResidentBigNumeric.naturalLowName),
  .i32And,
  .localSet lowLocal,
  .localGet leftParam,
  .localGet indexLocal,
  .call (.declaration ResidentBigNumeric.naturalHighName),
  .localGet rightParam,
  .localGet indexLocal,
  .call (.declaration ResidentBigNumeric.naturalHighName),
  .i32And,
  .localSet highLocal]

private def allocateNatural : List Instruction := [
  .i32Const .uint32 ObjectKind.natural.code,
  .i32Const .uint32 bigNaturalMarker,
  .i32Const .uint32 0,
  .localGet lastLocal,
  .call (.declaration ResidentBigNumeric.allocateName),
  .localSet rawLocal]

private def landWriteBody : List Instruction := [
  .localGet indexLocal,
  .localGet lastLocal,
  .i32Eq,
  .ifElse ([.localGet rawLocal] ++ retypeRawResult) []] ++ landParts ++
  limbStore rawLocal indexLocal scaledLocal lowLocal 0 ++
  limbStore rawLocal indexLocal scaledLocal highLocal 4 ++ [
  .localGet indexLocal,
  .i32Const .uint32 1,
  .i32Add,
  .localSet indexLocal,
  .br landWriteLoop]

private def landFinish : List Instruction := [
  .localGet lastLocal,
  .i32Const .uint32 0,
  .i32Eq,
  .ifElse (returnImmediate 1) [],
  .localGet lastLocal,
  .i32Const .uint32 1,
  .i32Eq,
  .ifElse ([.i32Const .uint32 0, .localSet indexLocal] ++ landParts ++
    makeNaturalResult lowLocal highLocal) [],
  .i32Const .uint32 0,
  .localSet indexLocal] ++ allocateNatural ++ [
  .loop landWriteLoop landWriteBody]

private def landScanBody : List Instruction := [
  .localGet indexLocal,
  .localGet countLocal,
  .i32Eq,
  .ifElse landFinish []] ++ landParts ++ [
  .localGet lowLocal,
  .i32Const .uint32 0,
  .i32Eq,
  .localGet highLocal,
  .i32Const .uint32 0,
  .i32Eq,
  .i32And,
  .ifElse [] [
    .localGet indexLocal,
    .i32Const .uint32 1,
    .i32Add,
    .localSet lastLocal],
  .localGet indexLocal,
  .i32Const .uint32 1,
  .i32Add,
  .localSet indexLocal,
  .br landScanLoop]

@[no_expose] def landFunction : Function := {
  name := externalName `Nat.land
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := #[(leftCountLocal, .uint32), (rightCountLocal, .uint32),
    (countLocal, .uint32), (indexLocal, .uint32), (lastLocal, .uint32),
    (lowLocal, .uint32), (highLocal, .uint32), (scaledLocal, .uint32),
    (rawLocal, .uint32), (savedScratchLocal, .uint32),
    (objectResultLocal, .tobject)]
  body := validateInputs ++ naturalCount leftParam leftCountLocal ++
    naturalCount rightParam rightCountLocal ++ [
    .localGet leftCountLocal,
    .localGet rightCountLocal,
    .i32LtU,
    .ifElse [.localGet leftCountLocal, .localSet countLocal]
      [.localGet rightCountLocal, .localSet countLocal],
    .i32Const .uint32 0,
    .localSet indexLocal,
    .i32Const .uint32 0,
    .localSet lastLocal,
    .loop landScanLoop landScanBody] }

/- `naturalLow` and `naturalHigh` deliberately assume a valid limb index for
heap-backed values.  Unlike `Nat.land`, OR walks the larger operand, so each
load must be guarded by that operand's actual limb count. -/
private def lorParts : List Instruction := [
  .localGet indexLocal,
  .localGet leftCountLocal,
  .i32LtU,
  .ifElse
    [.localGet leftParam,
      .localGet indexLocal,
      .call (.declaration ResidentBigNumeric.naturalLowName),
      .localSet leftLowLocal]
    [.i32Const .uint32 0, .localSet leftLowLocal],
  .localGet indexLocal,
  .localGet rightCountLocal,
  .i32LtU,
  .ifElse
    [.localGet rightParam,
      .localGet indexLocal,
      .call (.declaration ResidentBigNumeric.naturalLowName),
      .localSet rightLowLocal]
    [.i32Const .uint32 0, .localSet rightLowLocal],
  .localGet leftLowLocal,
  .localGet rightLowLocal,
  .i32Or,
  .localSet lowLocal,
  .localGet indexLocal,
  .localGet leftCountLocal,
  .i32LtU,
  .ifElse
    [.localGet leftParam,
      .localGet indexLocal,
      .call (.declaration ResidentBigNumeric.naturalHighName),
      .localSet leftHighLocal]
    [.i32Const .uint32 0, .localSet leftHighLocal],
  .localGet indexLocal,
  .localGet rightCountLocal,
  .i32LtU,
  .ifElse
    [.localGet rightParam,
      .localGet indexLocal,
      .call (.declaration ResidentBigNumeric.naturalHighName),
      .localSet rightHighLocal]
    [.i32Const .uint32 0, .localSet rightHighLocal],
  .localGet leftHighLocal,
  .localGet rightHighLocal,
  .i32Or,
  .localSet highLocal]

private def lorWriteBody : List Instruction := [
  .localGet indexLocal,
  .localGet lastLocal,
  .i32Eq,
  .ifElse ([.localGet rawLocal] ++ retypeRawResult) []] ++ lorParts ++
  limbStore rawLocal indexLocal scaledLocal lowLocal 0 ++
  limbStore rawLocal indexLocal scaledLocal highLocal 4 ++ [
  .localGet indexLocal,
  .i32Const .uint32 1,
  .i32Add,
  .localSet indexLocal,
  .br lorWriteLoop]

@[no_expose] def lorFunction : Function := {
  name := externalName `Nat.lor
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := #[(leftCountLocal, .uint32), (rightCountLocal, .uint32),
    (indexLocal, .uint32), (lastLocal, .uint32),
    (leftLowLocal, .uint32), (leftHighLocal, .uint32),
    (rightLowLocal, .uint32), (rightHighLocal, .uint32),
    (lowLocal, .uint32), (highLocal, .uint32), (scaledLocal, .uint32),
    (rawLocal, .uint32), (savedScratchLocal, .uint32),
    (objectResultLocal, .tobject)]
  body := validateInputs ++ naturalCount leftParam leftCountLocal ++
    naturalCount rightParam rightCountLocal ++ [
    .localGet leftCountLocal,
    .localGet rightCountLocal,
    .i32GtU,
    .ifElse [.localGet leftCountLocal, .localSet lastLocal]
      [.localGet rightCountLocal, .localSet lastLocal],
    .localGet lastLocal,
    .i32Const .uint32 1,
    .i32Eq,
    .ifElse ([.i32Const .uint32 0, .localSet indexLocal] ++ lorParts ++
      makeNaturalResult lowLocal highLocal) [],
    .i32Const .uint32 0,
    .localSet indexLocal] ++ allocateNatural ++ [
    .loop lorWriteLoop lorWriteBody] }

private def asNaturalObject : List Instruction :=
  [.i64ExtendI32U .uint64, .i32WrapI64 .tobject]

private def limbAddress (ptr idx : FVarId) (shift : UInt32) : List Instruction := [
  .localGet ptr, .i32Const .uint32 (u32 headerBytes), .i32Add,
  .localGet idx, .i32Const .uint32 shift, .i32Shl, .i32Add]

private def allocateNaturalLimbs (countVar dest : FVarId) : List Instruction := [
  .i32Const .uint32 ObjectKind.natural.code,
  .i32Const .uint32 bigNaturalMarker,
  .i32Const .uint32 0,
  .localGet countVar,
  .call (.declaration ResidentBigNumeric.allocateName),
  .localSet dest]

/-- Load 64-bit limb `idx` from a validated natural `ptr` (immediate or heap). -/
private def loadNaturalLimb (ptr idx dest : FVarId) : List Instruction := [
  .localGet ptr, .i32Const .uint32 1, .i32And,
  .ifElse
    [.localGet ptr, .i32Const .uint32 1, .i32ShrU,
      .i64ExtendI32U .uint64, .localSet dest]
    (limbAddress ptr idx 3 ++ [.i64Load .uint64 0, .localSet dest])]

/-- Return `makeNatural` of a 64-bit value held in `val64`. -/
private def returnNatural64 (val64 : FVarId) : List Instruction := [
  .localGet val64, .i32WrapI64 .uint32,
  .localGet val64, .i64Const .uint64 32, .i64ShrU, .i32WrapI64 .uint32,
  .call (.declaration ResidentNumeric.makeNaturalName)] ++ asNaturalObject ++ [.ret]

private def computePartCount (value count : FVarId) : List Instruction := [
  .localGet count,
  .localGet count,
  .i32Add,
  .localSet partCountLocal,
  .localGet value,
  .localGet count,
  .i32Const .uint32 1,
  .i32Sub,
  .call (.declaration ResidentBigNumeric.naturalHighName),
  .i32Const .uint32 0,
  .i32Eq,
  .ifElse [
    .localGet partCountLocal,
    .i32Const .uint32 1,
    .i32Sub,
    .localSet partCountLocal] []]

private def powBase64Local : FVarId := ⟨`powBase64⟩
private def powLimit64Local : FVarId := ⟨`powLimit64⟩
private def powValue64Local : FVarId := ⟨`powValue64⟩
private def powWordLoop : FVarId := ⟨`natPowWordLoop⟩

private def powBaseWordsLocal : FVarId := ⟨`powBaseWords⟩
private def powLoLimbsLocal : FVarId := ⟨`powLoLimbs⟩
private def powHiLimbsLocal : FVarId := ⟨`powHiLimbs⟩
private def powCapLimbsLocal : FVarId := ⟨`powCapLimbs⟩
private def powCapWordsLocal : FVarId := ⟨`powCapWords⟩
private def powCurWordsLocal : FVarId := ⟨`powCurWords⟩
private def powModeLocal : FVarId := ⟨`powMode⟩
private def powBufLocal : FVarId := ⟨`powBuf⟩
private def powShiftLocal : FVarId := ⟨`powShift⟩
private def powColLocal : FVarId := ⟨`powCol⟩
private def powColLimitLocal : FVarId := ⟨`powColLimit⟩
private def powInnerLocal : FVarId := ⟨`powInner⟩
private def powInnerEndLocal : FVarId := ⟨`powInnerEnd⟩
private def powAuxLocal : FVarId := ⟨`powAux⟩
private def powAux2Local : FVarId := ⟨`powAux2⟩
private def powExp64Local : FVarId := ⟨`powExp64⟩
private def powBaseLoMLocal : FVarId := ⟨`powBaseLoM⟩
private def powBaseLoBLocal : FVarId := ⟨`powBaseLoB⟩
private def powBaseHiMLocal : FVarId := ⟨`powBaseHiM⟩
private def powBaseHiBLocal : FVarId := ⟨`powBaseHiB⟩
private def powAccLoMLocal : FVarId := ⟨`powAccLoM⟩
private def powAccLoBLocal : FVarId := ⟨`powAccLoB⟩
private def powAccHiMLocal : FVarId := ⟨`powAccHiM⟩
private def powAccHiBLocal : FVarId := ⟨`powAccHiB⟩
private def powU0Local : FVarId := ⟨`powU0⟩
private def powU1Local : FVarId := ⟨`powU1⟩
private def powV0Local : FVarId := ⟨`powV0⟩
private def powV1Local : FVarId := ⟨`powV1⟩
private def powP00Local : FVarId := ⟨`powP00⟩
private def powP01Local : FVarId := ⟨`powP01⟩
private def powP10Local : FVarId := ⟨`powP10⟩
private def powMidLocal : FVarId := ⟨`powMid⟩
private def powLo64Local : FVarId := ⟨`powLo64⟩
private def powHi64Local : FVarId := ⟨`powHi64⟩

/-- Address of 32-bit word `idx` inside heap natural block `base`. -/
private def powWordAddr (base idx : FVarId) : List Instruction := [
  .localGet base,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localGet idx,
  .i32Const .uint32 2,
  .i32Shl,
  .i32Add]

/-- Address of 64-bit limb `idx` inside heap natural block `base`. -/
private def powLimbAddr (base idx : FVarId) : List Instruction := [
  .localGet base,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localGet idx,
  .i32Const .uint32 3,
  .i32Shl,
  .i32Add]

/-- Multiply normalized dyadic bounds `(m1, b1)` and `(m2, b2)`, where `(m, b)`
represents `m * 2^(b - 64)` with `2^63 ≤ m < 2^64`. Rounds down when
`roundUp = false` and up when `roundUp = true`. Safe when `mDst`/`bDst` alias
inputs. -/
private def powIntervalMul (m1 b1 m2 b2 mDst bDst : FVarId) (roundUp : Bool) :
    List Instruction :=
  [ .localGet m1, .i64Const .uint64 0xffffffff, .i64And, .localSet powU0Local,
    .localGet m1, .i64Const .uint64 32, .i64ShrU, .localSet powU1Local,
    .localGet m2, .i64Const .uint64 0xffffffff, .i64And, .localSet powV0Local,
    .localGet m2, .i64Const .uint64 32, .i64ShrU, .localSet powV1Local,
    .localGet powU0Local, .localGet powV0Local, .i64Mul, .localSet powP00Local,
    .localGet powU0Local, .localGet powV1Local, .i64Mul, .localSet powP01Local,
    .localGet powU1Local, .localGet powV0Local, .i64Mul, .localSet powP10Local,
    .localGet powP00Local, .i64Const .uint64 32, .i64ShrU,
    .localGet powP01Local, .i64Const .uint64 0xffffffff, .i64And, .i64Add,
    .localGet powP10Local, .i64Const .uint64 0xffffffff, .i64And, .i64Add,
    .localSet powMidLocal,
    .localGet powP00Local, .i64Const .uint64 0xffffffff, .i64And,
    .localGet powMidLocal, .i64Const .uint64 32, .i64Shl, .i64Or,
    .localSet powLo64Local,
    .localGet powU1Local, .localGet powV1Local, .i64Mul,
    .localGet powP01Local, .i64Const .uint64 32, .i64ShrU, .i64Add,
    .localGet powP10Local, .i64Const .uint64 32, .i64ShrU, .i64Add,
    .localGet powMidLocal, .i64Const .uint64 32, .i64ShrU, .i64Add,
    .localSet powHi64Local,
    .localGet b1, .localGet b2, .i64Add, .localSet bDst ] ++
  if !roundUp then [
    .localGet powHi64Local, .i64Const .uint64 0x8000000000000000, .i64GeU,
    .ifElse
      [.localGet powHi64Local, .localSet mDst]
      [ .localGet powHi64Local, .i64Const .uint64 1, .i64Shl,
        .localGet powLo64Local, .i64Const .uint64 63, .i64ShrU, .i64Or,
        .localSet mDst,
        .localGet bDst, .i64Const .uint64 1, .i64Sub, .localSet bDst ] ]
  else [
    .localGet powHi64Local, .i64Const .uint64 0x8000000000000000, .i64GeU,
    .ifElse
      [ .localGet powHi64Local, .localSet mDst,
        .localGet powLo64Local, .localSet powP00Local ]
      [ .localGet powHi64Local, .i64Const .uint64 1, .i64Shl,
        .localGet powLo64Local, .i64Const .uint64 63, .i64ShrU, .i64Or,
        .localSet mDst,
        .localGet bDst, .i64Const .uint64 1, .i64Sub, .localSet bDst,
        .localGet powLo64Local, .i64Const .uint64 1, .i64Shl, .localSet powP00Local ],
    .localGet powP00Local, .i64Const .uint64 0, .i64Ne,
    .ifElse [
      .localGet mDst, .i64Const .uint64 0xffffffffffffffff, .i64Eq,
      .ifElse
        [ .i64Const .uint64 0x8000000000000000, .localSet mDst,
          .localGet bDst, .i64Const .uint64 1, .i64Add, .localSet bDst ]
        [ .localGet mDst, .i64Const .uint64 1, .i64Add, .localSet mDst ] ] [] ]

/-- Initialize normalized 64-bit lower/upper bounds `(baseLoM, baseLoB)` and
`(baseHiM, baseHiB)` for `leftParam` (`≥ 2`). -/
private def powInitBounds : List Instruction :=
  let tailLoop : FVarId := ⟨`natPowTailLoop⟩
  [ .localGet powBase64Local, .i64Clz, .localSet powU0Local,
    .localGet leftCountLocal, .i64ExtendI32U .uint64, .i64Const .uint64 6, .i64Shl,
    .localGet powU0Local, .i64Sub, .localSet powBaseLoBLocal,
    .i32Const .uint32 0, .localSet powAux2Local,
    .localGet leftCountLocal, .i32Const .uint32 1, .i32Eq,
    .ifElse
      [ .localGet powBase64Local, .localGet powU0Local, .i64Shl,
        .localSet powBaseLoMLocal ]
      ([ .localGet leftCountLocal, .i32Const .uint32 2, .i32Sub,
          .localSet partIndexLocal ] ++
        powLimbAddr leftParam partIndexLocal ++ [
          .i64Load .uint64 0, .localSet powV0Local,
          .localGet powU0Local, .i64Eqz,
          .ifElse
            [ .localGet powBase64Local, .localSet powBaseLoMLocal,
              .localGet powV0Local, .i64Const .uint64 0, .i64Ne,
              .ifElse [.i32Const .uint32 1, .localSet powAux2Local] [] ]
            [ .localGet powBase64Local, .localGet powU0Local, .i64Shl,
              .localGet powV0Local, .i64Const .uint64 64, .localGet powU0Local,
              .i64Sub, .i64ShrU, .i64Or, .localSet powBaseLoMLocal,
              .localGet powV0Local, .localGet powU0Local, .i64Shl,
              .i64Const .uint64 0, .i64Ne,
              .ifElse [.i32Const .uint32 1, .localSet powAux2Local] [] ],
          .i32Const .uint32 0, .localSet powAuxLocal,
          .loop tailLoop [
            .localGet powAuxLocal, .localGet partIndexLocal, .i32LtU,
            .ifElse [
              .localGet powAux2Local, .i32Eqz,
              .ifElse (powLimbAddr leftParam powAuxLocal ++ [
                .i64Load .uint64 0, .i64Const .uint64 0, .i64Ne,
                .ifElse [.i32Const .uint32 1, .localSet powAux2Local] [],
                .localGet powAuxLocal, .i32Const .uint32 1, .i32Add,
                .localSet powAuxLocal,
                .br tailLoop]) []] []]]),
    .localGet powAux2Local, .i32Eqz,
    .ifElse
      [ .localGet powBaseLoMLocal, .localSet powBaseHiMLocal,
        .localGet powBaseLoBLocal, .localSet powBaseHiBLocal ]
      [ .localGet powBaseLoMLocal, .i64Const .uint64 0xffffffffffffffff, .i64Eq,
        .ifElse
          [ .i64Const .uint64 0x8000000000000000, .localSet powBaseHiMLocal,
            .localGet powBaseLoBLocal, .i64Const .uint64 1, .i64Add,
            .localSet powBaseHiBLocal ]
          [ .localGet powBaseLoMLocal, .i64Const .uint64 1, .i64Add,
            .localSet powBaseHiMLocal,
            .localGet powBaseLoBLocal, .localSet powBaseHiBLocal ] ] ]

/-- Compute tight 64-bit interval limb bounds `L_lo ≤ limbs(left^exp64) ≤ L_hi ≤ L_lo + 1`
in registers for `2 ≤ exp64 < 2^35`, trapping with the OOM marker if the lower
bound already exceeds Wasm32 natural capacity. -/
private def powComputeLimbBounds : List Instruction :=
  let boundsLoop : FVarId := ⟨`natPowBoundsLoop⟩
  powInitBounds ++ [
    .localGet powBaseLoMLocal, .localSet powAccLoMLocal,
    .localGet powBaseLoBLocal, .localSet powAccLoBLocal,
    .localGet powBaseHiMLocal, .localSet powAccHiMLocal,
    .localGet powBaseHiBLocal, .localSet powAccHiBLocal,
    .i32Const .uint32 63,
    .localGet powExp64Local, .i64Clz, .i32WrapI64 .uint32,
    .i32Sub, .localSet bitIndexLocal,
    .loop boundsLoop [
      .localGet bitIndexLocal,
      .ifElse ([
        .localGet bitIndexLocal, .i32Const .uint32 1, .i32Sub,
        .localSet bitIndexLocal] ++
        powIntervalMul powAccLoMLocal powAccLoBLocal powAccLoMLocal powAccLoBLocal
          powAccLoMLocal powAccLoBLocal false ++
        powIntervalMul powAccHiMLocal powAccHiBLocal powAccHiMLocal powAccHiBLocal
          powAccHiMLocal powAccHiBLocal true ++ [
        .localGet powExp64Local, .localGet bitIndexLocal, .i64ExtendI32U .uint64,
        .i64ShrU, .i64Const .uint64 1, .i64And, .i32WrapI64 .uint32,
        .ifElse
          (powIntervalMul powAccLoMLocal powAccLoBLocal powBaseLoMLocal powBaseLoBLocal
            powAccLoMLocal powAccLoBLocal false ++
           powIntervalMul powAccHiMLocal powAccHiBLocal powBaseHiMLocal powBaseHiBLocal
            powAccHiMLocal powAccHiBLocal true) [] ,
        .localGet powAccLoBLocal, .i64Const .uint64 34359738368, .i64GtU,
        .ifElse [.call (.declaration ResidentAllocator.oomTrapName)] [],
        .br boundsLoop]) []],
    .localGet powAccLoBLocal, .i64Const .uint64 1, .i64Sub,
    .i64Const .uint64 6, .i64ShrU, .i64Const .uint64 1, .i64Add,
    .localSet powAccLoBLocal,
    .localGet powAccHiBLocal, .i64Const .uint64 1, .i64Sub,
    .i64Const .uint64 6, .i64ShrU, .i64Const .uint64 1, .i64Add,
    .localSet powAccHiBLocal,
    .localGet powAccLoBLocal, .i64Const .uint64 536870907, .i64GeU,
    .ifElse [.call (.declaration ResidentAllocator.oomTrapName)] [],
    .localGet powAccLoBLocal, .i32WrapI64 .uint32, .localSet powLoLimbsLocal,
    .localGet powAccHiBLocal, .i32WrapI64 .uint32, .localSet powHiLimbsLocal]

/-- Read-only peek of the allocator's exact-size free list for `reqBytesLocal`.
Sets `destLocal` to the first matching dead block address, or `0` if none. -/
private def powPeekFreeList (reqBytesLocal destLocal : FVarId) (tag : String) :
    List Instruction :=
  let doneLbl : FVarId := ⟨Name.mkSimple s!"natPowPeekDone_{tag}"⟩
  let loopLbl : FVarId := ⟨Name.mkSimple s!"natPowPeekLoop_{tag}"⟩
  ResidentAllocator.bucketAddressBody reqBytesLocal powAuxLocal ++ [
    .localGet powAuxLocal, .i32Load .uint32 0, .localSet destLocal,
    .block doneLbl [
      .loop loopLbl [
        .localGet destLocal,
        .ifElse [
          .localGet destLocal,
          .i32Load .uint32 (u32 headerAllocationBytesOffset),
          .localGet reqBytesLocal, .i32Eq,
          .ifElse [.br doneLbl] [
            .localGet destLocal,
            .i32Load .uint32 (u32 ResidentAllocator.freeListLinkOffset),
            .localSet destLocal,
            .br loopLbl]] []]]]

/-- Choose the single exact working buffer (`mode 0..3`) with zero transient
public allocations. -/
private def powSelectBuffer : List Instruction := [
  .localGet powLoLimbsLocal, .localGet powHiLimbsLocal, .i32Eq,
  .ifElse
    (allocateNaturalLimbs powLoLimbsLocal powBufLocal ++ [
      .localGet powLoLimbsLocal, .localSet powCapLimbsLocal,
      .i32Const .uint32 0, .localSet powModeLocal])
    ([ .i32Const .uint32 (u32 headerBytes),
        .localGet powHiLimbsLocal, .i32Const .uint32 3, .i32Shl, .i32Add,
        .localSet powAux2Local ] ++
      powPeekFreeList powAux2Local powBufLocal "hi" ++ [
      .localGet powBufLocal,
      .ifElse [
        .localGet powHiLimbsLocal, .localSet powCapLimbsLocal,
        .i32Const .uint32 1, .localSet powModeLocal]
        ([ .i32Const .uint32 (u32 headerBytes),
            .localGet powLoLimbsLocal, .i32Const .uint32 3, .i32Shl, .i32Add,
            .localSet powAux2Local ] ++
          powPeekFreeList powAux2Local powBufLocal "lo" ++ [
          .localGet powBufLocal,
          .ifElse [
            .localGet powLoLimbsLocal, .localSet powCapLimbsLocal,
            .i32Const .uint32 2, .localSet powModeLocal]
            (allocateNaturalLimbs powLoLimbsLocal powBufLocal ++ [
              .localGet powLoLimbsLocal, .localSet powCapLimbsLocal,
              .i32Const .uint32 3, .localSet powModeLocal])])]),
  .localGet powCapLimbsLocal, .i32Const .uint32 1, .i32Shl,
  .localSet powCapWordsLocal]

/-- Promote a straddling `k`-limb working buffer (`mode = 2` or `3`) to the
confirmed final `k + 1` limbs (`mode = 0`), either allocating `k + 1` limbs and
copying `powCurWordsLocal` words (mode 2) or extending the bump block in place
by 8 bytes (mode 3). Preserves `powAccLoMLocal` and all loop indices. -/
private def powPromote (tag : String) : List Instruction :=
  let copyLoop : FVarId := ⟨Name.mkSimple s!"natPowPromCopy_{tag}"⟩
  [ .localGet powModeLocal, .i32Const .uint32 2, .i32Eq,
    .ifElse
      (allocateNaturalLimbs powHiLimbsLocal powAux2Local ++ [
        .i32Const .uint32 0, .localSet powAuxLocal,
        .loop copyLoop [
          .localGet powAuxLocal, .localGet powCurWordsLocal, .i32LtU,
          .ifElse
            (powWordAddr powAux2Local powAuxLocal ++
              powWordAddr powBufLocal powAuxLocal ++ [
              .i32Load .uint32 0, .i32Store .uint32 0,
              .localGet powAuxLocal, .i32Const .uint32 1, .i32Add,
              .localSet powAuxLocal,
              .br copyLoop]) []],
        .localGet powAux2Local, .localSet powBufLocal])
      [ .call (.declaration ResidentAllocator.frontierName),
        .localSet powAuxLocal,
        .localGet powAuxLocal, .i32Const .uint32 8, .i32Add,
        .localSet powAux2Local,
        .localGet powAux2Local, .localGet powAuxLocal, .i32LtU,
        .ifElse [.call (.declaration ResidentAllocator.oomTrapName)] [],
        .localGet powAux2Local, .i32Const .uint32 1, .i32Sub,
        .i32Const .uint32 16, .i32ShrU, .i32Const .uint32 1, .i32Add,
        .localSet powAuxLocal,
        .memorySize, .localGet powAuxLocal, .i32LtU,
        .ifElse [
          .localGet powAuxLocal, .memorySize, .i32Sub, .memoryGrow,
          .i32Const .uint32 4294967295, .i32Eq,
          .ifElse [.call (.declaration ResidentAllocator.oomTrapName)] []] [],
        .localGet powAux2Local,
        .call (.declaration ResidentAllocator.setFrontierName),
        .localGet powBufLocal,
        .i32Const .uint32 (u32 headerBytes),
        .localGet powHiLimbsLocal, .i32Const .uint32 3, .i32Shl, .i32Add,
        .i32Store .uint32 (u32 headerAllocationBytesOffset),
        .localGet powBufLocal, .localGet powHiLimbsLocal,
        .i32Store .uint32 (u32 headerAux1Offset) ],
    .localGet powHiLimbsLocal, .localSet powCapLimbsLocal,
    .localGet powHiLimbsLocal, .i32Const .uint32 1, .i32Shl,
    .localSet powCapWordsLocal,
    .i32Const .uint32 0, .localSet powModeLocal ]

/-- In-place MSB-first Comba binary exponentiation inside `powBufLocal`. -/
private def powCombaRun : List Instruction :=
  let initCopy : FVarId := ⟨`natPowInitCopy⟩
  let combaLoop : FVarId := ⟨`natPowCombaLoop⟩
  let sqShift : FVarId := ⟨`natPowSqShift⟩
  let sqCol : FVarId := ⟨`natPowSqCol⟩
  let sqInner : FVarId := ⟨`natPowSqInner⟩
  let mulShift : FVarId := ⟨`natPowMulShift⟩
  let mulCol : FVarId := ⟨`natPowMulCol⟩
  let mulInner : FVarId := ⟨`natPowMulInner⟩
  computePartCount leftParam leftCountLocal ++ [
    .localGet partCountLocal, .localSet powBaseWordsLocal,
    .i32Const .uint32 0, .localSet powAuxLocal,
    .loop initCopy [
      .localGet powAuxLocal, .localGet powBaseWordsLocal, .i32LtU,
      .ifElse
        (naturalPart leftParam powAuxLocal wordLocal ++
          powWordAddr powBufLocal powAuxLocal ++ [
          .localGet wordLocal, .i32Store .uint32 0,
          .localGet powAuxLocal, .i32Const .uint32 1, .i32Add,
          .localSet powAuxLocal,
          .br initCopy]) []],
    .localGet powBaseWordsLocal, .localSet powCurWordsLocal,
    .i32Const .uint32 63,
    .localGet powExp64Local, .i64Clz, .i32WrapI64 .uint32,
    .i32Sub, .localSet bitIndexLocal,
    .loop combaLoop [
      .localGet bitIndexLocal,
      .ifElse ([
        .localGet bitIndexLocal, .i32Const .uint32 1, .i32Sub,
        .localSet bitIndexLocal,
        -- 1. In-place Comba squaring: x ← x * x
        .localGet powCurWordsLocal, .localGet powCapLimbsLocal, .i32GtU,
        .ifElse (powPromote "sq") [],
        .localGet powCapWordsLocal, .localGet powCurWordsLocal, .i32Sub,
        .localSet powShiftLocal,
        .localGet powCurWordsLocal, .localSet powInnerLocal,
        .loop sqShift [
          .localGet powInnerLocal,
          .ifElse ([
            .localGet powInnerLocal, .i32Const .uint32 1, .i32Sub,
            .localSet powInnerLocal,
            .localGet powShiftLocal, .localGet powInnerLocal, .i32Add,
            .localSet powAuxLocal] ++
            powWordAddr powBufLocal powAuxLocal ++
            powWordAddr powBufLocal powInnerLocal ++ [
            .i32Load .uint32 0, .i32Store .uint32 0,
            .br sqShift]) []],
        .i64Const .uint64 0, .localSet powAccLoMLocal,
        .i64Const .uint64 0, .localSet powAccLoBLocal,
        .localGet powCurWordsLocal, .i32Const .uint32 1, .i32Shl,
        .i32Const .uint32 1, .i32Sub, .localSet powColLimitLocal,
        .i32Const .uint32 0, .localSet powColLocal,
        .loop sqCol [
          .localGet powColLocal, .localGet powColLimitLocal, .i32LtU,
          .ifElse ([
            .localGet powColLocal, .localGet powCurWordsLocal, .i32LtU,
            .ifElse
              [ .i32Const .uint32 0, .localSet powInnerLocal,
                .localGet powColLocal, .localSet powInnerEndLocal ]
              [ .localGet powColLocal, .localGet powCurWordsLocal, .i32Sub,
                .i32Const .uint32 1, .i32Add, .localSet powInnerLocal,
                .localGet powCurWordsLocal, .i32Const .uint32 1, .i32Sub,
                .localSet powInnerEndLocal ],
            .loop sqInner [
              .localGet powInnerLocal, .localGet powInnerEndLocal, .i32LeU,
              .ifElse ([
                .localGet powShiftLocal, .localGet powInnerLocal, .i32Add,
                .localSet powAuxLocal,
                .localGet powShiftLocal,
                .localGet powColLocal, .localGet powInnerLocal, .i32Sub, .i32Add,
                .localSet powAux2Local] ++
                powWordAddr powBufLocal powAuxLocal ++ [
                .i32Load .uint32 0, .i64ExtendI32U .uint64] ++
                powWordAddr powBufLocal powAux2Local ++ [
                .i32Load .uint32 0, .i64ExtendI32U .uint64,
                .i64Mul, .localSet powAccHiMLocal,
                .localGet powAccLoMLocal, .localGet powAccHiMLocal, .i64Add,
                .localSet powAccHiBLocal,
                .localGet powAccHiBLocal, .localGet powAccLoMLocal, .i64LtU,
                .ifElse [
                  .localGet powAccLoBLocal, .i64Const .uint64 1, .i64Add,
                  .localSet powAccLoBLocal] [],
                .localGet powAccHiBLocal, .localSet powAccLoMLocal,
                .localGet powInnerLocal, .i32Const .uint32 1, .i32Add,
                .localSet powInnerLocal,
                .br sqInner]) []]] ++
            powWordAddr powBufLocal powColLocal ++ [
            .localGet powAccLoMLocal, .i32WrapI64 .uint32, .i32Store .uint32 0,
            .localGet powAccLoMLocal, .i64Const .uint64 32, .i64ShrU,
            .localGet powAccLoBLocal, .i64Const .uint64 32, .i64Shl, .i64Or,
            .localSet powAccLoMLocal,
            .localGet powAccLoBLocal, .i64Const .uint64 32, .i64ShrU,
            .localSet powAccLoBLocal,
            .localGet powColLocal, .i32Const .uint32 1, .i32Add,
            .localSet powColLocal,
            .br sqCol]) []],
        .localGet powAccLoMLocal, .i32WrapI64 .uint32, .localSet powAuxLocal,
        .localGet powAuxLocal,
        .ifElse
          (powWordAddr powBufLocal powColLimitLocal ++ [
            .localGet powAuxLocal, .i32Store .uint32 0,
            .localGet powColLimitLocal, .i32Const .uint32 1, .i32Add,
            .localSet powCurWordsLocal])
          [.localGet powColLimitLocal, .localSet powCurWordsLocal],
        -- 2. If exponent bit is set: in-place Comba multiply-by-base x ← x * left
        .localGet powExp64Local, .localGet bitIndexLocal, .i64ExtendI32U .uint64,
        .i64ShrU, .i64Const .uint64 1, .i64And, .i32WrapI64 .uint32,
        .ifElse [
          .localGet powCurWordsLocal, .localGet powBaseWordsLocal, .i32Add,
          .i32Const .uint32 1, .i32Sub, .localSet powColLimitLocal,
          .localGet powColLimitLocal, .localGet powCapWordsLocal, .i32GtU,
          .ifElse (powPromote "mul") [],
          .localGet powCapWordsLocal, .localGet powCurWordsLocal, .i32Sub,
          .localSet powShiftLocal,
          .localGet powCurWordsLocal, .localSet powInnerLocal,
          .loop mulShift [
            .localGet powInnerLocal,
            .ifElse ([
              .localGet powInnerLocal, .i32Const .uint32 1, .i32Sub,
              .localSet powInnerLocal,
              .localGet powShiftLocal, .localGet powInnerLocal, .i32Add,
              .localSet powAuxLocal] ++
              powWordAddr powBufLocal powAuxLocal ++
              powWordAddr powBufLocal powInnerLocal ++ [
              .i32Load .uint32 0, .i32Store .uint32 0,
              .br mulShift]) []],
          .i64Const .uint64 0, .localSet powAccLoMLocal,
          .i64Const .uint64 0, .localSet powAccLoBLocal,
          .i32Const .uint32 0, .localSet powColLocal,
          .loop mulCol [
            .localGet powColLocal, .localGet powColLimitLocal, .i32LtU,
            .ifElse ([
              .localGet powColLocal, .localGet powBaseWordsLocal, .i32LtU,
              .ifElse
                [.i32Const .uint32 0, .localSet powInnerLocal]
                [ .localGet powColLocal, .localGet powBaseWordsLocal, .i32Sub,
                  .i32Const .uint32 1, .i32Add, .localSet powInnerLocal ],
              .localGet powColLocal, .localGet powCurWordsLocal, .i32LtU,
              .ifElse
                [.localGet powColLocal, .localSet powInnerEndLocal]
                [ .localGet powCurWordsLocal, .i32Const .uint32 1, .i32Sub,
                  .localSet powInnerEndLocal ],
              .loop mulInner [
                .localGet powInnerLocal, .localGet powInnerEndLocal, .i32LeU,
                .ifElse ([
                  .localGet powShiftLocal, .localGet powInnerLocal, .i32Add,
                  .localSet powAuxLocal,
                  .localGet powColLocal, .localGet powInnerLocal, .i32Sub,
                  .localSet powAux2Local] ++
                  naturalPart leftParam powAux2Local wordLocal ++
                  powWordAddr powBufLocal powAuxLocal ++ [
                  .i32Load .uint32 0, .i64ExtendI32U .uint64,
                  .localGet wordLocal, .i64ExtendI32U .uint64,
                  .i64Mul, .localSet powAccHiMLocal,
                  .localGet powAccLoMLocal, .localGet powAccHiMLocal, .i64Add,
                  .localSet powAccHiBLocal,
                  .localGet powAccHiBLocal, .localGet powAccLoMLocal, .i64LtU,
                  .ifElse [
                    .localGet powAccLoBLocal, .i64Const .uint64 1, .i64Add,
                    .localSet powAccLoBLocal] [],
                  .localGet powAccHiBLocal, .localSet powAccLoMLocal,
                  .localGet powInnerLocal, .i32Const .uint32 1, .i32Add,
                  .localSet powInnerLocal,
                  .br mulInner]) []]] ++
              powWordAddr powBufLocal powColLocal ++ [
              .localGet powAccLoMLocal, .i32WrapI64 .uint32, .i32Store .uint32 0,
              .localGet powAccLoMLocal, .i64Const .uint64 32, .i64ShrU,
              .localGet powAccLoBLocal, .i64Const .uint64 32, .i64Shl, .i64Or,
              .localSet powAccLoMLocal,
              .localGet powAccLoBLocal, .i64Const .uint64 32, .i64ShrU,
              .localSet powAccLoBLocal,
              .localGet powColLocal, .i32Const .uint32 1, .i32Add,
              .localSet powColLocal,
              .br mulCol]) []],
          .localGet powAccLoMLocal, .i32WrapI64 .uint32, .localSet powAuxLocal,
          .localGet powAuxLocal,
          .ifElse ([
            .localGet powColLimitLocal, .localGet powCapWordsLocal, .i32Eq,
            .ifElse ([
              .localGet powCapWordsLocal, .localSet powCurWordsLocal] ++
              powPromote "carry" ++ [
              .localGet powAccLoMLocal, .i32WrapI64 .uint32,
              .localSet powAuxLocal]) []] ++
            powWordAddr powBufLocal powColLimitLocal ++ [
            .localGet powAuxLocal, .i32Store .uint32 0,
            .localGet powColLimitLocal, .i32Const .uint32 1, .i32Add,
            .localSet powCurWordsLocal])
            [.localGet powColLimitLocal, .localSet powCurWordsLocal] ] [],
        .br combaLoop]) []]]

/-- Finalize the working buffer (`mode 0..3`) and return the canonical heap
natural object. -/
private def powFinalize : List Instruction :=
  let finishCopy : FVarId := ⟨`natPowFinishCopy⟩
  [ .localGet powCurWordsLocal, .i32Const .uint32 1, .i32And,
    .ifElse (powWordAddr powBufLocal powCurWordsLocal ++ [
      .i32Const .uint32 0, .i32Store .uint32 0]) [],
    .localGet powModeLocal, .i32Const .uint32 1, .i32Eq,
    .ifElse [
      .localGet powCurWordsLocal, .i32Const .uint32 1, .i32Add,
      .i32Const .uint32 1, .i32ShrU, .localSet powAuxLocal,
      .localGet powAuxLocal, .localGet powHiLimbsLocal, .i32Eq,
      .ifElse
        (allocateNaturalLimbs powHiLimbsLocal rawLocal)
        (allocateNaturalLimbs powLoLimbsLocal rawLocal ++ [
          .i32Const .uint32 0, .localSet powAuxLocal,
          .loop finishCopy [
            .localGet powAuxLocal, .localGet powLoLimbsLocal, .i32LtU,
            .ifElse
              (powLimbAddr rawLocal powAuxLocal ++
                powLimbAddr powBufLocal powAuxLocal ++ [
                .i64Load .uint64 0, .i64Store .uint64 0,
                .localGet powAuxLocal, .i32Const .uint32 1, .i32Add,
                .localSet powAuxLocal,
                .br finishCopy]) []]])] [
      .localGet powModeLocal, .i32Const .uint32 2, .i32Eq,
      .ifElse
        (allocateNaturalLimbs powLoLimbsLocal rawLocal)
        [.localGet powBufLocal, .localSet rawLocal]],
    .localGet rawLocal] ++ asNaturalObject ++ [.ret]

private def powGeneric : List Instruction :=
  let exp1Copy : FVarId := ⟨`natPowExp1Copy⟩
  naturalCount rightParam rightCountLocal ++ [
    .localGet rightCountLocal, .i32Const .uint32 1, .i32GtU,
    .ifElse [.call (.declaration ResidentAllocator.oomTrapName)] [],
    .i32Const .uint32 0, .localSet powAuxLocal] ++
  loadNaturalLimb rightParam powAuxLocal powExp64Local ++ [
    .localGet powExp64Local, .i64Const .uint64 34359738368, .i64GeU,
    .ifElse [.call (.declaration ResidentAllocator.oomTrapName)] [],
    .localGet powExp64Local, .i64Const .uint64 1, .i64Eq,
    .ifElse
      (allocateNaturalLimbs leftCountLocal rawLocal ++ [
        .i32Const .uint32 0, .localSet powAuxLocal,
        .loop exp1Copy [
          .localGet powAuxLocal, .localGet leftCountLocal, .i32LtU,
          .ifElse
            (powLimbAddr rawLocal powAuxLocal ++
              powLimbAddr leftParam powAuxLocal ++ [
              .i64Load .uint64 0, .i64Store .uint64 0,
              .localGet powAuxLocal, .i32Const .uint32 1, .i32Add,
              .localSet powAuxLocal,
              .br exp1Copy]) []],
        .localGet rawLocal] ++ asNaturalObject ++ [.ret]) []] ++
  powComputeLimbBounds ++ powSelectBuffer ++ powCombaRun ++ powFinalize

/-- Try a single-limb base and a positive tagged exponent. For a base of
at least two the loop succeeds or detects overflow within 64 iterations.
The division is outside the loop. Neither the operands nor memory change
before the one final conversion, so overflow can fall through safely. -/
private def powTryWord : List Instruction :=
  ResidentBigNumeric.immediateNaturalPayload rightParam ++ [
  .localSet wordLocal,
  .i64Const .uint64 0xffffffffffffffff, .localGet powBase64Local,
  .i64DivU, .localSet powLimit64Local,
  .i64Const .uint64 1, .localSet powValue64Local,
  .loop powWordLoop [
    .localGet powLimit64Local, .localGet powValue64Local, .i64LtU,
    .ifElse [] [
      .localGet powValue64Local, .localGet powBase64Local, .i64Mul,
      .localSet powValue64Local,
      .localGet wordLocal, .i32Const .uint32 1, .i32Sub, .localSet wordLocal,
      .localGet wordLocal,
      .ifElse [.br powWordLoop] (returnNatural64 powValue64Local)]]]

/-- A power of two has a single set bit. Check the entire base, including
the limbs below the leading one. Compute the destination *limb* and bit
separately so even unrepresentably large powers cannot wrap. -/
private def powSingleBit : List Instruction :=
  let generic : FVarId := ⟨`natPowGeneric⟩
  let checked : FVarId := ⟨`natPowChecked⟩
  let scan : FVarId := ⟨`natPowScan⟩
  let write : FVarId := ⟨`natPowWrite⟩
  [.block generic ([
    .localGet rightParam, .i32Const .uint32 1, .i32And, .i32Eqz,
    .ifElse [.br generic] [],
    .localGet powBase64Local, .localGet powBase64Local, .i64Const .uint64 1, .i64Sub,
    .i64And, .i64Eqz, .ifElse [] [.br generic],
    .i32Const .uint32 0, .localSet partIndexLocal,
    .block checked [
      .loop scan ([
        .localGet partIndexLocal, .localGet indexLocal, .i32Eq,
        .ifElse [.br checked] []] ++
        limbAddress leftParam partIndexLocal 3 ++ [
        .i64Load .uint64 0, .i64Eqz, .ifElse [] [.br generic],
        .localGet partIndexLocal, .i32Const .uint32 1, .i32Add, .localSet partIndexLocal,
        .br scan])]] ++
    ResidentBigNumeric.immediateNaturalPayload rightParam ++ [
    .i64ExtendI32U .uint64, .localSet powLimit64Local,
    .i64Const .uint64 63, .localGet powBase64Local, .i64Clz, .i64Sub,
    .localGet powLimit64Local, .i64Mul, .localSet powValue64Local,
    -- count = topIndex * exponent + (topBit * exponent) / 64 + 1
    .localGet indexLocal, .i64ExtendI32U .uint64, .localGet powLimit64Local, .i64Mul,
    .localGet powValue64Local, .i64Const .uint64 6, .i64ShrU, .i64Add,
    .i64Const .uint64 1, .i64Add, .localSet powLimit64Local,
    -- Saturate before narrowing. The big-number allocator rejects this
    -- count with the usual exhaustion marker before any payload write.
    .localGet powLimit64Local, .i64Const .uint64 0xffffffff, .i64GtU,
    .ifElse [.i32Const .uint32 0xffffffff, .localSet partCountLocal]
      [.localGet powLimit64Local, .i32WrapI64 .uint32, .localSet partCountLocal]] ++
    allocateNaturalLimbs partCountLocal rawLocal ++ [
    .localGet partCountLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal,
    .i32Const .uint32 0, .localSet partIndexLocal,
    .loop write ([
      .localGet partIndexLocal, .localGet indexLocal, .i32LtU,
      .ifElse (limbAddress rawLocal partIndexLocal 3 ++ [
        .i64Const .uint64 0, .i64Store .uint64 0,
        .localGet partIndexLocal, .i32Const .uint32 1, .i32Add, .localSet partIndexLocal,
        .br write]) []])] ++
    limbAddress rawLocal indexLocal 3 ++ [
    .i64Const .uint64 1, .localGet powValue64Local, .i64Shl, .i64Store .uint64 0,
    .localGet rawLocal] ++ asNaturalObject ++ [.ret])]

/-- Validate before taking even an immediate shortcut. After the first two
tests the base is at least two and the exponent is positive. Its top limb
also serves to recognize powers of two when the register trial overflows. -/
private def powDispatch : List Instruction :=
  validateInputs ++ [
    .localGet rightParam, .i32Const .tobject 1, .i32Eq,
    .ifElse (returnImmediate 3) [],
    .localGet leftParam, .i32Const .uint32 5, .i32LtU,
    .ifElse [.localGet leftParam, .ret] []] ++
  naturalCount leftParam leftCountLocal ++ [
    .localGet leftCountLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
  loadNaturalLimb leftParam indexLocal powBase64Local ++ [
    .localGet leftCountLocal, .i32Const .uint32 1, .i32Eq,
    .localGet rightParam, .i32And,
    .ifElse powTryWord []]

@[no_expose] def powFunction : Function := {
  name := externalName `Nat.pow
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := #[(leftCountLocal, .uint32), (indexLocal, .uint32),
    (wordLocal, .uint32), (powBase64Local, .uint64),
    (powLimit64Local, .uint64), (powValue64Local, .uint64),
    (partCountLocal, .uint32), (partIndexLocal, .uint32), (rawLocal, .uint32),
    (rightCountLocal, .uint32), (bitIndexLocal, .uint32),
    (powBaseWordsLocal, .uint32), (powLoLimbsLocal, .uint32),
    (powHiLimbsLocal, .uint32), (powCapLimbsLocal, .uint32),
    (powCapWordsLocal, .uint32), (powCurWordsLocal, .uint32),
    (powModeLocal, .uint32), (powBufLocal, .uint32),
    (powShiftLocal, .uint32), (powColLocal, .uint32),
    (powColLimitLocal, .uint32), (powInnerLocal, .uint32),
    (powInnerEndLocal, .uint32), (powAuxLocal, .uint32),
    (powAux2Local, .uint32), (powExp64Local, .uint64),
    (powBaseLoMLocal, .uint64), (powBaseLoBLocal, .uint64),
    (powBaseHiMLocal, .uint64), (powBaseHiBLocal, .uint64),
    (powAccLoMLocal, .uint64), (powAccLoBLocal, .uint64),
    (powAccHiMLocal, .uint64), (powAccHiBLocal, .uint64),
    (powU0Local, .uint64), (powU1Local, .uint64),
    (powV0Local, .uint64), (powV1Local, .uint64),
    (powP00Local, .uint64), (powP01Local, .uint64),
    (powP10Local, .uint64), (powMidLocal, .uint64),
    (powLo64Local, .uint64), (powHi64Local, .uint64)]
  body := powDispatch ++ (powSingleBit ++ powGeneric) }

private def shiftBits : FVarId := ⟨`shiftBits⟩
private def shiftCarry : FVarId := ⟨`shiftCarry⟩

/-- The carry of the current limb. A Wasm shift by 64 would act as a
shift by zero, so a whole-limb shift needs its own case. -/
private def leftCarry : List Instruction := [
  .localGet shiftBits, .i64Eqz,
  .ifElse [.i64Const .uint64 0, .localSet shiftCarry] [
    .localGet raw64Local, .i64Const .uint64 64, .localGet shiftBits,
    .i64Sub, .i64ShrU, .localSet shiftCarry]]

/-- For nonzero x the exact count is the number of input limbs, plus
the whole-limb offset, plus a possible carry from the top limb.
Saturate shifts ≥ 2^35 before narrowing. Even the offset alone then
exceeds the allocator's Wasm32 limit, and the count sum cannot wrap. -/
private def shiftLeftLimbs : List Instruction :=
  let zeros : FVarId := ⟨`shiftZeros⟩
  let write : FVarId := ⟨`shiftWrite⟩
  naturalCount rightParam rightCountLocal ++ [
    .i32Const .uint32 0, .localSet indexLocal,
    .localGet rightCountLocal, .i32Const .uint32 1, .i32Eq,
    .ifElse (loadNaturalLimb rightParam indexLocal shiftBits)
      [.i64Const .uint64 34359738368, .localSet shiftBits],
    .localGet shiftBits, .i64Const .uint64 34359738368, .i64LtU,
    .ifElse [
      .localGet shiftBits, .i64Const .uint64 6, .i64ShrU,
      .i32WrapI64 .uint32, .localSet partCountLocal]
      [.i32Const .uint32 536870912, .localSet partCountLocal],
    .localGet shiftBits, .i64Const .uint64 63, .i64And, .localSet shiftBits] ++
  naturalCount leftParam leftCountLocal ++ [
    .localGet leftCountLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
  loadNaturalLimb leftParam indexLocal raw64Local ++ leftCarry ++ [
    .localGet leftCountLocal, .localGet partCountLocal, .i32Add,
    .localGet shiftCarry, .i64Eqz, .i32Eqz, .i32Add, .localSet countLocal,
    .localGet countLocal, .i32Const .uint32 1, .i32Eq,
    .ifElse ([
      .localGet raw64Local, .localGet shiftBits, .i64Shl, .localSet raw64Local] ++
      returnNatural64 raw64Local) []] ++
  allocateNaturalLimbs countLocal rawLocal ++ [
    .i32Const .uint32 0, .localSet partIndexLocal,
    .loop zeros [
      .localGet partIndexLocal, .localGet partCountLocal, .i32LtU,
      .ifElse (limbAddress rawLocal partIndexLocal 3 ++ [
        .i64Const .uint64 0, .i64Store .uint64 0,
        .localGet partIndexLocal, .i32Const .uint32 1, .i32Add, .localSet partIndexLocal,
        .br zeros]) []],
    .i32Const .uint32 0, .localSet indexLocal,
    .i64Const .uint64 0, .localSet shiftCarry,
    .loop write (loadNaturalLimb leftParam indexLocal raw64Local ++
      limbAddress rawLocal partIndexLocal 3 ++ [
        .localGet raw64Local, .localGet shiftBits, .i64Shl,
        .localGet shiftCarry, .i64Or, .i64Store .uint64 0] ++ leftCarry ++ [
        .localGet partIndexLocal, .i32Const .uint32 1, .i32Add, .localSet partIndexLocal,
        .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localSet indexLocal,
        .localGet indexLocal, .localGet leftCountLocal, .i32LtU, .ifElse [.br write] []]),
    .localGet shiftCarry, .i64Eqz,
    .ifElse [] (limbAddress rawLocal partIndexLocal 3 ++ [
      .localGet shiftCarry, .i64Store .uint64 0]),
    .localGet rawLocal] ++ asNaturalObject ++ [.ret]

/-- Shift directly into a fresh exact-size result, including when a heap
operand is shifted by zero. No power-of-two object is materialized. -/
@[no_expose] def shiftLeftFunction : Function := {
  name := externalName `Nat.shiftLeft
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := #[(leftCountLocal, .uint32), (rightCountLocal, .uint32),
    (indexLocal, .uint32), (partIndexLocal, .uint32), (partCountLocal, .uint32),
    (countLocal, .uint32), (rawLocal, .uint32), (shiftBits, .uint64),
    (raw64Local, .uint64), (shiftCarry, .uint64)]
  body := validateInputs ++ [
    .localGet leftParam, .i32Const .tobject 1, .i32Eq,
    .ifElse (returnImmediate 1) [
      .localGet rightParam, .i32Const .tobject 1, .i32Eq,
      .localGet leftParam, .i32And,
      .ifElse [.localGet leftParam, .ret] shiftLeftLimbs]] }

/-- Arbitrary-precision division and remainder. Single-limb divisors and
short quotients use registers. The wide path reversibly uses the dividend
payload between calls. All paths preserve both inputs at return and OOM
and allocate at most the canonical result. -/

private def divLocal (s : String) : FVarId := ⟨Name.str `natDiv s⟩
private def divB64Local : FVarId := divLocal "b64"
private def divRem64Local : FVarId := divLocal "rem64"
private def divCur64Local : FVarId := divLocal "cur64"
private def divTmp64Local : FVarId := divLocal "tmp64"
private def divAux64Local : FVarId := divLocal "aux64"
private def divQCountLocal : FVarId := divLocal "qCount"
private def divQ64Local : FVarId := divLocal "q64"
private def divOutLocal : FVarId := divLocal "out"
private def divAddrLocal : FVarId := divLocal "addr"

/-- Load 32-bit digit `idx` (`< 2 * count`) from a validated natural `ptr`. -/
private def divLoadDigit32 (ptr idx dest : FVarId) : List Instruction := [
  .localGet ptr, .i32Const .uint32 1, .i32And,
  .ifElse
    [.localGet idx, .i32Eqz,
      .ifElse
        [.localGet ptr, .i32Const .uint32 1, .i32ShrU, .localSet dest]
        [.i32Const .uint32 0, .localSet dest]]
    (limbAddress ptr idx 2 ++ [.i32Load .uint32 0, .localSet dest])]

/-- Return a fresh owned canonical copy of `leftParam` (immediate returned
directly; heap natural copied into an exact-size allocation). -/
private def divReturnFreshLeft (tag : String) : List Instruction := [
  .localGet leftParam, .i32Const .uint32 1, .i32And,
  .ifElse [.localGet leftParam, .ret] (
    allocateNaturalLimbs leftCountLocal divOutLocal ++ [
    .i32Const .uint32 0, .localSet indexLocal,
    .block (divLocal (tag ++ "Done")) [
      .loop (divLocal (tag ++ "Loop")) ([
        .localGet indexLocal, .localGet leftCountLocal, .i32Eq,
        .ifElse [.br (divLocal (tag ++ "Done"))] []] ++
        limbAddress divOutLocal indexLocal 3 ++
        limbAddress leftParam indexLocal 3 ++ [
        .i64Load .uint64 0, .i64Store .uint64 0,
        .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localSet indexLocal,
        .br (divLocal (tag ++ "Loop"))])],
    .localGet divOutLocal] ++ asNaturalObject ++ [.ret])]

/-- Single-limb divisor (`nb == 1`, `left > right ≥ 1`): zero heap scratch. -/
private def divSingleLimbBody (withQuotient : Bool) : List Instruction := [
  -- Fast path: right == 1 (tagged 3).
  .localGet rightParam, .i32Const .tobject 3, .i32Eq,
  .ifElse (if withQuotient then divReturnFreshLeft "copyOne" else returnImmediate 1) [],
  .i32Const .uint32 0, .localSet indexLocal] ++
  loadNaturalLimb rightParam indexLocal divB64Local ++
  (if withQuotient then [
    .localGet leftCountLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
    loadNaturalLimb leftParam indexLocal divRem64Local ++ [
    .localGet divRem64Local, .localGet divB64Local, .i64LtU,
    .ifElse
      [.localGet leftCountLocal, .i32Const .uint32 1, .i32Sub, .localSet divQCountLocal]
      [.localGet leftCountLocal, .localSet divQCountLocal],
    .localGet divQCountLocal, .i32Const .uint32 1, .i32GtU,
    .ifElse (allocateNaturalLimbs divQCountLocal quotientLocal) [],
    .i64Const .uint64 0, .localSet divQ64Local]
  else []) ++ [
  .i64Const .uint64 0, .localSet divRem64Local,
  -- Subcase 2b: b64 < 2^32 (direct 64-by-32 division per 32-bit digit).
  .localGet divB64Local, .i64Const .uint64 32, .i64ShrU, .i64Eqz,
  .ifElse ([
    .localGet leftCountLocal, .i32Const .uint32 1, .i32Shl, .localSet partIndexLocal,
    .block (divLocal "s32Done") [
      .loop (divLocal "s32Loop") ([
        .localGet partIndexLocal, .i32Eqz,
        .ifElse [.br (divLocal "s32Done")] [],
        .localGet partIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet partIndexLocal] ++
        divLoadDigit32 leftParam partIndexLocal wordLocal ++ [
        .localGet divRem64Local, .i64Const .uint64 32, .i64Shl,
        .localGet wordLocal, .i64ExtendI32U .uint64, .i64Or, .localSet divCur64Local,
        .localGet divCur64Local, .localGet divB64Local, .i64RemU, .localSet divRem64Local] ++
        (if withQuotient then [
          .localGet partIndexLocal,
          .localGet divQCountLocal, .i32Const .uint32 1, .i32Shl, .i32LtU,
          .ifElse [
            .localGet divCur64Local, .localGet divB64Local, .i64DivU,
            .localSet divTmp64Local,
            .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
            .ifElse [
              .localGet partIndexLocal, .i32Eqz,
              .ifElse
                [.localGet divQ64Local, .localGet divTmp64Local, .i64Or, .localSet divQ64Local]
                [.localGet divQ64Local,
                  .localGet divTmp64Local, .i64Const .uint64 32, .i64Shl,
                  .i64Or, .localSet divQ64Local]]
              (limbAddress quotientLocal partIndexLocal 2 ++ [
                .localGet divTmp64Local, .i32WrapI64 .uint32, .i32Store .uint32 0])] []]
        else []) ++ [
        .br (divLocal "s32Loop")])] ] ++
    (if withQuotient then [
      .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
      .ifElse (returnNatural64 divQ64Local)
        ([.localGet quotientLocal] ++ asNaturalObject ++ [.ret])]
    else returnNatural64 divRem64Local))
    -- Subcase 2c: 2^32 ≤ b64 < 2^64 (64-bit register shift-subtract per limb).
    ([.localGet leftCountLocal, .localSet limbIndexLocal,
      .block (divLocal "s64Done") [
        .loop (divLocal "s64Loop") ([
          .localGet limbIndexLocal, .i32Eqz,
          .ifElse [.br (divLocal "s64Done")] [],
          .localGet limbIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet limbIndexLocal] ++
          loadNaturalLimb leftParam limbIndexLocal divCur64Local ++ [
          .i64Const .uint64 0, .localSet divAux64Local,
          .i32Const .uint32 64, .localSet bitIndexLocal,
          .block (divLocal "s64BitDone") [
            .loop (divLocal "s64BitLoop") ([
              .localGet bitIndexLocal, .i32Eqz,
              .ifElse [.br (divLocal "s64BitDone")] [],
              .localGet bitIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet bitIndexLocal,
              -- topCarry in divTmp64Local (0 or 1)
              .localGet divRem64Local, .i64Const .uint64 63, .i64ShrU, .localSet divTmp64Local,
              .localGet divRem64Local, .i64Const .uint64 1, .i64Shl,
              .localGet divCur64Local, .localGet bitIndexLocal, .i64ExtendI32U .uint64,
              .i64ShrU, .i64Const .uint64 1, .i64And,
              .i64Or, .localSet divRem64Local,
              .localGet divTmp64Local, .i64Const .uint64 0, .i64Ne,
              .localGet divRem64Local, .localGet divB64Local, .i64GeU, .i32Or,
              .ifElse ([
                .localGet divRem64Local, .localGet divB64Local, .i64Sub,
                .localSet divRem64Local] ++
                (if withQuotient then [
                  .localGet divAux64Local,
                  .i64Const .uint64 1, .localGet bitIndexLocal, .i64ExtendI32U .uint64,
                  .i64Shl, .i64Or, .localSet divAux64Local]
                else [])) [],
              .br (divLocal "s64BitLoop")])]] ++
          (if withQuotient then [
            .localGet limbIndexLocal, .localGet divQCountLocal, .i32LtU,
            .ifElse [
              .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
              .ifElse [.localGet divAux64Local, .localSet divQ64Local]
                (limbAddress quotientLocal limbIndexLocal 3 ++ [
                  .localGet divAux64Local, .i64Store .uint64 0])] []]
          else []) ++ [
          .br (divLocal "s64Loop")])] ] ++
      (if withQuotient then [
        .localGet divQCountLocal, .i32Const .uint32 1, .i32Eq,
        .ifElse (returnNatural64 divQ64Local)
          ([.localGet quotientLocal] ++ asNaturalObject ++ [.ret])]
      else returnNatural64 divRem64Local))]

/-- Shift the next high bit of the digit in divAux64Local into the
remainder. Subtract the divisor when possible and record that decision. -/
private def divMultiStep : List Instruction :=
  let tag := "divide"
  [.localGet divAux64Local, .i64Const .uint64 63, .i64ShrU, .localSet divRem64Local,
  -- Shift rawLocal[0 .. nb - 1] left by 1 bit in place.
  .i32Const .uint32 0, .localSet indexLocal,
  .block (divLocal (tag ++ "ShlDone")) [
    .loop (divLocal (tag ++ "ShlLoop")) ([
      .localGet indexLocal, .localGet rightCountLocal, .i32Eq,
      .ifElse [.br (divLocal (tag ++ "ShlDone"))] []] ++
      limbAddress rawLocal indexLocal 3 ++ [
      .localSet divAddrLocal,
      .localGet divAddrLocal, .i64Load .uint64 0, .localSet divCur64Local,
      .localGet divAddrLocal,
      .localGet divCur64Local, .i64Const .uint64 1, .i64Shl,
      .localGet divRem64Local, .i64Or, .i64Store .uint64 0,
      .localGet divCur64Local, .i64Const .uint64 63, .i64ShrU, .localSet divRem64Local,
      .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localSet indexLocal,
      .br (divLocal (tag ++ "ShlLoop"))])],
  -- Compare (carry64, rawLocal) >= rightParam.
  .i32Const .uint32 1, .localSet comparisonLocal,
  .localGet divRem64Local, .i64Eqz,
  .ifElse [
    .localGet rightCountLocal, .localSet indexLocal,
    .block (divLocal (tag ++ "CmpDone")) [
      .loop (divLocal (tag ++ "CmpLoop")) ([
        .localGet indexLocal, .i32Eqz,
        .ifElse [.br (divLocal (tag ++ "CmpDone"))] [],
        .localGet indexLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
        limbAddress rawLocal indexLocal 3 ++ [.i64Load .uint64 0, .localSet divB64Local] ++
        limbAddress rightParam indexLocal 3 ++ [.i64Load .uint64 0, .localSet divCur64Local,
        .localGet divB64Local, .localGet divCur64Local, .i64Ne,
        .ifElse [
          .localGet divB64Local, .localGet divCur64Local, .i64LtU,
          .ifElse [.i32Const .uint32 0, .localSet comparisonLocal] [],
          .br (divLocal (tag ++ "CmpDone"))] [],
        .br (divLocal (tag ++ "CmpLoop"))])]] [],
  -- If comparisonLocal != 0, subtract rightParam from rawLocal in place.
  .localGet comparisonLocal,
  .ifElse [
    .i64Const .uint64 0, .localSet divRem64Local,
    .i32Const .uint32 0, .localSet indexLocal,
    .block (divLocal (tag ++ "SubDone")) [
      .loop (divLocal (tag ++ "SubLoop")) ([
        .localGet indexLocal, .localGet rightCountLocal, .i32Eq,
        .ifElse [.br (divLocal (tag ++ "SubDone"))] []] ++
        limbAddress rawLocal indexLocal 3 ++ [
        .localSet divAddrLocal,
        .localGet divAddrLocal, .i64Load .uint64 0, .localSet divB64Local] ++
        limbAddress rightParam indexLocal 3 ++ [
        .i64Load .uint64 0, .localSet divCur64Local,
        .localGet divB64Local, .localGet divCur64Local, .i64Sub, .localSet divTmp64Local,
        .localGet divAddrLocal,
        .localGet divTmp64Local, .localGet divRem64Local, .i64Sub, .i64Store .uint64 0,
        .localGet divB64Local, .localGet divCur64Local, .i64LtU,
        .localGet divTmp64Local, .localGet divRem64Local, .i64LtU, .i32Or,
        .i64ExtendI32U .uint64, .localSet divRem64Local,
        .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localSet indexLocal,
        .br (divLocal (tag ++ "SubLoop"))])]] []]

/-- Read the most significant 64 bits, left justified. Both operands have at
least two limbs here. A shift by 64 would wrap to zero in Wasm, so skip the
second load altogether when the leading limb already has its top bit set. -/
private def normalizedTop (ptr count top dest : FVarId) : List Instruction := [
  .localGet top, .i64Clz, .localSet divAux64Local,
  .localGet top, .localGet divAux64Local, .i64Shl, .localSet dest,
  .localGet divAux64Local, .i64Eqz,
  .ifElse [] ([
    .localGet count, .i32Const .uint32 2, .i32Sub, .localSet indexLocal,
    .localGet dest] ++ limbAddress ptr indexLocal 3 ++ [
    .i64Load .uint64 0, .i64Const .uint64 64, .localGet divAux64Local, .i64Sub,
    .i64ShrU, .i64Or, .localSet dest])]

private inductive DigitPass where
  | compare
  | measure
  | write

/-- Subtract q times the divisor in base B = 2^32, low digits first. With
borrow c and digits xᵢ, yᵢ, the intermediate q*yᵢ + c + (B-1-xᵢ) is at
most B²-1. Its high word is the next borrow, its complemented low word
the result digit. The first pass is read-only, including on an overestimate.
Only the write pass visits a result pointer, with an even digit count. -/
private def divDigitPass (pass : DigitPass) : List Instruction :=
  let step := divLocal (match pass with
    | .compare => "compareDigits"
    | .measure => "measureDigits"
    | .write => "writeDigits")
  [.i32Const .uint32 0, .localSet indexLocal,
   .i64Const .uint64 0, .localSet divCur64Local] ++
  (match pass with
   | .measure => [.i32Const .uint32 0, .localSet countLocal]
   | _ => []) ++ [
  .loop step (
    limbAddress rightParam indexLocal 2 ++ [
    .i32Load .uint32 0, .i64ExtendI32U .uint64, .localGet divB64Local, .i64Mul,
    .localGet divCur64Local, .i64Add] ++
    limbAddress leftParam indexLocal 2 ++ [
    .i32Load .uint32 0, .i32Const .uint32 0xffffffff, .i32Xor, .i64ExtendI32U .uint64,
    .i64Add, .localSet divTmp64Local,
    .localGet divTmp64Local, .i64Const .uint64 32, .i64ShrU, .localSet divCur64Local] ++
    (match pass with
     | .compare => []
     | .measure => [
       .localGet divTmp64Local, .i32WrapI64 .uint32, .i32Const .uint32 0xffffffff, .i32Ne,
       .ifElse [
         .localGet indexLocal, .i32Const .uint32 1, .i32ShrU,
         .i32Const .uint32 1, .i32Add, .localSet countLocal] []]
     | .write => limbAddress divOutLocal indexLocal 2 ++ [
       .localGet divTmp64Local, .i32WrapI64 .uint32, .i32Const .uint32 0xffffffff,
       .i32Xor, .i32Store .uint32 0]) ++ [
    .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localSet indexLocal,
    .localGet indexLocal, .localGet wordLocal, .i32LtU,
    .ifElse [.br step] []])]

/-- A quotient of at most 32 bits needs no heap workspace. Truncate both
operands at the bit where the divisor has 32 bits left. The estimate can
only err upward, by at most two. Correct it by comparing the final borrow
to the dividend above the scanned digits. For remainder, an accepted pass
also measures the exact output. Recompute just its low limbs into the final
allocation, or use one wrapping i64 subtraction when it fits a register. -/
private def divShortQuotient (withQuotient : Bool) : List Instruction :=
  let retry := divLocal "correctEstimate"
  normalizedTop leftParam leftCountLocal divRem64Local divCur64Local ++
  normalizedTop rightParam rightCountLocal divTmp64Local divB64Local ++ [
  .localGet divCur64Local,
  .i32Const .uint32 32, .localGet partCountLocal, .i32Sub, .i64ExtendI32U .uint64, .i64ShrU,
  .localGet divB64Local, .i64Const .uint64 32, .i64ShrU,
  .i64DivU, .localSet divB64Local,
  .localGet leftCountLocal, .localGet rightCountLocal, .i32Eq,
  .ifElse [.i64Const .uint64 0, .localSet divRem64Local] [],
  .localGet rightCountLocal, .i32Const .uint32 1, .i32Shl, .localSet wordLocal,
  .loop retry (
    divDigitPass (if withQuotient then .compare else .measure) ++ [
    .localGet divCur64Local, .localGet divRem64Local, .i64GtU,
    .ifElse [
      .localGet divB64Local, .i64Const .uint64 1, .i64Sub, .localSet divB64Local,
      .br retry] []])] ++
  (if withQuotient then returnNatural64 divB64Local else [
    .localGet countLocal, .i32Const .uint32 2, .i32LtU,
    .ifElse ([
      .localGet leftParam, .i64Load .uint64 (u32 headerBytes),
      .localGet rightParam, .i64Load .uint64 (u32 headerBytes),
      .localGet divB64Local, .i64Mul, .i64Sub, .localSet divAux64Local] ++
      returnNatural64 divAux64Local) []] ++
    allocateNaturalLimbs countLocal divOutLocal ++ [
    .localGet countLocal, .i32Const .uint32 1, .i32Shl, .localSet wordLocal] ++
    divDigitPass .write ++ [.localGet divOutLocal] ++ asNaturalObject ++ [.ret])

/-- Undo one restoring bit step. The low bit of the quotient digit is the
decision just taken. Add the divisor back when that bit is set, then shift
right through the extra carry. The bit shifted out was the input bit. -/
private def divUndoBit : List Instruction := [
  .i64Const .uint64 0, .localSet divRem64Local,
  .localGet divAux64Local, .i64Const .uint64 1, .i64And, .i64Eqz,
  .ifElse [] [
    .i32Const .uint32 0, .localSet indexLocal,
    .loop (divLocal "addBack") (
      limbAddress rawLocal indexLocal 3 ++ [
      .localSet divAddrLocal,
      .localGet divAddrLocal, .i64Load .uint64 0, .localSet divB64Local] ++
      limbAddress rightParam indexLocal 3 ++ [
      .i64Load .uint64 0, .localGet divB64Local, .i64Add, .localSet divTmp64Local,
      .localGet divTmp64Local, .localGet divRem64Local, .i64Add, .localSet divCur64Local,
      .localGet divAddrLocal, .localGet divCur64Local, .i64Store .uint64 0,
      .localGet divTmp64Local, .localGet divB64Local, .i64LtU,
      .localGet divCur64Local, .localGet divTmp64Local, .i64LtU, .i32Or,
      .i64ExtendI32U .uint64, .localSet divRem64Local,
      .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localSet indexLocal,
      .localGet indexLocal, .localGet rightCountLocal, .i32LtU,
      .ifElse [.br (divLocal "addBack")] []])],
  .localGet rightCountLocal, .localSet indexLocal,
  .loop (divLocal "shiftBack") ([
    .localGet indexLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
    limbAddress rawLocal indexLocal 3 ++ [
    .localSet divAddrLocal,
    .localGet divAddrLocal, .i64Load .uint64 0, .localSet divCur64Local,
    .localGet divAddrLocal,
    .localGet divCur64Local, .i64Const .uint64 1, .i64ShrU,
    .localGet divRem64Local, .i64Const .uint64 63, .i64Shl, .i64Or, .i64Store .uint64 0,
    .localGet divCur64Local, .localSet divRem64Local,
    .localGet indexLocal, .ifElse [.br (divLocal "shiftBack")] []]),
  .localGet divAux64Local, .i64Const .uint64 1, .i64ShrU,
  .localGet divRem64Local, .i64Const .uint64 63, .i64Shl, .i64Or, .localSet divAux64Local]

/-- Rotate 64 input bits out of the high end of a word and append the
quotient bits at the low end. The reverse pass recovers the original word. -/
private def divScanWord (undo : Bool) : List Instruction :=
  let step := divLocal (if undo then "undoBit" else "nextBit")
  [.i32Const .uint32 64, .localSet bitIndexLocal,
   .loop step (
     (if undo then divUndoBit else divMultiStep ++ [
       .localGet divAux64Local, .i64Const .uint64 1, .i64Shl,
       .localGet comparisonLocal, .i64ExtendI32U .uint64, .i64Or, .localSet divAux64Local]) ++ [
     .localGet bitIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet bitIndexLocal,
     .localGet bitIndexLocal, .ifElse [.br step] []])]

private def divTopWord : List Instruction := [
  .localGet partCountLocal, .i64ExtendI32U .uint64, .i64Const .uint64 32, .i64Shl,
  .localGet wordLocal, .i64ExtendI32U .uint64, .i64Or]

/-- At position k the low k words are unprocessed and the high digits
already hold the quotient. The leading digit has no slot outside the
remainder, so keep it in two i32 locals. On the reverse pass visit the
same positions in ascending order to recover the original words. -/
private def divScanWords (undo : Bool) : List Instruction :=
  let step := divLocal (if undo then "undoWord" else "scanWord")
  let load := limbAddress leftParam partIndexLocal 3 ++ [.i64Load .uint64 0, .localSet divAux64Local]
  let save := limbAddress leftParam partIndexLocal 3 ++ [.localGet divAux64Local, .i64Store .uint64 0]
  let atTop : List Instruction := [.localGet partIndexLocal, .localGet limbIndexLocal, Instruction.i32Eq]
  let saveTop : List Instruction := [
    .localGet divAux64Local, .i32WrapI64 .uint32, .localSet wordLocal,
    .localGet divAux64Local, .i64Const .uint64 32, .i64ShrU,
    .i32WrapI64 .uint32, .localSet partCountLocal]
  (if undo then [.i32Const .uint32 0] else [.localGet limbIndexLocal]) ++ [
  .localSet partIndexLocal,
  .loop step (
    atTop ++ [.ifElse (if undo then divTopWord ++ [.localSet divAux64Local] else []) load] ++
    divScanWord undo ++ atTop ++
    (if undo then [
      .ifElse [] (save ++ [
        .localGet partIndexLocal, .i32Const .uint32 1, .i32Add, .localSet partIndexLocal, .br step])]
     else [
      .ifElse saveTop save,
      .localGet partIndexLocal, .ifElse [
        .localGet partIndexLocal, .i32Const .uint32 1, .i32Sub, .localSet partIndexLocal, .br step] []]))]

/-- For a b-limb divisor the leading b-1 limbs form a prefix smaller than
the divisor. Shift them down to start the remainder and save the displaced
word in a local. Keep its quotient digit in two i32 locals across the scan. -/
private def divScan : List Instruction := [
  .localGet leftCountLocal, .localGet rightCountLocal, .i32Sub, .localSet limbIndexLocal,
  .localGet leftParam, .localGet limbIndexLocal, .i32Const .uint32 3, .i32Shl, .i32Add,
  .localSet rawLocal,
  .localGet rawLocal, .i64Load .uint64 (u32 headerBytes), .localSet divAux64Local,
  .i32Const .uint32 0, .localSet indexLocal,
  .loop (divLocal "preload") (
    limbAddress rawLocal indexLocal 3 ++ [
    .localSet divAddrLocal,
    .localGet divAddrLocal, .localGet divAddrLocal, .i64Load .uint64 8, .i64Store .uint64 0,
    .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localSet indexLocal,
    .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localGet rightCountLocal, .i32LtU,
    .ifElse [.br (divLocal "preload")] []]),
  .localGet divAddrLocal, .i64Const .uint64 0, .i64Store .uint64 8] ++
  divScanWords false

private def divRestore : List Instruction :=
  divScanWords true ++ [
  .localGet rightCountLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal,
  .loop (divLocal "unload") ([
    .localGet indexLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
    limbAddress rawLocal indexLocal 3 ++ [
    .localSet divAddrLocal,
    .localGet divAddrLocal, .localGet divAddrLocal, .i64Load .uint64 0, .i64Store .uint64 8,
    .localGet indexLocal, .ifElse [.br (divLocal "unload")] []]),
  .localGet rawLocal, .localGet divAux64Local, .i64Store .uint64 (u32 headerBytes)]

/-- Read result limb indexLocal into divCur64Local. The quotient has
one digit outside the dividend, at index limbIndexLocal. -/
private def divReadResult (withQuotient : Bool) : List Instruction :=
  if withQuotient then [
    .localGet indexLocal, .localGet limbIndexLocal, .i32Eq,
    .ifElse (divTopWord ++ [.localSet divCur64Local])
      (limbAddress leftParam indexLocal 3 ++ [.i64Load .uint64 0, .localSet divCur64Local])]
  else limbAddress rawLocal indexLocal 3 ++ [.i64Load .uint64 0, .localSet divCur64Local]

/-- Trim the selected result, stopping at one word even for zero. If it
fits an immediate, save the tagged result before undoing the division. -/
private def divMeasure (withQuotient : Bool) : List Instruction :=
  (if withQuotient then [.localGet limbIndexLocal, .i32Const .uint32 1, .i32Add]
   else [.localGet rightCountLocal]) ++ [
  .localSet countLocal,
  .loop (divLocal "trim") ([
    .localGet countLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
    divReadResult withQuotient ++ [
    .localGet indexLocal, .i32Eqz,
    .ifElse [
      .localGet divCur64Local, .i64Const .uint64 2147483648, .i64LtU,
      .ifElse [
        .localGet divCur64Local, .i32WrapI64 .uint32,
        .i32Const .uint32 1, .i32Shl, .i32Const .uint32 1, .i32Or, .localSet divOutLocal] []] [
      .localGet divCur64Local, .i64Eqz,
      .ifElse [.localGet indexLocal, .localSet countLocal, .br (divLocal "trim")] []]])]

private def divCopyResult (withQuotient : Bool) : List Instruction := [
  .i32Const .uint32 0, .localSet indexLocal,
  .loop (divLocal "copyResult") (
    divReadResult withQuotient ++ limbAddress divOutLocal indexLocal 3 ++ [
    .localGet divCur64Local, .i64Store .uint64 0,
    .localGet indexLocal, .i32Const .uint32 1, .i32Add, .localSet indexLocal,
    .localGet indexLocal, .localGet countLocal, .i32LtU,
    .ifElse [.br (divLocal "copyResult")] []])]

/-- Only the result can allocate. Each pass uses the high limbs of the
dividend as a remainder register and replaces the low limbs with quotient
digits. Both passes undo every write to the dividend before calling out,
including before an allocation that might trap. Equal operands have
already returned, so the two live input blocks are disjoint. -/
private def divWide (withQuotient : Bool) : List Instruction := [
  .i32Const .uint32 0, .localSet divOutLocal,
  .loop (divLocal "wide") (
    divScan ++ [
    .localGet divOutLocal, .i32Eqz,
    .ifElse (divMeasure withQuotient) (divCopyResult withQuotient)] ++
    divRestore ++ [
    .localGet divOutLocal, .i32Eqz,
    .ifElse (allocateNaturalLimbs countLocal divOutLocal ++ [.br (divLocal "wide")]) []]),
  .localGet divOutLocal] ++ asNaturalObject ++ [.ret]


/-- Multi-limb divisor with left > right. Use the register path below
a 32-bit width difference and reversible long division otherwise. -/
private def divMultiLimbBody (withQuotient : Bool) : List Instruction := [
  -- Compute aBits (countLocal), bBits (partCountLocal), shift = aBits - bBits (partCountLocal).
  .localGet leftCountLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
  limbAddress leftParam indexLocal 3 ++ [.i64Load .uint64 0, .localSet divRem64Local,
  .localGet indexLocal, .i32Const .uint32 6, .i32Shl,
  .i32Const .uint32 64, .localGet divRem64Local, .i64Clz, .i32WrapI64 .uint32, .i32Sub,
  .i32Add, .localSet countLocal,
  .localGet rightCountLocal, .i32Const .uint32 1, .i32Sub, .localSet indexLocal] ++
  limbAddress rightParam indexLocal 3 ++ [.i64Load .uint64 0, .localSet divTmp64Local,
  .localGet indexLocal, .i32Const .uint32 6, .i32Shl,
  .i32Const .uint32 64, .localGet divTmp64Local, .i64Clz, .i32WrapI64 .uint32, .i32Sub,
  .i32Add, .localSet partCountLocal,
  .localGet countLocal, .localGet partCountLocal, .i32Sub, .localSet partCountLocal] ++
  -- Check the limb difference too, so very large bit counts cannot
  -- wrap into the short path. Within one limb the difference is exact.
  [.localGet leftCountLocal, .localGet rightCountLocal, .i32Sub,
   .i32Const .uint32 2, .i32LtU,
   .localGet partCountLocal, .i32Const .uint32 32, .i32LtU, .i32And,
   .ifElse (divShortQuotient withQuotient) []] ++
  divWide withQuotient

private def genericDivBody (withQuotient : Bool) : List Instruction :=
  validateInputs ++ naturalCount leftParam leftCountLocal ++
  -- For mod, right == 0 returns a fresh copy of left.
  (if withQuotient then [] else [
    .localGet rightParam, .i32Const .tobject 1, .i32Eq,
    .ifElse (divReturnFreshLeft "copyZero") []]) ++
  compareValues leftParam rightParam comparisonLocal ++ [
  -- cmp == 1: left < right
  .localGet comparisonLocal, .i32Const .uint32 1, .i32Eq,
  .ifElse (if withQuotient then returnImmediate 1 else divReturnFreshLeft "copyLt") [],
  -- cmp == 0: left == right (nonzero)
  .localGet comparisonLocal, .i32Eqz,
  .ifElse (returnImmediate (if withQuotient then 3 else 1)) []] ++
  naturalCount rightParam rightCountLocal ++ [
  .localGet rightCountLocal, .i32Const .uint32 1, .i32Eq,
  .ifElse (divSingleLimbBody withQuotient) (divMultiLimbBody withQuotient),
  .unreachable]

private def divCommonLocals : Array (FVarId × AbiKind) := #[
  (leftCountLocal, .uint32), (rightCountLocal, .uint32),
  (indexLocal, .uint32), (comparisonLocal, .uint32),
  (partIndexLocal, .uint32), (bitIndexLocal, .uint32),
  (limbIndexLocal, .uint32), (countLocal, .uint32),
  (partCountLocal, .uint32), (wordLocal, .uint32),
  (rawLocal, .uint32), (divOutLocal, .uint32),
  (divAddrLocal, .uint32), (remainderLocal, .tobject),
  (divB64Local, .uint64), (divRem64Local, .uint64),
  (divCur64Local, .uint64), (divTmp64Local, .uint64),
  (divAux64Local, .uint64)]

@[no_expose] def divGenericFunction : Function := {
  name := divGenericName
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := divCommonLocals ++ #[(quotientLocal, .uint32), (divQCountLocal, .uint32),
    (divQ64Local, .uint64)]
  body := genericDivBody true }

@[no_expose] def modGenericFunction : Function := {
  name := modGenericName
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := divCommonLocals
  body := genericDivBody false }

private def callGenericDiv : List Instruction := [
  .localGet leftParam,
  .localGet rightParam,
  .call (.declaration divGenericName),
  .ret]

private def callGenericMod : List Instruction := [
  .localGet leftParam,
  .localGet rightParam,
  .call (.declaration modGenericName),
  .ret]

/-- The canonical two-immediate remainder path.  A zero divisor returns the
already-canonical left word.  Otherwise the machine remainder is strictly
smaller than the 31-bit immediate divisor, so `makeNatural` returns an
immediate without allocation. -/
private def immediateMod : List Instruction :=
  ResidentBigNumeric.immediateNaturalPayload rightParam ++ [
    .i32Const .uint32 0,
    .i32Eq,
    .ifElse
      [.localGet leftParam, .ret]
      (ResidentBigNumeric.immediateNaturalPayload leftParam ++
        ResidentBigNumeric.immediateNaturalPayload rightParam ++ [
          .i32RemU,
          .i32Const .uint32 0,
          .call (.declaration ResidentNumeric.makeNaturalName)] ++
        retypeRawResult)]

/-- After validation, zero has exactly the immediate tagged word 1. A zero
low limb does not imply a zero arbitrary-precision divisor. -/
private def rightIsCanonicalZero : List Instruction := [
  .localGet rightParam, .i32Const .tobject 1, .i32Eq]

/-- Checked arbitrary-precision fallback for mixed and heap-backed operands. -/
private def checkedModFallback : List Instruction := callGenericMod

@[no_expose] def divFunction : Function := {
  name := externalName `Nat.div
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := #[]
  body := validateInputs ++ rightIsCanonicalZero ++ [
    .ifElse (returnImmediate 1) callGenericDiv] }

@[no_expose] def modFunction : Function := {
  name := externalName `Nat.mod
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := #[(rawLocal, .uint32), (savedScratchLocal, .uint32),
    (objectResultLocal, .tobject)]
  body := ResidentBigNumeric.withImmediateNaturalPair leftParam rightParam
    immediateMod checkedModFallback }

private def retypeTaggedWord : List Instruction := [
  .i64ExtendI32U .uint64,
  .i32WrapI64 .tagged]

private def boxImmediatePayload : List Instruction := [
  .i64ExtendI32U .uint64,
  .i64Const .uint64 1,
  .i64Shl,
  .i64Const .uint64 1,
  .i64Or,
  .i32WrapI64 .tagged]

private def binaryImmediateTest : List Instruction := [
  .localGet inlineLeftLocal,
  .i32Const .uint32 1,
  .i32And,
  .localGet inlineRightLocal,
  .i32Const .uint32 1,
  .i32And,
  .i32And]

private def binaryFallback (helper : Name) : List Instruction := [
  .localGet inlineLeftLocal,
  .localGet inlineRightLocal,
  .call (.declaration helper),
  .localSet inlineResultLocal]

private def binaryPrefix : List Instruction := [
  .localSet inlineRightLocal,
  .localSet inlineLeftLocal]

private def landCallSiteRewrite : ResidentCallSite.Rewrite := {
  target := .declaration `Nat.land
  signature := { params := #[.tobject, .tobject], results := #[.tobject] }
  locals := #[(inlineLeftLocal, .tobject), (inlineRightLocal, .tobject),
    (inlineResultLocal, .tobject)]
  /- `Nat.land left right ≤ right`. A tagged right operand therefore bounds
  the result by the complete immediate payload range, even when the left
  operand takes the arbitrary-precision fallback. `landFunction` constructs
  its one-limb result through `makeNatural`, which preserves this canonical
  tagged representation. -/
  conditionalResultRefinement? := some {
    argumentKinds := #[none, some .tagged]
    kind := .tagged }
  body := binaryPrefix ++ binaryImmediateTest ++ [
    .ifElse
      ([.localGet inlineLeftLocal,
        .localGet inlineRightLocal,
        .i32And] ++ retypeTaggedWord ++ [
        .localSet inlineResultLocal])
      (binaryFallback (externalName `Nat.land)),
    .localGet inlineResultLocal] }

private def modCallSiteRewrite : ResidentCallSite.Rewrite := {
  target := .declaration `Nat.mod
  signature := { params := #[.tobject, .tobject], results := #[.tobject] }
  locals := #[(inlineLeftLocal, .tobject), (inlineRightLocal, .tobject),
    (inlineLeftPayloadLocal, .uint32), (inlineRightPayloadLocal, .uint32),
    (inlineResultLocal, .tobject)]
  /- For a positive immediate divisor, n % d < d for every canonical Nat n,
  including arbitrary-limb n. The unchanged helper constructs the remainder
  canonically. Positivity is essential: n % 0 = n need not be immediate. -/
  conditionalResultRefinement? := some {
    argumentKinds := #[none, none]
    argumentFacts := #[none, some .positiveTaggedNat]
    kind := .tagged }
  body := binaryPrefix ++ binaryImmediateTest ++ [
    .ifElse
      (ResidentBigNumeric.immediateNaturalPayload inlineRightLocal ++ [
        .localSet inlineRightPayloadLocal,
        .localGet inlineRightPayloadLocal,
        .i32Eqz,
        .ifElse
          [.localGet inlineLeftLocal,
            .localSet inlineResultLocal]
          (ResidentBigNumeric.immediateNaturalPayload inlineLeftLocal ++ [
            .localSet inlineLeftPayloadLocal,
            .localGet inlineLeftPayloadLocal,
            .localGet inlineRightPayloadLocal,
            .i32RemU] ++ boxImmediatePayload ++ [
            .localSet inlineResultLocal])])
      (binaryFallback (externalName `Nat.mod)),
    .localGet inlineResultLocal] }

private def mulCallSiteRewrite : ResidentCallSite.Rewrite := {
  target := .declaration `Nat.mul
  signature := { params := #[.tobject, .tobject], results := #[.tobject] }
  locals := #[(inlineLeftLocal, .tobject), (inlineRightLocal, .tobject),
    (inlineProductLocal, .uint64), (inlineResultLocal, .tobject)]
  body := binaryPrefix ++ binaryImmediateTest ++ [
    .ifElse
      (ResidentBigNumeric.immediateNaturalPayload inlineLeftLocal ++ [
        .i64ExtendI32U .uint64] ++
        ResidentBigNumeric.immediateNaturalPayload inlineRightLocal ++ [
        .i64ExtendI32U .uint64,
        .i64Mul,
        .localSet inlineProductLocal,
        .localGet inlineProductLocal,
        .i64Const .uint64 2147483648,
        .i64LtU,
        .ifElse
          [.localGet inlineProductLocal,
            .i64Const .uint64 1,
            .i64Shl,
            .i64Const .uint64 1,
            .i64Or,
            .i32WrapI64 .tagged,
            .localSet inlineResultLocal]
          (binaryFallback (externalName `Nat.mul))])
      (binaryFallback (externalName `Nat.mul)),
    .localGet inlineResultLocal] }

/-- Upstream-shaped scalar gates for the profiled Nat bitwise/remainder
operations. Heap-backed pairs retain the complete resident helpers. -/
@[no_expose] def callSiteRewrites : Array ResidentCallSite.Rewrite := #[
  landCallSiteRewrite,
  modCallSiteRewrite,
  mulCallSiteRewrite]

theorem callSiteRewrites_nonempty : 0 < callSiteRewrites.size := by decide

private def callSiteContains (needle : Instruction) :
    Instruction → Bool
  | .block _ body | .loop _ body => body.any (callSiteContains needle)
  | .ifElse thenBody elseBody =>
      thenBody.any (callSiteContains needle) ||
        elseBody.any (callSiteContains needle)
  | instruction => instruction == needle

#guard landCallSiteRewrite.locals.size == 3
#guard modCallSiteRewrite.locals.size == 5
#guard mulCallSiteRewrite.locals.size == 4
#guard landCallSiteRewrite.conditionalResultRefinement? == some {
  argumentKinds := #[none, some .tagged]
  kind := .tagged }
#guard landCallSiteRewrite.body.any (callSiteContains .i32And)
#guard modCallSiteRewrite.body.any (callSiteContains .i32RemU)
#guard mulCallSiteRewrite.body.any (callSiteContains .i64Mul)

-- No hidden quotient transport may return to the remainder-only helper.
#guard !modGenericFunction.locals.any (fun binding => binding.1 == quotientLocal)
#guard !modGenericFunction.body.any (callSiteContains (.localGet quotientLocal))
#guard !modGenericFunction.body.any (callSiteContains (.localSet quotientLocal))
#guard divGenericFunction.body.any (callSiteContains (.localGet quotientLocal))

-- `Nat.pow` borrows its base and must not retain it
-- (`FIR-BUG-wasm-none-nat-pow-borrowed-base-retain`).
#guard !powFunction.body.any (callSiteContains
  (.call (.declaration ResidentReferenceCount.incrementOnceName)))

-- `Nat.pow` computes wide results in place with zero transient public heap
-- allocations (`FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch`).
#guard !powFunction.body.any (callSiteContains
  (.call (.declaration (externalName `Nat.mul))))
#guard !powFunction.body.any (callSiteContains
  (.call (.declaration ResidentRelease.decrementOnceName)))

-- Regression check (`FIR-BUG-wasm-none-nat-shiftleft-zero-oom`): `Nat.shiftLeft`
-- must validate both operands and short-circuit `left == 0` (tagged word 1)
-- before inspecting the width of the shift count.
#guard shiftLeftFunction.body.take validateInputs.length == validateInputs
#guard shiftLeftFunction.body.contains
  (.ifElse (returnImmediate 1) [
    .localGet rightParam, .i32Const .tobject 1, .i32Eq,
    .localGet leftParam, .i32And,
    .ifElse [.localGet leftParam, .ret] shiftLeftLimbs])

def externalFunctions : Array Function := #[
  mulFunction, powFunction, landFunction, lorFunction, divFunction, modFunction,
  shiftLeftFunction, intMulFunction]

def internalFunctions : Array Function := #[
  mulGenericFunction, divGenericFunction, modGenericFunction]

private def rewriteInstruction (present : Array Name) : Instruction → Instruction :=
  Instruction.mapCalls (fun n => if present.contains n then externalName n else n) (fun _ => none)

private def requiredHelpers : Array Name := #[
  ResidentBigNumeric.validateNaturalName,
  ResidentBigNumeric.naturalCountName,
  ResidentBigNumeric.naturalLowName,
  ResidentBigNumeric.naturalHighName,
  ResidentBigNumeric.allocateName,
  ResidentBigNumeric.compareName,
  ResidentBigNumeric.externalName `Nat.add,
  ResidentBigNumeric.externalName `Nat.sub,
  ResidentNumeric.makeNaturalName,
  ResidentReferenceCount.incrementOnceName,
  ResidentRelease.decrementOnceName]

def expectedSignature? (declaration : Name) : Option Signature :=
  if externalDeclarations.contains declaration then
    some { params := #[.tobject, .tobject], results := #[.tobject] }
  else none

@[no_expose] def internalizeAvailable (module : Module) (validate : Bool := true) :
    Except LinkError Module := do
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => pure ()
    | .error error => throw (.invalidInput error)
  unless module.memory == some ResidentRuntime.residentMemory do
    throw .incompatibleMemory
  let present := externalDeclarations.filter fun declaration =>
    module.imports.any (·.declaration? == some declaration)
  if present.isEmpty then return module
  for helper in requiredHelpers do
    unless module.functions.any (·.name == helper) do
      throw (.missingHelper helper)
  for declaration in present do
    let imports := module.imports.filter (·.declaration? == some declaration)
    unless imports.size == 1 &&
        expectedSignature? declaration == some imports[0]!.signature do
      throw (.incompatibleExternal declaration)
    let helper := externalName declaration
    if module.imports.any (·.declaration? == some helper) ||
        module.functions.any (·.name == helper) || module.exports.contains helper then
      throw (.reservedDeclaration helper)
  let selectedExternalFunctions := externalFunctions.filter fun function =>
    present.any fun declaration => externalName declaration == function.name
  let needsMul := present.contains `Nat.pow || present.contains `Nat.shiftLeft ||
    present.contains `Int.mul
  let needsPow := present.contains `Nat.shiftLeft
  let selectedExternalFunctions :=
    if needsMul && !selectedExternalFunctions.any (·.name == mulFunction.name) then
      selectedExternalFunctions.push mulFunction
    else selectedExternalFunctions
  let selectedExternalFunctions :=
    if needsPow && !selectedExternalFunctions.any (·.name == powFunction.name) then
      selectedExternalFunctions.push powFunction
    else selectedExternalFunctions
  let selectedInternalFunctions := internalFunctions.filter fun function =>
    (function.name == mulGenericName &&
      (present.contains `Nat.mul || present.contains `Nat.pow ||
        present.contains `Nat.shiftLeft || present.contains `Int.mul)) ||
    (function.name == divGenericName && present.contains `Nat.div) ||
    (function.name == modGenericName && present.contains `Nat.mod)
  for function in selectedInternalFunctions do
    if module.imports.any (·.declaration? == some function.name) ||
        module.functions.any (·.name == function.name) ||
        module.exports.contains function.name then
      throw (.reservedDeclaration function.name)
  let callerRewrites := callSiteRewrites.filter fun rewrite =>
    match rewrite.target with
    | .declaration declaration => present.contains declaration
    | .runtime _ => false
  let callerRewritten ←
    ResidentCallSite.rewriteModuleFunctions callerRewrites module
      |>.mapError LinkError.callSite
  let functions := callerRewritten.map fun function =>
    { function with body := function.body.map (rewriteInstruction present) }
  let functions := functions ++ selectedInternalFunctions ++ selectedExternalFunctions
  let result : Module := {
    module with
    imports := module.imports.filter fun import_ =>
      match import_.declaration? with
      | some declaration => !present.contains declaration
      | none => true
    functions
    exports := present.foldl
      (fun exports declaration =>
        Fir.Wasm.addUnique exports (externalName declaration))
      module.exports
    runtimeOperations := Fir.Wasm.collectRuntimeOps functions }
  if validate then
    match Fir.Wasm.validateModule result with
    | .ok () => return result
    | .error error => throw (.invalidOutput error)
  else return result

private def exampleImport (declaration : Name) : Import := {
  key := .external declaration
  moduleName := "lean.extern"
  itemName := declaration.toString
  signature := { params := #[.tobject, .tobject], results := #[.tobject] }
  externalTypes? := some {
    params := #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject]
    result := LCNF.ImpureType.tobject } }

private def log2ExampleImport : Import := {
  key := .external ResidentNatShift.log2Declaration
  moduleName := "lean.extern"
  itemName := ResidentNatShift.log2Declaration.toString
  signature := { params := #[.tobject], results := #[.tobject] }
  externalTypes? := some {
    params := #[LCNF.ImpureType.tobject]
    result := LCNF.ImpureType.tobject } }

private def shiftRightCallerName : Name := `fir_example_Nat_shiftRightCaller
private def landCallerName : Name := `fir_example_Nat_landCaller
private def modCallerName : Name := `fir_example_Nat_modCaller
private def mulCallerName : Name := `fir_example_Nat_mulCaller

/-- A real compiled caller retained by the resident artifact so the linker
call-site rewrite is exercised by an external engine rather than only inspected
as symbolic instructions. -/
private def shiftRightCallerFunction : Function := {
  name := shiftRightCallerName
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := #[]
  body := [
    .localGet leftParam,
    .localGet rightParam,
    .call (.declaration ResidentNatShift.declaration),
    .ret] }

private def binaryCallerFunction (name declaration : Name) : Function := {
  name
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := #[]
  body := [
    .localGet leftParam,
    .localGet rightParam,
    .call (.declaration declaration),
    .ret] }

private def landCallerFunction : Function :=
  binaryCallerFunction landCallerName `Nat.land

private def modCallerFunction : Function :=
  binaryCallerFunction modCallerName `Nat.mod

private def mulCallerFunction : Function :=
  binaryCallerFunction mulCallerName `Nat.mul

private def modLiteralCallerName (divisor : Nat) (overwrite : Bool := false) : Name :=
  Name.mkSimple s!"fir_example_Nat_modLiteral_{divisor}_{overwrite}"

private def modDivisorLocal : FVarId := ⟨`modLiteralDivisor⟩

/-- Exercise fact consumption at the ownership boundary. Keep one output
reference while releasing the extra one; for heap-valued zero-divisor results
the decrement must survive. The overwrite case is a negative control. -/
private def modLiteralCallerFunction (divisor : Nat) (overwrite : Bool := false) : Function := {
  name := modLiteralCallerName divisor overwrite
  params := #[(leftParam, .tobject), (rightParam, .tobject)]
  results := #[.tobject]
  locals := #[(modDivisorLocal, .tobject), (resultParam, .tobject)]
  body := [
    .i32Const .tobject (UInt32.ofNat (divisor * 2 + 1)),
    .localSet modDivisorLocal] ++
    (if overwrite then [.localGet rightParam, .localSet modDivisorLocal] else []) ++ [
    .localGet leftParam, .localGet modDivisorLocal,
    .call (.declaration `Nat.mod), .localSet resultParam,
    .localGet resultParam, .call (.runtime (.inc 1 true)),
    .localGet resultParam, .call (.runtime (.dec 1 true none)),
    .localGet resultParam, .ret] }

private def modLiteralCallers : Array Function := #[
  modLiteralCallerFunction 0, modLiteralCallerFunction 2,
  modLiteralCallerFunction maxImmediatePayload, modLiteralCallerFunction 2 true]

#guard (ResidentRelease.specializeCheckedDecrements {
    imports := #[], exports := #[], initializers := #[], runtimeOperations := #[]
    functions := modLiteralCallers.map (ResidentCallSite.refineFunctionLocals #[modCallSiteRewrite])
  }).functions.map (fun f => f.body.any (callSiteContains (.call (.runtime (.dec 1 true none))))) ==
    -- `droppableKinds` is empty: every checked decrement stays.
    #[true, true, true, true]

@[no_expose] def residentExampleModule : Except String Module := do
  let module ← ResidentAllocator.install ResidentNumeric.exampleModule
    |>.mapError fun error => s!"allocator: {repr error}"
  let module := { module with
    imports := module.imports ++ externalDeclarations.map exampleImport ++
      #[exampleImport ResidentNatShift.declaration, log2ExampleImport]
    functions := module.functions ++ #[shiftRightCallerFunction,
      landCallerFunction, modCallerFunction, mulCallerFunction] ++ modLiteralCallers
    exports := (#[shiftRightCallerName, landCallerName, modCallerName,
      mulCallerName]).foldl Fir.Wasm.addUnique module.exports }
  let module := { module with
    functions := module.functions.map (ResidentCallSite.refineFunctionLocals #[modCallSiteRewrite])
    exports := modLiteralCallers.foldl (fun exports f => Fir.Wasm.addUnique exports f.name) module.exports }
  let module := ResidentRelease.specializeCheckedDecrements module
  let module ← ResidentReferenceCount.internalizeIncrements module
    |>.mapError fun error => s!"increments: {repr error}"
  let module ← ResidentRelease.internalizeReleases module
    |>.mapError fun error => s!"releases: {repr error}"
  let module ← ResidentNumeric.internalize module
    |>.mapError fun error => s!"numeric: {repr error}"
  let module := ResidentBigNumeric.withExampleCallers module
  let module ← ResidentBigNumeric.internalize module
    |>.mapError fun error => s!"big numeric: {repr error}"
  let module := { module with
    exports := (#[ResidentRelease.decrementOnceName,
      ResidentReferenceCount.incrementOnceName]).foldl Fir.Wasm.addUnique module.exports }
  let module ← internalizeAvailable module
    |>.mapError fun error => s!"Nat arithmetic: {repr error}"
  ResidentNatShift.internalizeAvailable module
    |>.mapError fun error => s!"Nat shift: {repr error}"

private def manifestEntries : Array Json :=
  let entries := (externalDeclarations.push ResidentNatShift.declaration).map
    fun declaration => Json.mkObj [
      ("entry", externalName declaration |>.toString),
      ("params", Json.arr #["tobject", "tobject"]),
      ("result", "tobject")]
  entries ++ #[
    Json.mkObj [
      ("entry", ResidentNatShift.log2HelperName.toString),
      ("params", Json.arr #["tobject"]),
      ("result", "tobject")],
    Json.mkObj [
      ("entry", shiftRightCallerName.toString),
      ("params", Json.arr #["tobject", "tobject"]),
      ("result", "tobject")],
    Json.mkObj [
      ("entry", landCallerName.toString),
      ("params", Json.arr #["tobject", "tobject"]),
      ("result", "tobject")],
    Json.mkObj [
      ("entry", modCallerName.toString),
      ("params", Json.arr #["tobject", "tobject"]),
      ("result", "tobject")],
    Json.mkObj [
      ("entry", mulCallerName.toString),
      ("params", Json.arr #["tobject", "tobject"]),
      ("result", "tobject")]]

@[no_expose] def manifest : Json := Json.mkObj [
  ("sourceEntry", `Nat.mul |>.toString),
  ("entry", externalName `Nat.mul |>.toString),
  ("params", Json.arr #["tobject", "tobject"]),
  ("result", "tobject"),
  ("closureDispatch", Json.arr #[]),
  ("closureDescriptors", Json.arr #[]),
  ("entries", Json.arr manifestEntries),
  ("imports", Json.arr #[]),
  ("numericLimbBits", 64),
  ("walkerControl", "structured-loop"),
  ("status", "generation-only; W6 generic Nat contract proofs pending")]

#guard match residentExampleModule with
  | .ok module =>
      match module.functions.find? (·.name == shiftRightCallerName) with
      | some caller =>
          caller.locals.size == 4 && caller.body != shiftRightCallerFunction.body
      | none => false
  | .error _ => false

#guard match residentExampleModule with
  | .ok module =>
      match module.functions.find? (·.name == landCallerName),
          module.functions.find? (·.name == modCallerName),
          module.functions.find? (·.name == mulCallerName) with
      | some landCaller, some modCaller, some mulCaller =>
          landCaller.locals.size == 3 && modCaller.locals.size == 5 &&
            mulCaller.locals.size == 4 &&
            landCaller.body != landCallerFunction.body &&
            modCaller.body != modCallerFunction.body &&
            mulCaller.body != mulCallerFunction.body
      | _, _, _ => false
  | .error _ => false

#guard match residentExampleModule with
  | .ok module => module.imports.isEmpty && module.runtimeOperations.isEmpty &&
      (Fir.Wasm.validateModule module).isOk && (Fir.Wasm.Emit.encode module).isOk
  | .error _ => false

end Fir.Wasm.Emit.ResidentNatArithmetic

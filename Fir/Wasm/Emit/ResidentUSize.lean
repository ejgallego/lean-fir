import Fir.Wasm.Emit.ResidentBigNumeric
import Fir.Wasm.Emit.ResidentCallSite

namespace Fir.Wasm.Emit.ResidentUSize

open Fir.Wasm
open Lean

/-!
# Wasm-resident `USize` operations

Final LCNF generated for `Array.forIn'Unsafe` keeps its cursor and bound in
native `USize` lanes. These helpers implement the generic scalar frontier over
wasm64 values using the corresponding core Wasm scalar instructions while
retaining `USize`'s modulo-2^64 behavior.
-/

inductive LinkError where
  | invalidInput (error : SymbolicError)
  | missingNumericHelper (name : Name)
  | reservedDeclaration (name : Name)
  | missingExternal (name : Name)
  | incompatibleExternal (name : Name)
  | callSite (error : ResidentCallSite.Error)
  | incompatibleMemory
  | invalidOutput (error : SymbolicError)
  deriving Inhabited, Repr

def externalDeclarations : Array Name := #[
  `USize.decLt,
  `USize.add,
  `USize.sub,
  `USize.ofNat,
  `USize.toUInt32,
  `USize.toNat,
  `USize.land,
  `USize.shiftLeft,
  `USize.decLe,
  `USize.decEq,
  `USize.complement,
  `USize.shiftRight,
  `USize.mod,
  `USize.ofNatLT]

def externalName (declaration : Name) : Name :=
  Name.mkSimple s!"fir_ext_{declaration.toString.replace "." "_"}"

def helperNames : Array Name := externalDeclarations.map externalName

private def leftParam : FVarId := ⟨`left⟩
private def rightParam : FVarId := ⟨`right⟩
private def lowLocal : FVarId := ⟨`low⟩
private def highLocal : FVarId := ⟨`high⟩
private def raw32Local : FVarId := ⟨`raw32⟩
private def raw64Local : FVarId := ⟨`raw64⟩
private def savedScratchLocal : FVarId := ⟨`savedScratch⟩
private def uint8ResultLocal : FVarId := ⟨`uint8Result⟩
private def usizeResultLocal : FVarId := ⟨`usizeResult⟩
private def objectResultLocal : FVarId := ⟨`objectResult⟩
private def valueParam : FVarId := ⟨`value⟩
private def erasedParam : FVarId := ⟨`erased⟩
private def inlineOfNatLocal : FVarId := ⟨`_fir_inline_USize_ofNat_value⟩
private def inlineOfNatResultLocal : FVarId :=
  ⟨`_fir_inline_USize_ofNat_result⟩
private def inlineToNatLocal : FVarId := ⟨`_fir_inline_USize_toNat_value⟩
private def inlineToNatResultLocal : FVarId :=
  ⟨`_fir_inline_USize_toNat_result⟩

private def retypeUInt8 : List Instruction := [
  .i64ExtendI32U .uint64,
  .i32WrapI64 .uint8,
  .ret]

private def retypeUSize : List Instruction := [
  .i64ExtendI32U .uint64,
  .i32WrapI64 .usize,
  .ret]

private def retypeUInt32 : List Instruction := [
  .i64ExtendI32U .uint64,
  .i32WrapI64 .uint32,
  .ret]

private def retypeObject : List Instruction := [
  .i64ExtendI32U .uint64,
  .i32WrapI64 .tobject,
  .ret]

private def binaryFunction (declaration : Name) (operation : Instruction) : Function := {
  name := externalName declaration
  params := #[(leftParam, .usize), (rightParam, .usize)]
  results := #[.usize]
  locals := #[]
  body := [.localGet leftParam, .localGet rightParam, operation] ++ retypeUSize }

private def decisionFunction (declaration : Name) (comparison : Instruction) : Function := {
  name := externalName declaration
  params := #[(leftParam, .usize), (rightParam, .usize)]
  results := #[.uint8]
  locals := #[]
  body := [.localGet leftParam, .localGet rightParam, comparison] ++ retypeUInt8 }

def decLtFunction : Function :=
  decisionFunction `USize.decLt .i32LtU

def addFunction : Function :=
  binaryFunction `USize.add .i32Add

def subFunction : Function :=
  binaryFunction `USize.sub .i32Sub

private def immediateNatToUSize : List Instruction := [
  .localGet valueParam,
  .i32Const .uint32 1,
  .i32ShrU] ++ retypeUSize

private def checkedNatToUSize : List Instruction := [
  .localGet valueParam,
  .call (.declaration ResidentBigNumeric.validateNaturalName),
  .localGet valueParam,
  .i32Const .uint32 0,
  .call (.declaration ResidentBigNumeric.naturalLowName)] ++ retypeUSize

private def ofNatBody : List Instruction := [
  .localGet valueParam,
  .i32Const .uint32 1,
  .i32And,
  .ifElse immediateNatToUSize checkedNatToUSize]

def ofNatFunction : Function := {
  name := externalName `USize.ofNat
  params := #[(valueParam, .tobject)]
  results := #[.usize]
  locals := #[]
  body := ofNatBody }

def ofNatLTFunction : Function := {
  name := externalName `USize.ofNatLT
  params := #[(valueParam, .tobject), (erasedParam, .erased)]
  results := #[.usize]
  locals := #[]
  body := ofNatBody }

def toUInt32Function : Function := {
  name := externalName `USize.toUInt32
  params := #[(valueParam, .usize)]
  results := #[.uint32]
  locals := #[]
  body := [.localGet valueParam] ++ retypeUInt32 }

/- Mirror upstream `lean_usize_to_nat`: values that fit the wasm32 tagged-Nat
payload (< 2^31) are boxed directly, while larger 32-bit values retain the
generic natural constructor with high word 0. -/
private def boxImmediateUSize (source : FVarId) : List Instruction := [
  .localGet source,
  .i32Const .uint32 1,
  .i32Shl,
  .i32Const .uint32 1,
  .i32Or,
  .i64ExtendI32U .uint64,
  .i32WrapI64 .tagged]

private def immediateUSizeToNat : List Instruction :=
  boxImmediateUSize valueParam ++ [.ret]

private def checkedUSizeToNat : List Instruction := [
  .localGet valueParam,
  .i64ExtendI32U .uint64,
  .i32WrapI64 .uint32,
  .i32Const .uint32 0,
  .call (.declaration ResidentNumeric.makeNaturalName)] ++ retypeObject

def toNatFunction : Function := {
  name := externalName `USize.toNat
  params := #[(valueParam, .usize)]
  results := #[.tobject]
  locals := #[]
  body := [
    .localGet valueParam,
    .i32Const .usize 2147483648,
    .i32LtU,
    .ifElse immediateUSizeToNat checkedUSizeToNat] }

def landFunction : Function :=
  binaryFunction `USize.land .i32And

def shiftLeftFunction : Function :=
  binaryFunction `USize.shiftLeft .i32Shl

def shiftRightFunction : Function :=
  binaryFunction `USize.shiftRight .i32ShrU

def decLeFunction : Function :=
  decisionFunction `USize.decLe .i32LeU

def decEqFunction : Function :=
  decisionFunction `USize.decEq .i32Eq

def complementFunction : Function := {
  name := externalName `USize.complement
  params := #[(valueParam, .usize)]
  results := #[.usize]
  locals := #[]
  body := [.localGet valueParam, .i32Const .usize 0xffffffff,
    .i32Xor] ++ retypeUSize }

def modFunction : Function := {
  name := externalName `USize.mod
  params := #[(leftParam, .usize), (rightParam, .usize)]
  results := #[.usize]
  locals := #[(raw32Local, .uint32)]
  body := [
    .localGet rightParam,
    .i32Eqz,
    .ifElse
      [.localGet leftParam, .i64ExtendI32U .uint64, .i32WrapI64 .uint32,
        .localSet raw32Local]
      [.localGet leftParam, .localGet rightParam, .i32RemU,
        .localSet raw32Local],
    .localGet raw32Local] ++ retypeUSize }

def functions : Array Function := #[
  decLtFunction,
  addFunction,
  subFunction,
  ofNatFunction,
  toUInt32Function,
  toNatFunction,
  landFunction,
  shiftLeftFunction,
  decLeFunction,
  decEqFunction,
  complementFunction,
  shiftRightFunction,
  modFunction,
  ofNatLTFunction]

private partial def instructionUsesMemory : Instruction → Bool
  | .i32Load .. | .i32Load8S .. | .i32Load8U ..
  | .i32Load16S .. | .i32Load16U .. | .i64Load ..
  | .i64Load8S .. | .i64Load8U .. | .i64Load16S ..
  | .i64Load16U .. | .i64Load32S .. | .i64Load32U ..
  | .f32Load .. | .f64Load .. | .i32Store8 .. | .i32Store16 ..
  | .i32Store .. | .i64Store8 .. | .i64Store16 .. | .i64Store32 ..
  | .i64Store .. | .f32Store .. | .f64Store .. | .memorySize
  | .memoryGrow => true
  | .block _ body | .loop _ body => body.any instructionUsesMemory
  | .ifElse thenBody elseBody =>
      thenBody.any instructionUsesMemory || elseBody.any instructionUsesMemory
  | _ => false

#guard immediateNatToUSize.contains (.i32WrapI64 .usize)
#guard !immediateNatToUSize.any instructionUsesMemory
#guard immediateUSizeToNat.contains (.i32WrapI64 .tagged)
#guard !immediateUSizeToNat.any instructionUsesMemory

private def ofNatCallSiteRewrite : ResidentCallSite.Rewrite := {
  target := .declaration `USize.ofNat
  signature := { params := #[.tobject], results := #[.usize] }
  locals := #[(inlineOfNatLocal, .tobject),
    (inlineOfNatResultLocal, .usize)]
  /- A tagged Nat payload survives the modulo-2^32 conversion unchanged and
  therefore remains within the tagged-Nat payload range as a scalar USize. -/
  conditionalResultRefinement? := some {
    argumentKinds := #[some .tagged]
    kind := .usize
    resultFact? := some .fitsTaggedNat }
  body := [
  .localSet inlineOfNatLocal,
  .localGet inlineOfNatLocal,
  .i32Const .uint32 1,
  .i32And,
  .ifElse
    [.localGet inlineOfNatLocal,
      .i32Const .uint32 1,
      .i32ShrU,
      .i64ExtendI32U .uint64,
      .i32WrapI64 .usize,
      .localSet inlineOfNatResultLocal]
    [.localGet inlineOfNatLocal,
      .call (.declaration (externalName `USize.ofNat)),
      .localSet inlineOfNatResultLocal],
  .localGet inlineOfNatResultLocal]
}

private def toNatCallSiteRewrite : ResidentCallSite.Rewrite := {
  target := .declaration `USize.toNat
  signature := { params := #[.usize], results := #[.tobject] }
  locals := #[(inlineToNatLocal, .usize),
    (inlineToNatResultLocal, .tobject)]
  /- Consume the range fact without narrowing the USize ABI itself. The direct
  branch below constructs exactly the corresponding tagged Nat word. -/
  conditionalResultRefinement? := some {
    argumentKinds := #[none]
    argumentFacts := #[some .fitsTaggedNat]
    kind := .tagged }
  body := [
  .localSet inlineToNatLocal,
  .localGet inlineToNatLocal,
  .i32Const .usize 2147483648,
  .i32LtU,
  .ifElse
    (boxImmediateUSize inlineToNatLocal ++
      [.localSet inlineToNatResultLocal])
    [.localGet inlineToNatLocal,
      .call (.declaration (externalName `USize.toNat)),
      .localSet inlineToNatResultLocal],
  .localGet inlineToNatResultLocal]
}

/--
Upstream defines both `lean_usize_of_nat` and `lean_usize_to_nat` as
static-inline scalar tests around cold out-of-line helpers. The resident
helpers retain the complete checked semantics; these caller rules reproduce
the common scalar and tagged-object arms without relying on a global inliner.
-/
def callSiteRewrites : Array ResidentCallSite.Rewrite := #[
  ofNatCallSiteRewrite,
  toNatCallSiteRewrite]

#guard toNatCallSiteRewrite.locals == #[(inlineToNatLocal, .usize),
  (inlineToNatResultLocal, .tobject)]
#guard ofNatCallSiteRewrite.conditionalResultRefinement? == some {
  argumentKinds := #[some .tagged]
  kind := .usize
  resultFact? := some .fitsTaggedNat }
#guard toNatCallSiteRewrite.conditionalResultRefinement? == some {
  argumentKinds := #[none]
  argumentFacts := #[some .fitsTaggedNat]
  kind := .tagged }
#guard toNatCallSiteRewrite.body == [
  .localSet inlineToNatLocal,
  .localGet inlineToNatLocal,
  .i32Const .usize 2147483648,
  .i32LtU,
  .ifElse
    (boxImmediateUSize inlineToNatLocal ++
      [.localSet inlineToNatResultLocal])
    [.localGet inlineToNatLocal,
      .call (.declaration (externalName `USize.toNat)),
      .localSet inlineToNatResultLocal],
  .localGet inlineToNatResultLocal]

private def rewriteInstruction (present : Array Name) : Instruction → Instruction
  | .call (.declaration declaration) =>
      if present.contains declaration then
        .call (.declaration (externalName declaration))
      else .call (.declaration declaration)
  | .block label body => .block label (body.map (rewriteInstruction present))
  | .loop label body => .loop label (body.map (rewriteInstruction present))
  | .ifElse thenBody elseBody =>
      .ifElse (thenBody.map (rewriteInstruction present))
        (elseBody.map (rewriteInstruction present))
  | instruction => instruction
termination_by instruction => sizeOf instruction

def expectedSignature? (declaration : Name) : Option Signature :=
  if declaration == `USize.decLt then
    some { params := #[.usize, .usize], results := #[.uint8] }
  else if declaration == `USize.add then
    some { params := #[.usize, .usize], results := #[.usize] }
  else if #[`USize.sub, `USize.land, `USize.shiftLeft, `USize.shiftRight,
      `USize.mod].contains declaration then
    some { params := #[.usize, .usize], results := #[.usize] }
  else if declaration == `USize.ofNat then
    some { params := #[.tobject], results := #[.usize] }
  else if declaration == `USize.ofNatLT then
    some { params := #[.tobject, .erased], results := #[.usize] }
  else if declaration == `USize.toUInt32 then
    some { params := #[.usize], results := #[.uint32] }
  else if declaration == `USize.toNat then
    some { params := #[.usize], results := #[.tobject] }
  else if #[`USize.decLe, `USize.decEq].contains declaration then
    some { params := #[.usize, .usize], results := #[.uint8] }
  else if declaration == `USize.complement then
    some { params := #[.usize], results := #[.usize] }
  else
    none

/-- Internalize exactly the `USize` operations imported by the source closure. -/
def internalizeAvailable (module : Module) (validate : Bool := true) :
    Except LinkError Module := do
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => pure ()
    | .error error => throw (.invalidInput error)
  unless module.memory == some ResidentRuntime.residentMemory do
    throw .incompatibleMemory
  let present := externalDeclarations.filter fun declaration =>
    module.imports.any (·.declaration? == some declaration)
  if present.any fun declaration =>
      #[`USize.ofNat, `USize.ofNatLT].contains declaration then
    for name in #[ResidentBigNumeric.validateNaturalName,
        ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName] do
      unless module.functions.any (·.name == name) do
        throw (.missingNumericHelper name)
  if present.contains `USize.toNat then
    unless module.functions.any (·.name == ResidentNumeric.makeNaturalName) do
      throw (.missingNumericHelper ResidentNumeric.makeNaturalName)
  for declaration in present do
    let imports := module.imports.filter (·.declaration? == some declaration)
    unless imports.size == 1 do
      throw (.missingExternal declaration)
    let some signature := expectedSignature? declaration |
      throw (.incompatibleExternal declaration)
    unless imports[0]!.signature == signature do
      throw (.incompatibleExternal declaration)
    let helperName := externalName declaration
    if module.imports.any (·.declaration? == some helperName) ||
        module.functions.any (·.name == helperName) || module.exports.contains helperName then
      throw (.reservedDeclaration helperName)
  let selectedHelperNames := present.map externalName
  let selectedFunctions := functions.filter fun function =>
    selectedHelperNames.contains function.name
  let callerRewrites := callSiteRewrites.filter fun rewrite =>
    match rewrite.target with
    | .declaration declaration => present.contains declaration
    | .runtime _ => false
  let callerRewritten ←
    ResidentCallSite.rewriteModuleFunctions callerRewrites module
      |>.mapError LinkError.callSite
  let linkedFunctions := callerRewritten.map fun function =>
    { function with body := function.body.map (rewriteInstruction present) }
  let functions := linkedFunctions ++ selectedFunctions
  let result : Module := {
    module with
    imports := module.imports.filter fun import_ =>
      match import_.declaration? with
      | some declaration => !present.contains declaration
      | none => true
    functions
    exports := selectedHelperNames.foldl Fir.Wasm.addUnique module.exports
    runtimeOperations := Fir.Wasm.collectRuntimeOps functions }
  if validate then
    match Fir.Wasm.validateModule result with
    | .ok () => return result
    | .error error => throw (.invalidOutput error)
  else return result

end Fir.Wasm.Emit.ResidentUSize

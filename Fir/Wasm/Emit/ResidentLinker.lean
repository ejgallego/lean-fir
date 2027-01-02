module

public import Fir.Wasm.Emit.ResidentArray
public import Fir.Wasm.Emit.ResidentBigNumeric
public import Fir.Wasm.Emit.ResidentByteArray
public import Fir.Wasm.Emit.ResidentCache
public import Fir.Wasm.Emit.ResidentClosureAllocation
public import Fir.Wasm.Emit.ResidentConstructor
public import Fir.Wasm.Emit.ResidentDeadCode
public import Fir.Wasm.Emit.ExternalRuntime
public import Fir.Wasm.Emit.ResidentFallback
public import Fir.Wasm.Emit.ResidentFloat
public import Fir.Wasm.Emit.ResidentFixedWidth
public import Fir.Wasm.Emit.ResidentHash
public import Fir.Wasm.Emit.ResidentLiteral
public import Fir.Wasm.Emit.ResidentMutation
public import Fir.Wasm.Emit.ResidentName
public import Fir.Wasm.Emit.ResidentNatArithmetic
public import Fir.Wasm.Emit.ResidentNatMod
public import Fir.Wasm.Emit.ResidentNatShift
public import Fir.Wasm.Emit.ResidentNumeric
public import Fir.Wasm.Emit.ResidentPlatform
public import Fir.Wasm.Emit.ResidentReferenceCount
public import Fir.Wasm.Emit.ResidentRelease
public import Fir.Wasm.Emit.ResidentRuntime
public import Fir.Wasm.Emit.ResidentScalarBox
public import Fir.Wasm.Emit.ResidentString
public import Fir.Wasm.Emit.ResidentUSize
public import Fir.Wasm.Emit.Source
public import Fir.Wasm.Emit.CachedExport
public import Fir.Wasm.Emit.TailCallCore
meta import Fir.Wasm.Emit.ResidentArray
meta import Fir.Wasm.Emit.ResidentBigNumeric
meta import Fir.Wasm.Emit.ResidentByteArray
meta import Fir.Wasm.Emit.ResidentCache
meta import Fir.Wasm.Emit.ResidentClosureAllocation
meta import Fir.Wasm.Emit.ResidentConstructor
meta import Fir.Wasm.Emit.ResidentDeadCode
meta import Fir.Wasm.Emit.ExternalRuntime
meta import Fir.Wasm.Emit.ResidentFallback
meta import Fir.Wasm.Emit.ResidentFloat
meta import Fir.Wasm.Emit.ResidentFixedWidth
meta import Fir.Wasm.Emit.ResidentHash
meta import Fir.Wasm.Emit.ResidentLiteral
meta import Fir.Wasm.Emit.ResidentMutation
meta import Fir.Wasm.Emit.ResidentName
meta import Fir.Wasm.Emit.ResidentNatArithmetic
meta import Fir.Wasm.Emit.ResidentNatMod
meta import Fir.Wasm.Emit.ResidentNatShift
meta import Fir.Wasm.Emit.ResidentNumeric
meta import Fir.Wasm.Emit.ResidentPlatform
meta import Fir.Wasm.Emit.ResidentReferenceCount
meta import Fir.Wasm.Emit.ResidentRelease
meta import Fir.Wasm.Emit.ResidentRuntime
meta import Fir.Wasm.Emit.ResidentScalarBox
meta import Fir.Wasm.Emit.ResidentString
meta import Fir.Wasm.Emit.ResidentUSize
meta import Fir.Wasm.Emit.Source
meta import Fir.Wasm.Emit.CachedExport
meta import Fir.Wasm.Emit.TailCallCore

@[expose] public section

namespace Fir.Wasm.Emit.ResidentLinker

open Lean
open Fir.Wasm

/--
One checked symbolic linking operation. A policy is an explicit ordered list
of these steps: the linker does not infer missing runtime support or install
host fallbacks.
-/
inductive Step where
  | getTag
  | isShared
  | getObjTagNatAvailable
  | readProjections
  | closureProjections
  | closureMatches
  | allocator
  | constructors
  | immediateNaturals
  | partialApplications
  | setters
  | increments
  | releases
  | tagSetters
  | cacheSets
  | scalarBoxesAvailable
  | numericStrict
  | numericAvailable
  | bigNumeric
  | natArithmeticAvailable
  | fixedWidthAvailable
  | stringOperations
  | stringOperationsAvailable
  | hashAvailable
  | nameAvailable
  | stringLiterals
  | fallbacks
  | fallbacksAvailable
  | floatStrict
  | floatAvailable
  | arraysStrict
  | arraysAvailable
  | arraysTrustedStrict
  | arraysTrustedAvailable
  | byteArraysAvailable
  | byteArraysTrustedAvailable
  | natModStrict
  | natModAvailable
  | natShiftAvailable
  | platformAvailable
  | usizeAvailable
  | directSelfTailCallsRequired
  | directSelfTailCallsAvailable
  deriving Inhabited, BEq, Repr

/--
An explicit resident-link policy. Optional public exports are applied only
after every helper family has been linked, so dead-code pruning sees the full
direct-call graph. The postconditions make package closure fail closed.
-/
structure Policy where
  steps : Array Step
  /-- Revalidate both sides of every internal step for diagnostics. The
  production default validates once at linker entry and once at exit. -/
  validateEachStep : Bool := false
  publicExports : Option (Array Name) := none
  allowedExternalImports : Option (Array Name) := none
  requireResidentMemory : Bool := true
  requireZeroImports : Bool := true
  requireNoRuntimeOperations : Bool := true

private def addUnique [BEq α] (items : Array α) (item : α) : Array α :=
  if items.contains item then items else items.push item

private def hasDuplicates [BEq α] (items : Array α) : Bool :=
  !((items.foldl addUnique #[]).size == items.size)

private def incompatiblePair (steps : Array Step) (left right : Step) : Bool :=
  steps.contains left && steps.contains right

private def validatePolicy (policy : Policy) : Except Source.CompileError Unit := do
  if hasDuplicates policy.steps then
    throw (.manifest
      s!"resident linker policy contains duplicate steps: {repr policy.steps}")
  if incompatiblePair policy.steps .numericStrict .numericAvailable then
    throw (.manifest "resident linker policy selects both strict and available Numeric linking")
  if incompatiblePair policy.steps .floatStrict .floatAvailable then
    throw (.manifest "resident linker policy selects both strict and available Float linking")
  let arraySteps := policy.steps.filter fun step =>
    step == .arraysStrict || step == .arraysAvailable ||
      step == .arraysTrustedStrict || step == .arraysTrustedAvailable
  if arraySteps.size > 1 then
    throw (.manifest
      s!"resident linker policy selects multiple Array linking modes: {repr arraySteps}")
  let byteArraySteps := policy.steps.filter fun step =>
    step == .byteArraysAvailable || step == .byteArraysTrustedAvailable
  if byteArraySteps.size > 1 then
    throw (.manifest
      s!"resident linker policy selects multiple ByteArray linking modes: {repr byteArraySteps}")
  if incompatiblePair policy.steps .natModStrict .natModAvailable then
    throw (.manifest "resident linker policy selects both strict and available Nat.mod linking")
  if let some exports := policy.publicExports then
    if exports.isEmpty then
      throw (.manifest "resident linker policy requires at least one public export")
    if hasDuplicates exports then
      throw (.manifest s!"resident linker policy contains duplicate public exports: {exports}")
  if let some declarations := policy.allowedExternalImports then
    if hasDuplicates declarations then
      throw (.manifest
        s!"resident linker policy contains duplicate allowed imports: {declarations}")

/-- The measured operand crosses the planning and report layers before any
diagnostic is rendered. The encoder alone can report the artifact length. -/
def literalLimit : ResidentLiteral.LinkError → Option Source.CompileError
  | .metadataOverflow .stringBytes n => some (.tooLarge .stringBytes n (by decide))
  | .metadataOverflow .naturalLimbs n => some (.tooLarge .naturalLimbs n (by decide))
  | .metadataOverflow .naturalBytes n => some (.tooLarge .naturalBytes n (by decide))
  | _ => none

def closureLimit : ResidentClosureAllocation.LinkError → Option Source.CompileError
  | .metadataOverflow .targetIndex n => some (.tooLarge .targetIndex n (by decide))
  | .metadataOverflow .descriptorIndex n => some (.tooLarge .descriptorIndex n (by decide))
  | .metadataOverflow .captureCount n => some (.tooLarge .captureCount n (by decide))
  | .metadataOverflow .closureArity n => some (.tooLarge .closureArity n (by decide))
  | .metadataOverflow .closureBytes n => some (.tooLarge .closureBytes n (by decide))
  | _ => none

def runtimeLimit : ResidentRuntime.LinkError → Option Source.CompileError
  | .projectionOffsetOverflow n => some (.tooLarge .projectionOffset n (by decide))
  | .closureMetadataOverflow .targetIndex n => some (.tooLarge .targetIndex n (by decide))
  | .closureMetadataOverflow .descriptorIndex n => some (.tooLarge .descriptorIndex n (by decide))
  | .closureMetadataOverflow .captureCount n => some (.tooLarge .captureCount n (by decide))
  | .closureMetadataOverflow .closureArity n => some (.tooLarge .closureArity n (by decide))
  | _ => none

def releaseLimit : ResidentRelease.LinkError → Option Source.CompileError
  | .descriptorOverflow n => some (.tooLarge .descriptorCount n (by decide))
  | .descriptorIndexOverflow n => some (.tooLarge .descriptorIndex n (by decide))
  | .captureCountOverflow n => some (.tooLarge .captureCount n (by decide))
  | _ => none

def cacheLimit : ResidentCache.LinkError → Option Source.CompileError
  | .descriptorOverflow n => some (.tooLarge .descriptorCount n (by decide))
  | .descriptorIndexOverflow n => some (.tooLarge .descriptorIndex n (by decide))
  | .captureCountOverflow n => some (.tooLarge .captureCount n (by decide))
  | _ => none

def transform [Repr error] (label : String)
    (link : Module → Except error Module) (module : Module)
    (limit? : error → Option Source.CompileError := fun _ => none) :
    Except Source.CompileError Module :=
  link module |>.mapError fun error =>
    match limit? error with
    | some cause => cause
    | none => .manifest s!"failed to internalize resident {label}: {repr error}"

def applyStep (validate : Bool) (step : Step) (module : Module) :
    Except Source.CompileError Module :=
  match step with
  | .getTag => transform "getTag" (ResidentRuntime.internalizeGetTag · validate) module
  | .isShared => transform "isShared" (ResidentRuntime.internalizeIsShared · validate) module
  | .getObjTagNatAvailable =>
      transform "available getObjTagNat"
        (ResidentRuntime.internalizeGetObjTagNat · validate) module
  | .readProjections =>
      transform "read projections"
        (ResidentRuntime.internalizeReadProjections · validate) module
  | .closureProjections =>
      transform "closure projections"
        (ResidentRuntime.internalizeClosureProjections · validate) module runtimeLimit
  | .closureMatches =>
      transform "closure matches"
        (ResidentRuntime.internalizeClosureMatches · validate) module runtimeLimit
  | .allocator => transform "allocator" (ResidentAllocator.install · validate) module
  | .constructors =>
      transform "constructor allocation"
        (ResidentConstructor.internalizeConstructors · validate) module
  | .immediateNaturals =>
      transform "immediate Naturals"
        (ResidentLiteral.internalizeImmediateNaturals · validate) module literalLimit
  | .partialApplications =>
      transform "partial applications"
        (ResidentClosureAllocation.internalizePartialApplications · validate) module closureLimit
  | .setters =>
      transform "setters" (ResidentMutation.internalizeSetters · validate) module
  | .increments =>
      transform "increments"
        (ResidentReferenceCount.internalizeIncrements · validate) module
  | .releases =>
      transform "releases" (ResidentRelease.internalizeReleases · validate) module releaseLimit
  | .tagSetters =>
      transform "tag setters" (ResidentMutation.internalizeTagSetters · validate) module
  | .cacheSets =>
      transform "cache publication" (ResidentCache.internalizeCacheSets · validate) module cacheLimit
  | .scalarBoxesAvailable =>
      transform "available scalar boxes"
        (ResidentScalarBox.internalizeAvailable · validate) module
  | .numericStrict =>
      transform "Nat/Int operations" (ResidentNumeric.internalize · validate) module
  | .numericAvailable =>
      transform "available Nat/Int operations"
        (ResidentNumeric.internalizeAvailable · validate) module
  | .bigNumeric =>
      transform "arbitrary-precision Nat/Int operations"
        (ResidentBigNumeric.internalize · validate) module
  | .natArithmeticAvailable =>
      transform "available arbitrary-precision Nat arithmetic"
        (ResidentNatArithmetic.internalizeAvailable · validate) module
  | .fixedWidthAvailable =>
      transform "available fixed-width operations"
        (ResidentFixedWidth.internalizeAvailable · validate) module
  | .stringOperations =>
      transform "String operations" (ResidentString.internalize · validate) module
  | .stringOperationsAvailable =>
      transform "available String operations"
        (ResidentString.internalizeAvailable · validate) module
  | .hashAvailable =>
      transform "available hashing operations"
        (ResidentHash.internalizeAvailable · validate) module
  | .nameAvailable =>
      transform "available Name operations"
        (ResidentName.internalizeAvailable · validate) module
  | .stringLiterals =>
      transform "String literals" (ResidentLiteral.internalizeStrings · validate) module literalLimit
  | .fallbacks =>
      transform "fallbacks" (ResidentFallback.internalize · validate) module
  | .fallbacksAvailable =>
      transform "available fallbacks"
        (ResidentFallback.internalizeAvailable · validate) module
  | .floatStrict =>
      transform "Float operations" (ResidentFloat.internalize · validate) module
  | .floatAvailable =>
      transform "available Float operations"
        (ResidentFloat.internalizeAvailable · validate) module
  | .arraysStrict =>
      transform "Array operations" (ResidentArray.internalize · validate) module
  | .arraysAvailable =>
      transform "available Array operations"
        (ResidentArray.internalizeAvailable · validate) module
  | .arraysTrustedStrict =>
      transform "trusted Array operations"
        (ResidentArray.internalizeTrusted · validate) module
  | .arraysTrustedAvailable =>
      transform "available trusted Array operations"
        (ResidentArray.internalizeAvailableTrusted · validate) module
  | .byteArraysAvailable =>
      transform "available ByteArray operations"
        (ResidentByteArray.internalizeAvailable · validate) module
  | .byteArraysTrustedAvailable =>
      transform "available trusted ByteArray operations"
        (ResidentByteArray.internalizeAvailableTrusted · validate) module
  | .natModStrict =>
      transform "Nat.mod" (ResidentNatMod.internalize · validate) module
  | .natModAvailable =>
      transform "available Nat.mod" (ResidentNatMod.internalizeAvailable · validate) module
  | .natShiftAvailable =>
      transform "available Nat.shiftRight"
        (ResidentNatShift.internalizeAvailable · validate) module
  | .platformAvailable =>
      transform "available platform operations"
        (ResidentPlatform.internalizeAvailable · validate) module
  | .usizeAvailable =>
      transform "available USize operations"
        (ResidentUSize.internalizeAvailable · validate) module
  | .directSelfTailCallsRequired => do
      let result ← TailCall.eliminateDirectSelfCalls module validate
        |>.mapError Source.CompileError.manifest
      unless result.rewrittenCalls > 0 do
        throw (.manifest "resident linker found no direct self-tail calls")
      return result.module
  | .directSelfTailCallsAvailable =>
      return (← TailCall.eliminateDirectSelfCalls module validate
        |>.mapError Source.CompileError.manifest).module

def applySteps (validate : Bool) (steps : List Step) (module : Module) :
    Except Source.CompileError Module := do
  match steps with
  | [] => return module
  | step :: steps => applySteps validate steps (← applyStep validate step module)

structure RewritePlan where
  callRewrites : Std.HashMap CallTarget (List Instruction) := {}
  callSiteRewrites : Array ResidentCallSite.Rewrite := #[]
  deriving Inhabited

mutual
  def rewriteInstructionsBatch (plan : RewritePlan) :
      List Instruction → List Instruction
    | instructions => instructions.flatMap (rewriteInstructionBatch plan)
  termination_by input => sizeOf input

  def rewriteInstructionBatch (plan : RewritePlan) :
      Instruction → List Instruction
    | .call target => plan.callRewrites.getD target [.call target]
    | .block label body =>
        [.block label (rewriteInstructionsBatch plan body)]
    | .loop label body =>
        [.loop label (rewriteInstructionsBatch plan body)]
    | .ifElse thenBody elseBody =>
        [.ifElse (rewriteInstructionsBatch plan thenBody)
          (rewriteInstructionsBatch plan elseBody)]
    | instruction => [instruction]
  termination_by instruction => sizeOf instruction
end

def rewriteFunctionBatch (plan : RewritePlan) (function : Function) :
    Except Source.CompileError Function := do
  let function := ResidentCallSite.refineFunctionLocals
    plan.callSiteRewrites function
  let function ← ResidentCallSite.reserveLocals plan.callSiteRewrites function
    |>.mapError fun error =>
      .manifest s!"failed to reserve resident call-site locals: {repr error}"
  if plan.callRewrites.isEmpty then return function
  return { function with body := rewriteInstructionsBatch plan function.body }

/-- Steps that inspect or replace existing function bodies cannot run against
the skeleton/probe planning view. Materialize the persistent planning phase
before applying one of these steps. -/
def requiresMaterializedBodies : Step → Bool
  | .cacheSets
  | .directSelfTailCallsRequired
  | .directSelfTailCallsAvailable => true
  | _ => false

def rewriteProbeName : Name := `_fir_resident_link_rewrite_probe

def rewriteProbeLabel (index : Nat) : FVarId :=
  ⟨Name.mkSimple s!"_fir_resident_link_rewrite_probe_{index}"⟩

/-- An inline/cold helper family must publish at least one typed caller rewrite.

Keeping the witness beside the array prevents a provider from silently
emptying a required fast-path registry. -/
private structure RequiredCallSiteRewrites where
  rewrites : Array ResidentCallSite.Rewrite
  nonempty : 0 < rewrites.size

/-- Every resident step makes an explicit call-site implementation decision.

`reviewedOutOfLine` means the helper call is intentionally the production
path. `inlineCold` mirrors an upstream static-inline mainline while retaining
the complete helper as its cold path. -/
private inductive CallSitePolicy where
  | reviewedOutOfLine
  | inlineCold (required : RequiredCallSiteRewrites)

/-- Total classification is the compile-time coverage gate. Adding a new
`Step` cannot compile until it is classified, and an `inlineCold` family
cannot compile with an empty rewrite registry. -/
private def callSitePolicyForStep : Step → CallSitePolicy
  | .getTag => .inlineCold {
      rewrites := ResidentRuntime.callSiteRewrites
      nonempty := ResidentRuntime.callSiteRewrites_nonempty }
  | .bigNumeric => .inlineCold {
      rewrites := ResidentBigNumeric.callSiteRewrites
      nonempty := ResidentBigNumeric.callSiteRewrites_nonempty }
  | .natArithmeticAvailable => .inlineCold {
      rewrites := ResidentNatArithmetic.callSiteRewrites
      nonempty := ResidentNatArithmetic.callSiteRewrites_nonempty }
  | .arraysTrustedStrict
  | .arraysTrustedAvailable => .inlineCold {
      rewrites := ResidentArray.trustedCallSiteRewrites
      nonempty := ResidentArray.trustedCallSiteRewrites_nonempty }
  | .natShiftAvailable => .inlineCold {
      rewrites := ResidentNatShift.callSiteRewrites
      nonempty := ResidentNatShift.callSiteRewrites_nonempty }
  | .usizeAvailable => .inlineCold {
      rewrites := ResidentUSize.callSiteRewrites
      nonempty := ResidentUSize.callSiteRewrites_nonempty }
  | .isShared
  | .getObjTagNatAvailable
  | .readProjections
  | .closureProjections
  | .closureMatches
  | .allocator
  | .constructors
  | .immediateNaturals
  | .partialApplications
  | .setters
  | .increments
  | .releases
  | .tagSetters
  | .cacheSets
  | .scalarBoxesAvailable
  | .numericStrict
  | .numericAvailable
  | .fixedWidthAvailable
  | .stringOperations
  | .stringOperationsAvailable
  | .hashAvailable
  | .nameAvailable
  | .stringLiterals
  | .fallbacks
  | .fallbacksAvailable
  | .floatStrict
  | .floatAvailable
  | .arraysStrict
  | .arraysAvailable
  | .byteArraysAvailable
  | .byteArraysTrustedAvailable
  | .natModStrict
  | .natModAvailable
  | .platformAvailable
  | .directSelfTailCallsRequired
  | .directSelfTailCallsAvailable => .reviewedOutOfLine

@[no_expose] def callSiteRewritesForStep (step : Step) :
    Array ResidentCallSite.Rewrite :=
  match callSitePolicyForStep step with
  | .reviewedOutOfLine => #[]
  | .inlineCold required => required.rewrites

def availableCallSiteRewrites (steps : Array Step) (module : Module) :
    Array ResidentCallSite.Rewrite :=
  let externalDeclarations := module.imports.filterMap (·.declaration?)
  steps.flatMap callSiteRewritesForStep |>.filter fun rewrite =>
    match rewrite.target with
    | .declaration declaration => externalDeclarations.contains declaration
    | .runtime operation => module.runtimeOperations.contains operation

/--
Run a contiguous group of helper-family installers against one persistent
planning view. Source bodies are replaced by headers and one synthetic call
probe; generated helper bodies remain materialized so later families rewrite
them directly. Each probe call occupies one uniquely labelled block, allowing
the whole group to replace it with any composed instruction sequence without
losing the boundary.

The group therefore constructs and verifies headers and rewrite metadata once,
then rewrites the source cohort once. The previous per-family plans rebuilt and
rescanned the same probe and headers and composed a suffix plan for every helper
cohort, making planning grow with both policy length and module size.
-/
def applyPersistentPlan (steps : Array Step) (module : Module) :
    Except Source.CompileError Module := do
  if steps.isEmpty then return module
  if module.functions.any (·.name == rewriteProbeName) then
    throw (.manifest s!"reserved linker rewrite-probe declaration {rewriteProbeName}")
  /- Only imports can be replaced. A call of a function that the module defines
  stays, whatever the name of the function is. -/
  let externals := (module.imports.filterMap (·.declaration?)).filter fun name =>
    !module.functions.any (·.name == name)
  let targets := module.runtimeOperations.map CallTarget.runtime ++
    externals.map CallTarget.declaration
  let probe : Function := {
    name := rewriteProbeName
    params := #[]
    results := #[]
    locals := #[]
    body := targets.toList.zipIdx.map fun (target, index) =>
      .block (rewriteProbeLabel index) [.call target] }
  let skeletons := module.functions.map fun function => { function with body := [] }
  let prefixSize := skeletons.size + 1
  let planned ← applySteps false steps.toList {
    module with functions := skeletons.push probe }
  unless prefixSize ≤ planned.functions.size do
    throw (.manifest s!"resident plan {repr steps} removed function declarations")
  for index in [:skeletons.size] do
    let before := skeletons[index]!
    let after := planned.functions[index]!
    unless before.name == after.name && before.params == after.params &&
        before.results == after.results && before.locals == after.locals &&
        after.body.isEmpty do
      throw (.manifest
        s!"resident plan {repr steps} changed a function declaration shape")
  let rewrittenProbe := planned.functions[skeletons.size]!
  unless rewrittenProbe.name == rewriteProbeName &&
      rewrittenProbe.body.length == targets.size do
    throw (.manifest s!"resident plan {repr steps} changed the linker rewrite probe shape")
  let mut callRewrites : Std.HashMap CallTarget (List Instruction) := {}
  for ((target, instruction), index) in
      (targets.zip rewrittenProbe.body.toArray).zipIdx do
    let .block label body := instruction |
      throw (.manifest s!"resident plan {repr steps} removed a rewrite probe boundary")
    unless label == rewriteProbeLabel index do
      throw (.manifest s!"resident plan {repr steps} changed a rewrite probe label")
    let unchanged := match body with
      | [.call callee] => callee == target
      | _ => false
    unless unchanged do
      callRewrites := callRewrites.insert target body
  let callSiteRewrites := availableCallSiteRewrites steps module
  ResidentCallSite.validateRewrites callSiteRewrites module
    |>.mapError fun error =>
      .manifest s!"invalid typed resident call-site rewrite: {repr error}"
  let plan : RewritePlan := {
    callRewrites
    callSiteRewrites }
  let newFunctions := planned.functions.extract prefixSize planned.functions.size
  let rewrittenFunctions ← module.functions.mapM (rewriteFunctionBatch plan)
  let functions := rewrittenFunctions ++ newFunctions
  /- The persistent planning view orders the probe before generated helpers.
  Recollect once after replacing the probe with the real source cohort so the
  public runtime-operation order remains exactly the module's function order. -/
  let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
  let externalImports := planned.imports.filter (·.operation?.isNone)
  return {
    planned with
    functions
    imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports
    runtimeOperations }

def isTailCallStep : Step → Bool
  | .directSelfTailCallsRequired
  | .directSelfTailCallsAvailable => true
  | _ => false

/-- Remove direct self tail calls from the helpers, which stand behind the first
`sources` functions. -/
def helperTailCalls (sources : Nat) (module : Module) : Module :=
  { module with functions := module.functions.mapIdx fun index function =>
      if index < sources then function else (TailCall.rewriteFunction function).1 }

/-- The first `sources` functions come from the program. Their tail calls are
gone before any step runs, so the steps only replace calls in them. -/
def applyStepsPlanned (sources : Nat) (steps : List Step) (pending : Array Step)
    (module : Module) : Except Source.CompileError Module := do
  match steps with
  | [] => applyPersistentPlan pending module
  | step :: steps =>
      if isTailCallStep step then
        let module ← applyPersistentPlan pending module
        applyStepsPlanned sources steps #[] (helperTailCalls sources module)
      else if requiresMaterializedBodies step then
        let module ← applyPersistentPlan pending module
        let module ← applyStep false step module
        applyStepsPlanned sources steps #[] module
      else
        applyStepsPlanned sources steps (pending.push step) module

/-- The same steps, one by one, with a check of the module after each. -/
private def applyStepsChecked (sources : Nat) (steps : List Step) (module : Module) :
    Except Source.CompileError Module := do
  match steps with
  | [] => return module
  | step :: steps =>
      if isTailCallStep step then
        let module := helperTailCalls sources module
        match Fir.Wasm.validateModule module with
        | .ok () => applyStepsChecked sources steps module
        | .error error => throw (.manifest
            s!"direct self-tail calls of helpers: invalid module: {repr error}")
      else
        applyStepsChecked sources steps (← applyStep true step module)

def checkPostconditions (policy : Policy) (module : Module) :
    Except Source.CompileError Unit := do
  match Fir.Wasm.validateModule module with
  | .ok () => pure ()
  | .error error =>
      throw (.manifest s!"resident linker produced an invalid module: {repr error}")
  if policy.requireResidentMemory &&
      module.memory != some ResidentRuntime.residentMemory then
    throw (.manifest "resident linker did not produce module-owned resident memory")
  if policy.requireZeroImports && !module.imports.isEmpty then
    throw (.manifest
      s!"resident linker left {module.imports.size} function import(s)")
  if let some declarations := policy.allowedExternalImports then
    for import_ in module.imports do
      let some declaration := import_.declaration?
        | throw (.manifest "resident linker retained a non-external import")
      unless declarations.contains declaration do
        throw (.manifest
          s!"resident linker retained unsupported external {declaration}")
  if policy.requireNoRuntimeOperations && !module.runtimeOperations.isEmpty then
    throw (.manifest
      s!"resident linker left {module.runtimeOperations.size} runtime operation(s)")
  if let some exports := policy.publicExports then
    unless module.exports == exports do
      throw (.manifest
        s!"resident linker produced exports {repr module.exports}, expected {repr exports}")

private theorem checkPostconditions_imports_empty_of_zero
    (policy : Policy) (module : Module) (zero : policy.requireZeroImports = true)
    (success : checkPostconditions policy module = .ok ()) : module.imports = #[] := by
  by_cases importsEmpty : module.imports = #[]
  · exact importsEmpty
  · cases valid : Fir.Wasm.validateModule module with
    | error error => simp [checkPostconditions, valid, Bind.bind, Except.bind] at success
    | ok _ =>
      by_cases resident : policy.requireResidentMemory &&
          module.memory != some ResidentRuntime.residentMemory
      · simp [checkPostconditions, valid, resident, Bind.bind, Except.bind] at success
      · simp [checkPostconditions, valid, resident, zero, importsEmpty,
          Bind.bind, Except.bind] at success

/-- Remove direct self tail calls from the functions of the program, if the
policy has such a step. -/
@[no_expose] def sourceTailCalls (steps : Array Step) (module : Module) :
    Except Source.CompileError Module :=
  if steps.any isTailCallStep then do
    let result ← TailCall.eliminateDirectSelfCalls module false
      |>.mapError Source.CompileError.manifest
    if steps.contains .directSelfTailCallsRequired && result.rewrittenCalls == 0 then
      throw (.manifest "resident linker found no direct self-tail calls")
    else return result.module
  else return module

theorem sourceTailCalls_ok {steps : Array Step} {module out : Module}
    (ok : sourceTailCalls steps module = .ok out) :
    out = module ∨ out = { module with
      functions := module.functions.map fun f => (TailCall.rewriteFunction f).1 } := by
  unfold sourceTailCalls at ok
  split at ok
  · simp only [TailCall.eliminateDirectSelfCalls, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      Except.mapError, pure, Except.pure, TailCall.rewriteFold] at ok
    split at ok
    · cases ok
    · cases ok; exact .inr rfl
  · cases ok; exact .inl rfl

/-- Apply a resident-link policy to one symbolic module and validate its closure. -/
@[no_expose] def linkModule (policy : Policy) (module : Module) :
    Except Source.CompileError Module := do
  validatePolicy policy
  match Fir.Wasm.validateModule module with
  | .ok () => pure ()
  | .error error =>
      throw (.manifest s!"resident linker received an invalid module: {repr error}")
  let module ← match policy.publicExports with
    | none => pure module
    | some exports => CachedExport.route module exports |>.mapError .manifest
  /-
  Propagate every reviewed call-result fact while all original declarations
  and runtime releases are still present. Persistent planning may materialize
  releases before a later helper family (for example big-numeric operations)
  is installed; delaying propagation until that family would lose the exact
  local kind at the earlier ownership boundary.
  -/
  let callSiteRewrites := availableCallSiteRewrites policy.steps module
  ResidentCallSite.validateRewrites callSiteRewrites module
    |>.mapError fun error =>
      .manifest s!"invalid typed resident call-site rewrite: {repr error}"
  let module := {
    module with
    functions := module.functions.map
      (ResidentCallSite.refineFunctionLocals callSiteRewrites) }
  /-
  Operand specialization can remove the last use of an operation. Refresh the
  frontier before persistent planning.
  -/
  let module := if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements module
    else module
  /-
  A decrement that is gone can leave a self call in tail position. Remove these
  calls now, while the code of the program still calls runtime operations. The
  steps below then only replace calls in it.
  -/
  let module ← sourceTailCalls policy.steps module
  match Fir.Wasm.validateModule module with
  | .ok () => pure ()
  | .error error =>
      throw (.manifest
        s!"resident call-result refinement produced an invalid module: {repr error}")
  let module ← if policy.validateEachStep then
      applyStepsChecked module.functions.size policy.steps.toList module
    else do
      applyStepsPlanned module.functions.size policy.steps.toList
        #[] module
  let module ← match policy.publicExports with
    | none => pure module
    | some exports =>
        transform "dead-code pruning"
          (fun module => ResidentDeadCode.pruneToExports module exports
            policy.validateEachStep) module
  checkPostconditions policy module
  return module

/-- A successful link under a zero-import policy has no function imports.
The returned module is the same module passed to the postcondition check. -/
theorem linkModule_imports_empty_of_zero
    (policy : Policy) (module linked : Module)
    (zero : policy.requireZeroImports = true)
    (success : linkModule policy module = .ok linked) :
    linked.imports = #[] := by
  by_cases empty : linked.imports = #[]
  · exact empty
  · unfold linkModule at success
    simp only [Bind.bind, Except.bind, Except.mapError] at success
    repeat' first
      | split at success
      | simp_all
    all_goals
      simp only [pure, Except.pure, Except.ok.injEq] at success
      subst linked
      exact empty (checkPostconditions_imports_empty_of_zero policy _ zero (by assumption))

/-- Apply one symbolic policy and encode only the final linked module. -/
def linkArtifact (policy : Policy) (artifact : Source.ModuleArtifact) :
    Except Source.CompileError Source.ModuleArtifact := do
  let module ← linkModule policy artifact.module
  let bytes ← Fir.Wasm.Emit.encodeValidated module
    |>.mapError Source.CompileError.encoding
  return { artifact with module, bytes }

/--
Prepare a symbolic source module for an instance-lifetime arena. Pure lazy
constants become direct calls so no runtime root can retain scratch values;
the source module must then contain no globals before the resident allocator
is linked.
-/
def prepareArenaModule (module : Module) (validate : Bool := true) :
    Except Source.CompileError Module := do
  let module ← ResidentCache.eliminateLazyInitializers module validate
    |>.mapError fun error =>
      Source.CompileError.manifest
        s!"failed to eliminate lazy initializers for the arena: {repr error}"
  unless module.globals.isEmpty do
    throw (.manifest "arena source module retained resident globals")
  return module

/-- Prepare and encode a standalone source artifact for an instance-lifetime arena. -/
def prepareArenaArtifact (artifact : Source.ModuleArtifact) :
    Except Source.CompileError Source.ModuleArtifact := do
  let module ← prepareArenaModule artifact.module
  let bytes ← Fir.Wasm.Emit.encodeValidated module
    |>.mapError Source.CompileError.encoding
  return { artifact with module, bytes }

/--
Prepare an arena module, choose its resident-link policy from that prepared
module, and encode only the final linked artifact. `linkModule` supplies the
validation boundary for the unchecked arena rewrite and validates its output
before `encodeValidated` consumes it.
-/
def prepareArenaAndLinkArtifact (policyFor : Module → Policy)
    (artifact : Source.ModuleArtifact) :
    Except Source.CompileError Source.ModuleArtifact := do
  let module ← prepareArenaModule artifact.module false
  let module ← linkModule (policyFor module) module
  let bytes ← Fir.Wasm.Emit.encodeValidated module
    |>.mapError Source.CompileError.encoding
  return { artifact with module, bytes }

/--
Diagnostic-only preparation of a two-region instance arena by eagerly forcing
compiler lazy caches.
The synthesized idempotent initializer is exported from the source module and
must be called by the consumer before input allocation. Its post-call frontier
becomes the persistent lower region; public-call scratch is allocated above
that checkpoint and may be rewound safely.

This is unsafe for arbitrary source closures because it changes lazy
evaluation. Production packages use ordinary `linkArtifact` and the
cache-aware rewind floor instead.
-/
def prepareUnsafeEagerPersistentCacheArenaModule
    (module : Module) (validate : Bool := true) :
    Except Source.CompileError Module :=
  ResidentCache.installUnsafeEagerPersistentInitializer module validate
    |>.mapError fun error =>
      Source.CompileError.manifest
        s!"failed to install persistent lazy-cache initializer: {repr error}"

/-- The accepted common physical helper prefix, in dependency order. -/
def commonSteps : Array Step := #[
  .getTag,
  .isShared,
  .getObjTagNatAvailable,
  .readProjections,
  .allocator,
  .closureProjections,
  .closureMatches,
  .constructors,
  .immediateNaturals,
  .partialApplications,
  .setters,
  .increments,
  .releases,
  .tagSetters,
  .cacheSets,
  .scalarBoxesAvailable]

/--
The common physical prefix specialized to the runtime operations that are
actually present in one lowered module. `getTag` and `isShared` each install a
single exact runtime operation and therefore deliberately fail when that
operation is absent; the remaining common families already internalize every
matching operation and are valid no-ops on a narrow closure.

This operation-derived prefix lets generic consumers link small source
closures without maintaining application-specific helper lists. The fixed
`commonSteps` value remains the accepted policy for packages whose reviewed
closure contains both singleton operations.
-/
def availableCommonSteps (module : Module) : Array Step :=
  commonSteps.filter fun step =>
    match step with
    | .getTag => module.runtimeOperations.contains .getTag
    | .isShared => module.runtimeOperations.contains .isShared
    | _ => true

/-- Exact resident pipeline used by the accepted `Std.Format.prettyM` closure. -/
def prettyFormatPolicy : Policy := {
  steps := commonSteps ++ #[
    .numericStrict,
    .bigNumeric,
    .stringOperations,
    .stringLiterals,
    .fallbacks,
    .directSelfTailCallsRequired] }

/-- Public allocator operations required by persistent and scratch-arena adapters. -/
def allocatorExports : Array Name := #[
  ResidentAllocator.frontierName,
  ResidentAllocator.setFrontierName,
  ResidentAllocator.rewindName,
  ResidentAllocator.allocateName]

/--
Standard external declarations that a closed application asks source capture
to retain.  Every declaration is then either internalized by a checked resident
helper family or left in `ExternalRuntime.mathDeclarations` for the separately
compiled standard math runtime.  This inventory is independent of source entry
names and replaces per-application retained-external lists.
-/
@[no_expose] def closedApplicationExternalDeclarations : Array Name :=
  let declarations :=
    ResidentNumeric.externalDeclarations ++
    ResidentNatArithmetic.externalDeclarations ++
    ResidentFixedWidth.externalDeclarations ++
    ResidentFloat.externalDeclarations ++
    ExternalRuntime.mathDeclarations ++
    #[ResidentRuntime.getObjTagNatDeclaration] ++
    ResidentArray.availableExternalDeclarations ++
    ResidentByteArray.externalDeclarations ++
    #[ResidentNatMod.declaration, ResidentNatShift.declaration,
      ResidentNatShift.log2Declaration] ++
    #[ResidentPlatform.declaration] ++
    ResidentUSize.externalDeclarations ++
    ResidentString.availableExternalDeclarations ++
    ResidentHash.externalDeclarations ++
    #[ResidentName.declaration] ++
    ResidentScalarBox.externalDeclarations ++
    ResidentFallback.externalDeclarations
  declarations.foldl addUnique #[]

/-- The helper families, each with its names and the function that it uses to
check their signatures. -/
def residentFamilies : List (Array Name × (Name → Option Signature)) := [
  (ResidentNumeric.externalDeclarations, ResidentNumeric.expectedSignature?),
  (ResidentNatArithmetic.externalDeclarations, ResidentNatArithmetic.expectedSignature?),
  (ResidentFixedWidth.externalDeclarations, ResidentFixedWidth.expectedSignature?),
  (ResidentFloat.externalDeclarations, ResidentFloat.expectedSignature?),
  (#[ResidentRuntime.getObjTagNatDeclaration], fun _ => ResidentRuntime.getObjTagNatSignature),
  (ResidentArray.availableExternalDeclarations, ResidentArray.expectedSignature?),
  (ResidentByteArray.externalDeclarations, ResidentByteArray.expectedSignature?),
  (#[ResidentNatMod.declaration], fun _ => ResidentNatMod.signature),
  (#[ResidentNatShift.declaration, ResidentNatShift.log2Declaration],
    ResidentNatShift.expectedSignature?),
  (#[ResidentPlatform.declaration], fun _ => ResidentPlatform.signature),
  (ResidentUSize.externalDeclarations, ResidentUSize.expectedSignature?),
  (ResidentString.availableExternalDeclarations, ResidentString.expectedSignature?),
  (ResidentHash.externalDeclarations, ResidentHash.expectedSignature?),
  (#[ResidentName.declaration], fun _ => ResidentName.signature),
  (ResidentScalarBox.externalDeclarations, fun _ => ResidentScalarBox.uint32DecEqSignature),
  (ResidentFallback.externalDeclarations, ResidentFallback.expectedSignature?)]

/-- The signature at which the binary backend implements a declaration. The
math externals have a separate linker and are not included. -/
def residentSignature? (name : Name) : Option Signature :=
  if ExternalRuntime.mathDeclarations.contains name then none
  else residentFamilies.findSome? fun (names, signature?) =>
    if names.contains name then signature? name else none

/-- The linker implements a declaration with this lowered signature. -/
def implements (name : Name) (signature : Signature) : Bool :=
  residentSignature? name == some signature

/-- Every implemented declaration with its signature. -/
def residentSignatures : Array (Name × Signature) :=
  closedApplicationExternalDeclarations.filterMap fun name =>
    (residentSignature? name).map (name, ·)

-- Families that share a name agree on its signature.
#guard residentFamilies.all fun (names, signature?) => names.all fun name =>
  ExternalRuntime.mathDeclarations.contains name ||
    ((signature? name).isSome && signature? name == residentSignature? name)

-- Every name in the inventory has a signature.
#guard residentSignatures.map (·.1) ==
  closedApplicationExternalDeclarations.filter
    (!ExternalRuntime.mathDeclarations.contains ·)

def closedApplicationRetainedExternalNames : Array String :=
  closedApplicationExternalDeclarations.map Name.toString

/-- Available external-helper families in their dependency order. -/
def closedApplicationFamilySteps : Array Step := #[
  .numericAvailable,
  .bigNumeric,
  .natArithmeticAvailable,
  .fixedWidthAvailable,
  .floatAvailable,
  .arraysTrustedAvailable,
  .byteArraysTrustedAvailable,
  .natModAvailable,
  .natShiftAvailable,
  .platformAvailable,
  .usizeAvailable,
  .stringOperationsAvailable,
  .hashAvailable,
  .nameAvailable,
  .stringLiterals,
  .fallbacksAvailable,
  .directSelfTailCallsAvailable]

/--
Runtime policy for a closed structured application. It links only the
available operations in the larger scalar families, then retains the requested
source entries plus the low-level arena surface.
-/
def closedApplicationPolicy (sourceExports : Array Name) : Policy := {
  steps := commonSteps ++ closedApplicationFamilySteps
  publicExports := some (sourceExports ++ allocatorExports) }

/--
Generic closed-application policy derived from the lowered source module.
Unlike `closedApplicationPolicy`, it does not require singleton common runtime
operations that the source closure never emitted. Helper-family selection is
still explicit and fail-closed; only absence of those exact operations removes
their otherwise-strict linking steps.
-/
def closedApplicationAvailablePolicy (module : Module)
    (sourceExports : Array Name) : Policy := {
  steps := availableCommonSteps module ++ closedApplicationFamilySteps
  publicExports := some (sourceExports ++ allocatorExports) }

/--
The same generic resident closure with standard math externals deliberately
left for the checked external-runtime linker.
-/
@[no_expose] def closedApplicationFrontierPolicy (sourceExports : Array Name) : Policy := {
  closedApplicationPolicy sourceExports with
  allowedExternalImports := some ExternalRuntime.mathDeclarations
  requireZeroImports := false }

#guard !hasDuplicates prettyFormatPolicy.steps

#guard !hasDuplicates (closedApplicationPolicy #[`entry]).steps

-- The call-site rewrites require the same signatures.
#guard closedApplicationFamilySteps.all fun step =>
  (callSiteRewritesForStep step).all fun rewrite =>
    match rewrite.target with
    | .declaration name => implements name rewrite.signature
    | .runtime _ => true

#guard closedApplicationFamilySteps.contains .arraysTrustedAvailable

#guard !closedApplicationFamilySteps.contains .arraysAvailable

#guard closedApplicationFamilySteps.contains .byteArraysTrustedAvailable

#guard !closedApplicationFamilySteps.contains .byteArraysAvailable

#guard match validatePolicy {
  steps := #[.arraysAvailable, .arraysTrustedAvailable]
} with
  | .error _ => true
  | .ok _ => false

#guard match validatePolicy {
  steps := #[.byteArraysAvailable, .byteArraysTrustedAvailable]
} with
  | .error _ => true
  | .ok _ => false

private def emptyPolicyProbeModule : Module := {
  imports := #[]
  functions := #[]
  exports := #[]
  initializers := #[]
  runtimeOperations := #[] }

#guard (availableCommonSteps emptyPolicyProbeModule).contains .getTag == false

#guard (availableCommonSteps { emptyPolicyProbeModule with
  runtimeOperations := #[.getTag, .isShared]
}).take 2 == #[.getTag, .isShared]

#guard !hasDuplicates
  (closedApplicationAvailablePolicy emptyPolicyProbeModule #[`entry]).steps

#guard (closedApplicationPolicy #[`entry]).publicExports ==
  some (#[`entry] ++ allocatorExports)

#guard !closedApplicationRetainedExternalNames.contains "Float.ofScientific"

#guard ExternalRuntime.sourceDeclarations.contains `Float.ofScientific

#guard (closedApplicationFrontierPolicy #[`entry]).allowedExternalImports ==
  some ExternalRuntime.mathDeclarations

#guard (closedApplicationRetainedExternalNames.foldl addUnique #[]).size ==
  closedApplicationRetainedExternalNames.size

#guard match validatePolicy { steps := #[.getTag, .getTag] } with
  | .error (.manifest _) => true
  | _ => false

#guard match validatePolicy { steps := #[.numericStrict, .numericAvailable] } with
  | .error (.manifest _) => true
  | _ => false

private def expandingRewriteProbePolicy (validateEachStep : Bool) : Policy := {
  steps := #[.allocator, .partialApplications]
  validateEachStep
  publicExports := some ResidentClosureAllocation.exampleModule.exports }

#guard match
    linkModule (expandingRewriteProbePolicy false)
      ResidentClosureAllocation.exampleModule,
    linkModule (expandingRewriteProbePolicy true)
      ResidentClosureAllocation.exampleModule with
  | .ok planned, .ok materialized =>
      match Fir.Wasm.Emit.encode planned, Fir.Wasm.Emit.encode materialized with
      | .ok plannedBytes, .ok materializedBytes =>
          plannedBytes == materializedBytes
      | _, _ => false
  | _, _ => false

/-- `f x := let y := 7; release x; let r := f y; release y; return r`. The number
needs no release, and without it the self call would be in tail position. -/
private def droppedReleaseExample : Module :=
  let x : FVarId := ⟨`x⟩
  let y : FVarId := ⟨`y⟩
  let r : FVarId := ⟨`r⟩
  let release : Instruction := .call (.runtime (.dec 1 true none))
  { imports := #[Fir.Wasm.runtimeImport 0 (.dec 1 true none)]
    functions := #[{
      name := `f, params := #[(x, .tobject)], results := #[.tobject]
      locals := #[(y, .tagged), (r, .tobject)]
      body := [.i32Const .tagged 15, .localSet y, .localGet x, release,
        .localGet y, .call (.declaration `f), .localSet r,
        .localGet y, release, .localGet r, .ret] }]
    exports := #[`f]
    initializers := #[]
    runtimeOperations := #[.dec 1 true none]
    memory := some ResidentRuntime.residentMemory }

/-- The release of `y` stays while `ResidentRelease.droppableKinds` is empty. The self call is then not in tail position:
it stays a call, and the later steps still link the releases. -/
private def keptReleaseLinks (validateEachStep : Bool) : Bool :=
  match linkModule { steps := #[.releases, .directSelfTailCallsAvailable], validateEachStep } droppedReleaseExample with
  | .ok linked =>
      let body := linked.functions.map (·.body) |>.getD 0 []
      let calls (p : Name → Bool) := (body.filter fun | .call (.declaration name) => p name | _ => false).length
      linked.runtimeOperations.isEmpty && calls (· == `f) == 1 && calls (· != `f) == 2
  | .error _ => false

#guard keptReleaseLinks false && keptReleaseLinks true

/-- The strict step still needs a self call in the program, in both modes. -/
private def withoutSelfCall : Module :=
  { droppedReleaseExample with
    functions := droppedReleaseExample.functions.map fun f => { f with body := [.localGet ⟨`x⟩, .ret] }
    imports := #[]
    runtimeOperations := #[] }

#guard [false, true].all fun validateEachStep =>
  !(linkModule { steps := #[.directSelfTailCallsRequired], validateEachStep } withoutSelfCall).isOk &&
    (linkModule { steps := #[.directSelfTailCallsAvailable], validateEachStep } withoutSelfCall).isOk

end Fir.Wasm.Emit.ResidentLinker

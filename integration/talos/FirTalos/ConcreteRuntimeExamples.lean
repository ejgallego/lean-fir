import FirTalos.ConcreteResolver
import FirTalos.DifferentialExamples
import Fir.Wasm.Examples
import Fir.Wasm.Emit.Examples
import Fir.Wasm.Emit.ResidentReferenceCount
import Fir.Wasm.Emit.ResidentRelease
import Fir.Wasm.Emit.ResidentByteArray
import Interpreter.Wasm.Semantics

namespace FirTalos.Concrete

open Lean.Compiler
open Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples
open Fir.Wasm.Concrete

private structure RuntimeFixture where
  source : Fir.Wasm.Module
  target : Wasm.Module
  hosts : ResolvedHosts

private def runtimeFixture? (program : Fir.LeanIR.ImpureProgram) :
    Option RuntimeFixture := do
  let source ← match Fir.Wasm.lower program with
    | .ok source => some source
    | .error _ => none
  let adapted ← match FirTalos.adapt source with
    | .ok adapted => some adapted
    | .error _ => none
  let hosts ← match resolveHosts source with
    | .ok hosts => some hosts
    | .error _ => none
  return { source, target := adapted.wasmModule, hosts }

private def RuntimeFixture.importsResolveExactly (fixture : RuntimeFixture) : Bool :=
  fixture.source.imports.size == fixture.hosts.hosts.length &&
    fixture.target.imports.length == fixture.hosts.env.funcs.length &&
    fixture.hosts.env.funcs.length == fixture.hosts.spec.contracts.length &&
    (fixture.source.imports.toList.zip fixture.hosts.hosts).all fun pair =>
      pair.fst.key == pair.snd.key &&
        pair.snd.function.params ==
          pair.fst.signature.params.toList.map FirTalos.abiKind &&
        pair.snd.function.results ==
          pair.fst.signature.results.toList.map FirTalos.abiKind

private def RuntimeFixture.runMain (fixture : RuntimeFixture) : Wasm.Result Host :=
  Wasm.run 100 fixture.target ((fixture.target.findExport "main").getD 0)
    (initialStore fixture.source fixture.target) [] fixture.hosts.env

private def RuntimeFixture.runMainWithExternals (fixture : RuntimeFixture)
    (externals : Fir.Wasm.Concrete.ConcreteExternalImpl) : Wasm.Result Host :=
  Wasm.run 100 fixture.target ((fixture.target.findExport "main").getD 0)
    (initialStore fixture.source fixture.target externals) [] fixture.hosts.env

private def fixtureReturnsWord? (program : Fir.LeanIR.ImpureProgram)
    (expected : UInt32) : Bool :=
  (runtimeFixture? program).any fun fixture =>
    fixture.importsResolveExactly &&
      match fixture.runMain with
      | .Success [.i32 result] store =>
          result == expected && store.host.failure?.isNone
      | _ => false

private def fixtureReturnsI64? (program : Fir.LeanIR.ImpureProgram)
    (expected : UInt64) : Bool :=
  (runtimeFixture? program).any fun fixture =>
    fixture.importsResolveExactly &&
      match fixture.runMain with
      | .Success [.i64 result] store =>
          result == expected && store.host.failure?.isNone
      | _ => false

private def fixtureDeadObjectClassifiesAsSourceAddress?
    (program : Fir.LeanIR.ImpureProgram) : Bool :=
  (runtimeFixture? program).any fun fixture =>
    fixture.importsResolveExactly &&
      match fixture.runMain with
      | .Trap store _ =>
          match store.host.failure? with
          | some (.runtime (.source (.address (.deadObject _)))) => true
          | _ => false
      | _ => false

-- Complete lowered modules now execute against concrete linear memory rather
-- than semantic handles for the first artifact-ready fragment.
#guard fixtureReturnsWord? Fir.Wasm.abiLiteralProgram 85

-- The first heap allocation begins at the frozen aligned concrete frontier.
#guard fixtureReturnsWord? FirTalos.abiStringProgram 1024

#guard fixtureReturnsWord? Fir.Wasm.abiCtorProjectionProgram 15

#guard fixtureReturnsWord? Fir.Wasm.abiCaseProgram 3

#guard fixtureReturnsWord? Fir.Wasm.abiDefaultCaseProgram 11

#guard fixtureReturnsWord? FirTalos.abiUSizeProjectionProgram 0

private def acceptedScalarLayoutMismatchIsStructured : Bool :=
  match runtimeFixture? Fir.Wasm.abiMutationProgram with
  | some fixture =>
      fixture.importsResolveExactly &&
        match fixture.runMain with
        | .Trap store _ =>
            store.host.failure? == some (.runtime (.source (.runtime
              (.scalarFieldMissing 1 0))))
        | _ => false
  | none => false

#guard acceptedScalarLayoutMismatchIsStructured

/-- Candidate structured-fault discrepancy: FIR tracks whether a packed
coordinate has been written, while the concrete heap currently exposes the
zero-filled bytes of every layout-valid coordinate. -/
private def uninitializedScalarProjectionProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] u64Type (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 1))) <|
      .let (letDecl p objType (.ctor layoutInfo #[.fvar x])) <|
      .let (letDecl r u64Type (.sproj 2 0 p)) <|
      .return r)] }

#guard faulted? (runMain uninitializedScalarProjectionProgram)
  (.scalarFieldMissing 2 0)

#guard fixtureReturnsI64? uninitializedScalarProjectionProgram 0

private def unreachableFaultProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] u64Type (.code (.unreach u64Type))] }

#guard faulted? (runMain unreachableFaultProgram) .unreachable

/-- Native Wasm unreachability currently loses FIR's structured fault
classification. This regression prevents T4 from accidentally treating the
plain Talos trap message as an exact `ConcreteErrorSourceRel` witness. -/
private def unreachableTrapHasNoStructuredFailure : Bool :=
  (runtimeFixture? unreachableFaultProgram).any fun fixture =>
    fixture.importsResolveExactly &&
      match fixture.runMain with
      | .Trap store message =>
          message == "unreachable" && store.host.failure?.isNone
      | _ => false

#guard unreachableTrapHasNoStructuredFailure

/-- A retained one-field allocation is too small for an in-place three-field
replacement (with 4-byte object slots and 8-byte alignment, 1 and 2 fields both
take 40 bytes while 3 fields require 48 bytes). FIR's allocation-agnostic
semantic heap nevertheless succeeds; the wasm32 retained-capacity analysis must
reject this program before lowering it as supported. -/
private def oversizedReuseProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] LCNF.ImpureType.tobject (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 70))) <|
      .let (letDecl p objType
        (.ctor { pairInfo with size := 1 } #[.fvar x])) <|
      .let (letDecl r objType (.reset 1 p)) <|
      .let (letDecl y LCNF.ImpureType.tobject (.lit (.nat 71))) <|
      .let (letDecl z objType
        (.reuse r { pairInfo with size := 3 } false
          #[.fvar y, .fvar x, .fvar x])) <|
      .let (letDecl s LCNF.ImpureType.tobject (.oproj 0 z)) <|
      .return s)] }

#guard !Fir.Wasm.supportedProgram oversizedReuseProgram

#guard match Fir.Wasm.validateSupported oversizedReuseProgram with
  | .error (.unsupportedCode `main) => true
  | _ => false

#guard returned? (runMain oversizedReuseProgram) (.object (.tagged 71))

/-- A definitely empty reset token takes the fresh-allocation branch, so it
may safely grow to a nonempty constructor without a retained extent. -/
private def emptyTokenGrowthProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] LCNF.ImpureType.tobject (.code <|
      .let (letDecl p taggedType (.ctor falseInfo #[])) <|
      .let (letDecl r objType (.reset 0 p)) <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 91))) <|
      .let (letDecl y LCNF.ImpureType.tobject (.lit (.nat 92))) <|
      .let (letDecl z objType
        (.reuse r pairInfo false #[.fvar x, .fvar y])) <|
      .let (letDecl s LCNF.ImpureType.tobject (.oproj 0 z)) <|
      .return s)] }

#guard Fir.Wasm.supportedProgram emptyTokenGrowthProgram

#guard Fir.Wasm.validateSupported emptyTokenGrowthProgram matches .ok _

#guard returned? (runMain emptyTokenGrowthProgram) (.object (.tagged 91))

#guard fixtureReturnsWord? emptyTokenGrowthProgram 183

/-- Raw lowering remains useful as a regression oracle: bypassing the
supported-fragment gate reaches the exact concrete capacity trap. -/
private def oversizedReuseTrapsOnConcreteCapacity : Bool :=
  (runtimeFixture? oversizedReuseProgram).any fun fixture =>
    fixture.importsResolveExactly &&
      match fixture.runMain with
      | .Trap store _ =>
          match store.host.failure? with
          | some (.runtime (.target (.memory
              (.reuseAllocationTooSmall _ _)))) => true
          | _ => false
      | _ => false

#guard oversizedReuseTrapsOnConcreteCapacity

-- FIR identifies a deleted semantic location as a source `deadObject` fault;
-- the concrete host retains its physical address in the source-address channel
-- for witness-indexed translation back to that location.
#guard faulted? (runMain deletedProgram) (.deadObject 0)

#guard fixtureDeadObjectClassifiesAsSourceAddress? deletedProgram

/-- The positive scalar-mutation fixture uses the exact slot index emitted by
Lean 4.33's `ToImpure`: object fields plus `USize` fields. -/
private def compilerShapedScalarMutationProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] u64Type (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 1))) <|
      .let (letDecl y LCNF.ImpureType.tobject (.lit (.nat 2))) <|
      .let (letDecl p objType (.ctor layoutInfo #[.fvar x])) <|
      .let (letDecl u usizeType (.lit (.usize 55))) <|
      .uset p 1 u <|
      .let (letDecl s u64Type (.lit (.uint64 66))) <|
      .sset p 2 0 s u64Type <|
      .oset p 0 (.fvar y) <|
      .setTag p 4 <|
      .let (letDecl r u64Type (.sproj 2 0 p)) <|
      .return r)] }

#guard fixtureReturnsI64? compilerShapedScalarMutationProgram 66

-- The remaining packed-integer widths cross the same complete
-- lowering/adapter/resolver/concrete-host path and return on wasm32 lanes.
#guard fixtureReturnsWord? Fir.Wasm.Emit.Examples.abiUInt8MutationProgram 255

#guard fixtureReturnsWord? Fir.Wasm.Emit.Examples.abiUInt16MutationProgram 65535

#guard fixtureReturnsWord? Fir.Wasm.Emit.Examples.abiUInt32MutationProgram
  4294967295

/-- The replacement proof boundary is executable: a second write to the same
packed coordinate supersedes the first source field and concrete bytes. -/
private def repeatedScalarMutationProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] u64Type (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 1))) <|
      .let (letDecl p objType (.ctor layoutInfo #[.fvar x])) <|
      .let (letDecl s u64Type (.lit (.uint64 66))) <|
      .sset p 2 0 s u64Type <|
      .let (letDecl u u64Type (.lit (.uint64 77))) <|
      .sset p 2 0 u u64Type <|
      .let (letDecl r u64Type (.sproj 2 0 p)) <|
      .return r)] }

#guard fixtureReturnsI64? repeatedScalarMutationProgram 77

/-- A `UInt64` write at the second packed coordinate preserves the first
disjoint field through lowering, adaptation, host resolution, and execution. -/
private def disjointUInt64ScalarMutationProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] u64Type (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 1))) <|
      .let (letDecl p objType
        (.ctor { layoutInfo with ssize := 16 } #[.fvar x])) <|
      .let (letDecl s u64Type (.lit (.uint64 66))) <|
      .sset p 2 0 s u64Type <|
      .let (letDecl u u64Type (.lit (.uint64 77))) <|
      .sset p 2 8 u u64Type <|
      .let (letDecl r u64Type (.sproj 2 0 p)) <|
      .return r)] }

#guard fixtureReturnsI64? disjointUInt64ScalarMutationProgram 66

/-- The corresponding 32-bit writer frames an earlier disjoint coordinate. -/
private def disjointUInt32ScalarMutationProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] LCNF.ImpureType.uint32 (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 1))) <|
      .let (letDecl p objType (.ctor layoutInfo #[.fvar x])) <|
      .let (letDecl s LCNF.ImpureType.uint32 (.lit (.uint32 66))) <|
      .sset p 2 0 s LCNF.ImpureType.uint32 <|
      .let (letDecl u LCNF.ImpureType.uint32 (.lit (.uint32 77))) <|
      .sset p 2 4 u LCNF.ImpureType.uint32 <|
      .let (letDecl r LCNF.ImpureType.uint32 (.sproj 2 0 p)) <|
      .return r)] }

#guard fixtureReturnsWord? disjointUInt32ScalarMutationProgram 66

/-- The halfword writer likewise preserves an earlier disjoint halfword. -/
private def disjointUInt16ScalarMutationProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] LCNF.ImpureType.uint16 (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 1))) <|
      .let (letDecl p objType (.ctor layoutInfo #[.fvar x])) <|
      .let (letDecl s LCNF.ImpureType.uint16 (.lit (.uint16 66))) <|
      .sset p 2 0 s LCNF.ImpureType.uint16 <|
      .let (letDecl u LCNF.ImpureType.uint16 (.lit (.uint16 77))) <|
      .sset p 2 2 u LCNF.ImpureType.uint16 <|
      .let (letDecl r LCNF.ImpureType.uint16 (.sproj 2 0 p)) <|
      .return r)] }

#guard fixtureReturnsWord? disjointUInt16ScalarMutationProgram 66

/-- The byte writer completes disjoint retained-coordinate execution. -/
private def disjointUInt8ScalarMutationProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] u8Type (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 1))) <|
      .let (letDecl p objType (.ctor layoutInfo #[.fvar x])) <|
      .let (letDecl s u8Type (.lit (.uint8 66))) <|
      .sset p 2 0 s u8Type <|
      .let (letDecl u u8Type (.lit (.uint8 77))) <|
      .sset p 2 1 u u8Type <|
      .let (letDecl r u8Type (.sproj 2 0 p)) <|
      .return r)] }

#guard fixtureReturnsWord? disjointUInt8ScalarMutationProgram 66

private def decrementGraphProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] LCNF.ImpureType.tobject (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 10))) <|
      .let (letDecl p objType
        (.ctor { pairInfo with size := 1 } #[.fvar x])) <|
      .dec p 1 true false (some 1) <|
      .let (letDecl r LCNF.ImpureType.tobject (.lit (.nat 12))) <|
      .return r)] }

#guard fixtureReturnsWord? decrementGraphProgram 25

/-- Unchecked release follows the same recursive heap path for an ordinary
constructor; only tagged/promoted inputs distinguish the check bit. -/
private def uncheckedDecrementGraphProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] LCNF.ImpureType.tobject (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 10))) <|
      .let (letDecl p objType
        (.ctor { pairInfo with size := 1 } #[.fvar x])) <|
      .dec p 1 false false (some 1) <|
      .let (letDecl r LCNF.ImpureType.tobject (.lit (.nat 12))) <|
      .return r)] }

#guard fixtureReturnsWord? uncheckedDecrementGraphProgram 25

private def deleteObjectProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] LCNF.ImpureType.tobject (.code <|
      .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 20))) <|
      .let (letDecl p objType
        (.ctor { pairInfo with size := 1 } #[.fvar x])) <|
      .del p <|
      .let (letDecl r LCNF.ImpureType.tobject (.lit (.nat 22))) <|
      .return r)] }

#guard fixtureReturnsWord? deleteObjectProgram 45

private def cachedHeapDecl : LCNF.Decl .impure :=
  decl `FirTalos.Concrete.cachedHeap #[] objType (.code <|
    .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 42))) <|
    .let (letDecl p objType
      (.ctor { pairInfo with size := 1 } #[.fvar x])) <|
    .return p)

private def cachedQ : Lean.FVarId := Lean.FVarId.mk `cachedQ

private def cachedHeapProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[cachedHeapDecl,
      decl `main #[] LCNF.ImpureType.tobject (.code <|
        .let (letDecl p objType
          (.fap `FirTalos.Concrete.cachedHeap #[])) <|
        .let (letDecl cachedQ objType
          (.fap `FirTalos.Concrete.cachedHeap #[])) <|
        .let (letDecl r LCNF.ImpureType.tobject (.oproj 0 cachedQ)) <|
        .return r)] }

/--
Regression witness for `FIR-BUG-wasm-none-lazy-source-step-count`.

After four source steps, an internal cached declaration is still finishing
its body; its cache and caller-bind frames have not yet been consumed.
-/
private def cachedHeapFourStepsRemainInCallee : Bool :=
  match cachedHeapProgram.findDecl? `main with
  | some { value := .code code, .. } =>
      match run 4 rejectExternals {
          program := cachedHeapProgram
          control := .code code } with
      | .outOfFuel {
          control := .code (.return _)
          frames := .cache name :: .bind _ _ _ _ :: _
          .. } =>
          name == `FirTalos.Concrete.cachedHeap
      | _ => false
  | _ => false

#guard cachedHeapFourStepsRemainInCallee

/--
The structured miss protocol reaches the caller after the three-step internal
body, publishes the semantic global, and consumes both cache and bind frames.
-/
private def cachedHeapSevenStepsPublishAndResume : Bool :=
  match cachedHeapProgram.findDecl? `main with
  | some { value := .code code, .. } =>
      match run 7 rejectExternals {
          program := cachedHeapProgram
          control := .code code } with
      | .outOfFuel {
          control := .code (.let _ _)
          frames := []
          runtime
          .. } =>
          (findGlobal? runtime.globals
            `FirTalos.Concrete.cachedHeap).isSome
      | _ => false
  | _ => false

#guard cachedHeapSevenStepsPublishAndResume

#guard fixtureReturnsWord? cachedHeapProgram 85

/--
Whole-module recursive cache regression: the cached root owns a constructor
which owns the immediate payload. The second call must hit the published root
after recursive persistence, and both generated projections must remain live.
-/
private def cachedNestedHeapDecl : LCNF.Decl .impure :=
  decl `FirTalos.Concrete.cachedNestedHeap #[] objType (.code <|
    .let (letDecl x LCNF.ImpureType.tobject (.lit (.nat 42))) <|
    .let (letDecl p objType
      (.ctor { pairInfo with size := 1 } #[.fvar x])) <|
    .let (letDecl cachedQ objType
      (.ctor { pairInfo with size := 1 } #[.fvar p])) <|
    .return cachedQ)

private def cachedNestedHeapProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[cachedNestedHeapDecl,
      decl `main #[] LCNF.ImpureType.tobject (.code <|
        .let (letDecl p objType
          (.fap `FirTalos.Concrete.cachedNestedHeap #[])) <|
        .let (letDecl cachedQ objType
          (.fap `FirTalos.Concrete.cachedNestedHeap #[])) <|
        .let (letDecl x objType (.oproj 0 cachedQ)) <|
        .let (letDecl r LCNF.ImpureType.tobject (.oproj 0 x)) <|
        .return r)] }

#guard fixtureReturnsWord? cachedNestedHeapProgram 85

#guard fixtureReturnsWord? Fir.Wasm.abiObjectMutationProgram 177

/-- Erased object arguments remain canonical physical zeroes across allocation,
mutation, projection, and the complete generated-module return path. -/
private def erasedObjectMutationProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[decl `main #[] LCNF.ImpureType.erased (.code <|
      .let (letDecl p objType
        (.ctor { pairInfo with size := 1 } #[.erased])) <|
      .oset p 0 .erased <|
      .let (letDecl r LCNF.ImpureType.erased (.oproj 0 p)) <|
      .return r)] }

#guard fixtureReturnsWord? erasedObjectMutationProgram 0

#guard fixtureReturnsWord? Fir.Wasm.abiTagMutationProgram 199

#guard fixtureReturnsI64?
  (FirTalos.abiBoxRoundtripProgram FirTalos.differentialMaxUInt64)
  FirTalos.differentialMaxUInt64

#guard fixtureReturnsWord? FirTalos.abiIsSharedTaggedProgram 1

#guard fixtureReturnsWord? FirTalos.abiIsSharedUniqueProgram 0

#guard fixtureReturnsWord? Fir.Wasm.abiResetReuseProgram 143

#guard fixtureReturnsWord? Fir.Wasm.abiSharedResetProgram 163

#guard fixtureReturnsWord? Fir.Wasm.abiDirectCallProgram 23

-- Closure headers use module-derived dispatch and capture-descriptor tables.
-- This complete call allocates one closure, matches its metadata, projects the
-- fixed capture, and invokes the lowered declaration directly.
#guard fixtureReturnsWord? Fir.Wasm.abiClosureCallProgram 43

-- Successive underapplication extends the capture layout from one to two
-- fields before the final generated trampoline dispatches the three-argument
-- call. Both descriptor rows are derived from the module's runtime operations.
#guard fixtureReturnsWord? Fir.Wasm.abiClosureUnderApplyProgram 63

-- Erased captures occupy their canonical physical slot but need no metadata
-- projection in the generated trampoline.
#guard fixtureReturnsWord? Fir.Wasm.abiClosureErasedCaptureProgram 47

-- Recursive direct calls share the same generated-function index space used
-- by closure dispatch and remain executable under the concrete host store.
#guard fixtureReturnsWord? Fir.Wasm.abiRecursiveCallProgram 41

-- String literals now resolve to the executable UTF-8 concrete host.
#guard (hostFn? (.literal (.str "concrete") .object)).isSome

/-- Closed initial-state instance of the string-allocation refinement used by
the generated literal rule. -/
theorem initialUnicodeString_liveHeapRel
    (heap : MemoryState) (word : Word32)
    (allocated : allocateString MemoryState.initial "hello α_world_β" =
      .ok (heap, word)) :
    ∃ nextWitness,
      (initialWitness #[] #[]).Extends nextWitness ∧
      LiveHeapRel heap nextWitness
        (literal ({} : RuntimeState) (.str "hello α_world_β")).1 ∧
      ValueRel nextWitness .object (.word32 word)
        (literal ({} : RuntimeState) (.str "hello α_world_β")).2 := by
  obtain ⟨nextWitness, extendsWitness, _, heapRel, valueRel⟩ :=
    allocateString_liveHeapRel_extends MemoryState.initial heap
      (initialWitness #[] #[]) ({} : RuntimeState) "hello α_world_β" word
      (LiveHeapRel.initial #[] #[]) allocated
  exact ⟨nextWitness, extendsWitness, heapRel, valueRel⟩

-- Packed float projection resolves to the same executable concrete scalar
-- host family as the integer widths.
#guard (hostFn? (.scalarProj 1 0 .float32)).isSome

private def echoConcreteExternal : Fir.Wasm.Concrete.ConcreteExternalImpl where
  call request before :=
    match request.args[0]? with
    | some value => .ok {
        value
        heap := before.heap
        world := before.world + 1 }
    | none =>
        .error (.source (.externalFailure request.name "missing argument"))

/-- The complete lowered external fixture resolves its source metadata,
decodes UInt64 directly from the i64 lane, updates concrete world/trace state,
and returns the same physical lane without a semantic handle table. -/
private def externalFixtureReturnsAndRecords : Bool :=
  (runtimeFixture? externalProgram).any fun fixture =>
    fixture.importsResolveExactly &&
      match fixture.runMainWithExternals echoConcreteExternal with
      | .Success [.i64 result] store =>
          result == 90 && store.host.failure?.isNone &&
            store.host.runtime.world == 1 &&
            store.host.runtime.trace.size == 1 &&
            store.host.runtime.trace[0]?.any fun event =>
              event.name == `external &&
                event.paramKinds == #[.uint64] &&
                event.resultKind == .uint64 &&
                match event.args[0]?, event.result with
                | some (LaneValue.word64 argument),
                    LaneValue.word64 returned =>
                    event.args.size == 1 && argument == 90 && returned == 90
                | _, _ => false
      | _ => false

#guard externalFixtureReturnsAndRecords

private def externalFixtureRejectsByDefault : Bool :=
  (runtimeFixture? externalProgram).any fun fixture =>
    fixture.importsResolveExactly &&
      match fixture.runMain with
      | .Trap store _ =>
          store.host.failure? == some (.runtime (.source (.runtime
            (.externalFailure `external
              "no concrete external implementation installed"))))
      | _ => false

#guard externalFixtureRejectsByDefault

private def wrongLaneConcreteExternal :
    Fir.Wasm.Concrete.ConcreteExternalImpl where
  call _ before := .ok {
    value := .word32 (Word32.ofUInt32 90)
    heap := before.heap
    world := before.world }

private def externalFixtureRejectsWrongResultLane : Bool :=
  (runtimeFixture? externalProgram).any fun fixture =>
    fixture.importsResolveExactly &&
      match fixture.runMainWithExternals wrongLaneConcreteExternal with
      | .Trap store _ =>
          store.host.failure? == some (.resultLaneMismatch .i64 .i32)
      | _ => false

#guard externalFixtureRejectsWrongResultLane

private def emptyHostStore : Wasm.Store Host :=
  ({ funcs := [] } : Wasm.Module).initialStore

-- Non-ASCII literals retain the exact canonical UTF-8 bytes and frozen header
-- metadata at the concrete host boundary.
#guard match stringLiteralStep "hello α_world_β" emptyHostStore [] with
  | .Return [.i32 bits] store =>
      let address := Word32.ofUInt32 bits
      match store.host.runtime.heap.readLiveHeader address,
          readStringPayload store.host.runtime.heap address with
      | .ok header, .ok bytes =>
          header.kind == .string && header.aux0 == stringUtf8Marker &&
            header.aux1.toNat == bytes.length && header.aux2 == 0 &&
            header.aux3 == 0 &&
            bytes == stringUtf8Bytes "hello α_world_β"
      | _, _ => false
  | _ => false

-- The executable concrete host decodes immediate object words without any
-- semantic handle table.
#guard match getTagStep emptyHostStore [.i32 15] with
  | .Return [.i64 tag] store =>
      tag == 7 && store.host.failure?.isNone
  | _ => false

-- ABI arity failures are retained separately from checked heap failures.
#guard match getTagStep emptyHostStore [] with
  | .Trap store _ =>
      store.host.failure? == some (.arityMismatch 1 0)
  | _ => false

-- A correctly sized call with the wrong physical lane has its own diagnosis.
#guard match getTagStep emptyHostStore [.i64 0] with
  | .Trap store _ =>
      store.host.failure? == some (.laneMismatch 0 .i32)
  | _ => false

private def projectionInfo : Lean.Compiler.LCNF.CtorInfo := {
  name := `FirTalos.Concrete.projection
  cidx := 3
  size := 1
  usize := 0
  ssize := 0 }

-- The semantic allocator currently folds a wrong field count into the broad
-- malformed bucket, while the concrete allocator retains a dedicated source
-- arity fault.
#guard match allocCtor ({} : RuntimeState) projectionInfo #[] with
  | .error (.malformed _) => true
  | _ => false

#guard match allocCtorStep projectionInfo #[] .object emptyHostStore [] with
  | .Trap store _ =>
      store.host.failure? == some (.runtime (.source (.runtime
        (.arityMismatch 1 0))))
  | _ => false

private def objectProjectionFixture :
    Except ConcreteError (Wasm.Store Host × Word32) := do
  let field := Word32.encodeImmediate 11 (by decide)
  let (heap, object) ← allocateConstructor MemoryState.initial projectionInfo
    #[field]
  let store : Wasm.Store Host := {
    emptyHostStore with
    host := { emptyHostStore.host with
      runtime := { emptyHostStore.host.runtime with heap } } }
  return (store, object)

-- The concrete Talos host projects the exact word stored in an eight-byte
-- semantic object slot and leaves its failure channel clear.
#guard match objectProjectionFixture with
  | .ok (store, object) =>
      match objectProjStep 0 store [.i32 (UInt32.ofNat object.value)] with
      | .Return [.i32 field] next =>
          field == 23 && next.host.failure?.isNone
      | _ => false
  | .error _ => false

-- Object projection retains the complete FIR bounds fault at the Talos
-- boundary rather than collapsing it into an unstructured Wasm trap.
#guard match objectProjectionFixture with
  | .ok (store, object) =>
      match objectProjStep 1 store [.i32 (UInt32.ofNat object.value)] with
      | .Trap next _ =>
          next.host.failure? == some (.runtime (.source (.runtime
            (.objectFieldOutOfBounds 1 1))))
      | _ => false
  | .error _ => false

-- The matching object setter reports the same bounds payload before storing;
-- the original slot remains observable after the trap.
#guard match objectProjectionFixture with
  | .ok (store, object) =>
      match objectSetStep 1 .tagged store
          [.i32 (UInt32.ofNat object.value), .i32 99] with
      | .Trap next _ =>
          match next.host.failure?, readObjectField next.host.runtime.heap object 0 with
          | some (.runtime (.source (.runtime
                (.objectFieldOutOfBounds 1 1)))), .ok field =>
              field.value == 23
          | _, _ => false
      | _ => false
  | .error _ => false

private def usizeProjectionInfo : Lean.Compiler.LCNF.CtorInfo := {
  name := `FirTalos.Concrete.usizeProjection
  cidx := 4
  size := 0
  usize := 1
  ssize := 0 }

private def usizeProjectionFixture :
    Except ConcreteError (Wasm.Store Host × Word32) := do
  let (heap, object) ← allocateConstructor MemoryState.initial
    usizeProjectionInfo #[]
  let heap ← writeUSizeField heap object 0 4294967295
  let store : Wasm.Store Host := {
    emptyHostStore with
    host := { emptyHostStore.host with
      runtime := { emptyHostStore.host.runtime with heap } } }
  return (store, object)

-- USize projection preserves the full wasm32 payload in an i32 lane.
#guard match usizeProjectionFixture with
  | .ok (store, object) =>
      match usizeProjStep 0 store [.i32 (UInt32.ofNat object.value)] with
      | .Return [.i32 value] next =>
          value == 4294967295 && next.host.failure?.isNone
      | _ => false
  | .error _ => false

-- USize projection preserves its exact index and declared size in the
-- source-classified Talos failure channel.
#guard match usizeProjectionFixture with
  | .ok (store, object) =>
      match usizeProjStep 1 store [.i32 (UInt32.ofNat object.value)] with
      | .Trap next _ =>
          next.host.failure? == some (.runtime (.source (.runtime
            (.usizeFieldOutOfBounds 1 1))))
      | _ => false
  | .error _ => false

-- The matching USize setter traps before storing and preserves the existing
-- maximum-width field.
#guard match usizeProjectionFixture with
  | .ok (store, object) =>
      match usizeSetStep 1 store
          [.i32 (UInt32.ofNat object.value), .i32 37] with
      | .Trap next _ =>
          match next.host.failure?, readUSizeField next.host.runtime.heap object 0 with
          | some (.runtime (.source (.runtime
                (.usizeFieldOutOfBounds 1 1)))), .ok field =>
              field == 4294967295
          | _, _ => false
      | _ => false
  | .error _ => false

-- USize mutation consumes and stores the full i32 lane while preserving the
-- constructor header used to locate the semantic slot.
#guard match usizeProjectionFixture with
  | .ok (store, object) =>
      match usizeSetStep 0 store
          [.i32 (UInt32.ofNat object.value), .i32 37] with
      | .Return [] next =>
          match readTag next.host.runtime.heap object,
              readUSizeField next.host.runtime.heap object 0 with
          | .ok tag, .ok field =>
              tag == 4 && field == 37 && next.host.failure?.isNone
          | _, _ => false
      | _ => false
  | .error _ => false

private def scalarProjectionInfo : Lean.Compiler.LCNF.CtorInfo := {
  name := `FirTalos.Concrete.scalarProjection
  cidx := 5
  size := 0
  usize := 0
  ssize := 8 }

private def scalarProjectionFixture :
    Except ConcreteError (Wasm.Store Host × Word32) := do
  let (heap, object) ← allocateConstructor MemoryState.initial
    scalarProjectionInfo #[]
  let heap ← writeScalarUInt64Field heap object 0 0 18446744073709551615
  let store : Wasm.Store Host := {
    emptyHostStore with
    host := { emptyHostStore.host with
      runtime := { emptyHostStore.host.runtime with heap } } }
  return (store, object)

-- The packed-scalar dispatcher preserves a 64-bit field and lane exactly.
#guard match scalarProjectionFixture with
  | .ok (store, object) =>
      match scalarProjStep 0 0 .uint64 store
          [.i32 (UInt32.ofNat object.value)] with
      | .Return [.i64 value] next =>
          value == 18446744073709551615 && next.host.failure?.isNone
      | _ => false
  | .error _ => false

-- Each supported packed scalar mutation preserves its exact physical lane
-- and is immediately observable through the matching checked reader.
#guard match scalarProjectionFixture with
  | .ok (store, object) =>
      match scalarSetStep 0 0 .uint8 store
          [.i32 (UInt32.ofNat object.value), .i32 255] with
      | .Return [] next =>
          match readScalarUInt8Field next.host.runtime.heap object 0 0 with
          | .ok value => value == 255 && next.host.failure?.isNone
          | .error _ => false
      | _ => false
  | .error _ => false

#guard match scalarProjectionFixture with
  | .ok (store, object) =>
      match scalarSetStep 0 0 .uint16 store
          [.i32 (UInt32.ofNat object.value), .i32 65535] with
      | .Return [] next =>
          match readScalarUInt16Field next.host.runtime.heap object 0 0 with
          | .ok value => value == 65535 && next.host.failure?.isNone
          | .error _ => false
      | _ => false
  | .error _ => false

#guard match scalarProjectionFixture with
  | .ok (store, object) =>
      match scalarSetStep 0 0 .uint32 store
          [.i32 (UInt32.ofNat object.value), .i32 4294967295] with
      | .Return [] next =>
          match readScalarUInt32Field next.host.runtime.heap object 0 0 with
          | .ok value => value == 4294967295 && next.host.failure?.isNone
          | .error _ => false
      | _ => false
  | .error _ => false

#guard match scalarProjectionFixture with
  | .ok (store, object) =>
      match scalarSetStep 0 0 .uint64 store
          [.i32 (UInt32.ofNat object.value), .i64 18446744073709551615] with
      | .Return [] next =>
          match readScalarUInt64Field next.host.runtime.heap object 0 0 with
          | .ok value =>
              value == 18446744073709551615 && next.host.failure?.isNone
          | .error _ => false
      | _ => false
  | .error _ => false

-- Float32 negative zero survives setter, memory, and projection bit-exactly.
#guard match scalarProjectionFixture with
  | .ok (store, object) =>
      match scalarSetStep 0 0 .float32 store
          [.i32 (UInt32.ofNat object.value), .f32 0x80000000] with
      | .Return [] next =>
          match scalarProjStep 0 0 .float32 next
              [.i32 (UInt32.ofNat object.value)] with
          | .Return [.f32 bits] final =>
              bits == 0x80000000 && final.host.failure?.isNone
          | _ => false
      | _ => false
  | .error _ => false

-- A noncanonical Float NaN payload also crosses the concrete boundary
-- unchanged; the runtime never rounds it through a host `Float` value.
#guard match scalarProjectionFixture with
  | .ok (store, object) =>
      match scalarSetStep 0 0 .float store
          [.i32 (UInt32.ofNat object.value), .f64 0x7ff8000000000042] with
      | .Return [] next =>
          match scalarProjStep 0 0 .float next
              [.i32 (UInt32.ofNat object.value)] with
          | .Return [.f64 bits] final =>
              bits == 0x7ff8000000000042 && final.host.failure?.isNone
          | _ => false
      | _ => false
  | .error _ => false

-- Small naturals stay immediate and do not move the concrete heap frontier.
#guard match naturalLiteralStep 42 emptyHostStore [] with
  | .Return [.i32 word] store =>
      word == 85 && store.host.runtime.heap.heapCursor == heapBase &&
        store.host.failure?.isNone
  | _ => false

-- Large naturals allocate their complete little-endian limb representation.
#guard match naturalLiteralStep (UInt64.size + 5) emptyHostStore [] with
  | .Return [.i32 bits] store =>
      let word := Word32.ofUInt32 bits
      match readNatural store.host.runtime.heap word with
      | .ok value => value == UInt64.size + 5 && store.host.failure?.isNone
      | .error _ => false
  | _ => false

private def boxedScalarFixture (scalar : BoxedScalar) :
    Except ConcreteError (Wasm.Store Host × Word32) := do
  let (heap, word) ← boxScalar MemoryState.initial scalar
  let store : Wasm.Store Host := {
    emptyHostStore with
    host := { emptyHostStore.host with
      runtime := { emptyHostStore.host.runtime with heap } } }
  return (store, word)

private def boxingHostRoundtrip (scalar : BoxedScalar) : Bool :=
  match boxStep scalar.kind .tobject emptyHostStore
      [physicalOfLane scalar.lane] with
  | .Return [.i32 bits] store =>
      match unboxStep scalar.kind store [.i32 bits] with
      | .Return [physical] next =>
          physical == physicalOfLane scalar.lane && next.host.failure?.isNone
      | _ => false
  | _ => false

-- The concrete generated-call boundary accepts every supported integer lane.
-- Together these cover immediate, promoted-tag, and ordinary boxed results.
#guard boxingHostRoundtrip (.uint8 255)
#guard boxingHostRoundtrip (.uint16 65535)
#guard boxingHostRoundtrip (.uint32 4294967295)
#guard boxingHostRoundtrip (.uint64 18446744073709551615)
#guard boxingHostRoundtrip (.usize 18446744073709551615)

-- Typed unboxing preserves each supported direct scalar lane. These cases
-- jointly exercise immediate, promoted-tag, and ordinary boxed storage.
#guard match boxedScalarFixture (.uint8 255) with
  | .ok (store, word) =>
      match unboxStep .uint8 store [.i32 (UInt32.ofNat word.value)] with
      | .Return [.i32 value] next =>
          value == 255 && next.host.failure?.isNone
      | _ => false
  | .error _ => false

#guard match boxedScalarFixture (.uint16 65535) with
  | .ok (store, word) =>
      match unboxStep .uint16 store [.i32 (UInt32.ofNat word.value)] with
      | .Return [.i32 value] next =>
          value == 65535 && next.host.failure?.isNone
      | _ => false
  | .error _ => false

#guard match boxedScalarFixture (.uint32 4294967295) with
  | .ok (store, word) =>
      match unboxStep .uint32 store [.i32 (UInt32.ofNat word.value)] with
      | .Return [.i32 value] next =>
          value == 4294967295 && next.host.failure?.isNone
      | _ => false
  | .error _ => false

#guard match boxedScalarFixture (.uint64 18446744073709551615) with
  | .ok (store, word) =>
      match unboxStep .uint64 store [.i32 (UInt32.ofNat word.value)] with
      | .Return [.i64 value] next =>
          value == 18446744073709551615 && next.host.failure?.isNone
      | _ => false
  | .error _ => false

#guard match boxedScalarFixture (.usize 4294967295) with
  | .ok (store, word) =>
      match unboxStep .usize store [.i32 (UInt32.ofNat word.value)] with
      | .Return [.i32 value] next =>
          value == 4294967295 && next.host.failure?.isNone
      | _ => false
  | .error _ => false

private def emptyConstructorInfo : Lean.Compiler.LCNF.CtorInfo := {
  name := `FirTalos.Concrete.emptyConstructor
  cidx := 7
  size := 0
  usize := 0
  ssize := 0 }

-- Empty constructor allocation uses the exact tagged wasm32 representation
-- and does not allocate when the tag is immediate.
#guard match allocCtorStep emptyConstructorInfo #[] .tagged emptyHostStore [] with
  | .Return [.i32 word] store =>
      word == 15 && store.host.runtime.heap.heapCursor == heapBase &&
        store.host.failure?.isNone
  | _ => false

private def unaryConstructorInfo : Lean.Compiler.LCNF.CtorInfo := {
  name := `FirTalos.Concrete.unaryConstructor
  cidx := 8
  size := 1
  usize := 0
  ssize := 0 }

-- Nonempty constructor allocation writes the exact supplied object word into
-- its semantic slot and exposes the checked tag through the concrete decoder.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 bits] store =>
      let object := Word32.ofUInt32 bits
      match readTag store.host.runtime.heap object,
          readObjectField store.host.runtime.heap object 0 with
      | .ok tag, .ok field =>
          tag == 8 && field.value == 23 && store.host.failure?.isNone
      | _, _ => false
  | _ => false

-- Resetting an immediate returns the physical empty reuse token without
-- touching the concrete heap.
#guard match resetStep 1 emptyHostStore [.i32 23] with
  | .Return [.i32 token] store =>
      token == UInt32.ofNat Word32.zero.value &&
        store.host.runtime.heap.heapCursor == heapBase &&
        store.host.runtime.heap.memory == emptyHostStore.host.runtime.heap.memory &&
        store.host.failure?.isNone
  | _ => false

-- A unique constructor enters the reset protocol: its address becomes the
-- reuse token and the cleared ownership slot contains semantic tagged zero.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 object] store =>
      match resetStep 1 store [.i32 object] with
      | .Return [.i32 token] next =>
          match readObjectField next.host.runtime.heap
              (Word32.ofUInt32 object) 0 with
          | .ok field =>
              token == object && field == taggedZero &&
                next.host.failure?.isNone
          | .error _ => false
      | _ => false
  | _ => false

-- A nonunique constructor takes the fallback path: reset consumes one
-- reference, preserves the payload, and returns the empty reuse token.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 object] store =>
      match incrementStep 1 true store [.i32 object] with
      | .Return [] shared =>
          match resetStep 1 shared [.i32 object] with
          | .Return [.i32 token] next =>
              match next.host.runtime.heap.readLiveHeader
                    (Word32.ofUInt32 object),
                  readObjectField next.host.runtime.heap
                    (Word32.ofUInt32 object) 0 with
              | .ok header, .ok field =>
                  token == UInt32.ofNat Word32.zero.value &&
                    header.refCount == 1 && field.value == 23 &&
                    next.host.failure?.isNone
              | _, _ => false
          | _ => false
      | _ => false
  | _ => false

-- An empty reuse token allocates an empty constructor through its exact
-- tagged representation and leaves the heap frontier unchanged.
#guard match reuseStep emptyConstructorInfo false #[] .tagged emptyHostStore
    [.i32 0] with
  | .Return [.i32 word] store =>
      word == 15 && store.host.runtime.heap.heapCursor == heapBase &&
        store.host.failure?.isNone
  | _ => false

-- Fresh nonempty reuse consumes the same token zero but allocates and
-- publishes an ordinary constructor with the supplied field.
#guard match reuseStep unaryConstructorInfo false #[.tagged] .object
    emptyHostStore [.i32 0, .i32 23] with
  | .Return [.i32 object] store =>
      match readTag store.host.runtime.heap (Word32.ofUInt32 object),
          readObjectField store.host.runtime.heap (Word32.ofUInt32 object) 0 with
      | .ok tag, .ok field =>
          tag == 8 && field.value == 23 && store.host.failure?.isNone
      | _, _ => false
  | _ => false

-- A nonempty reset token rebuilds the retained cell in place, consumes the
-- reset-protocol descriptor, and publishes the requested replacement tag.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 object] store =>
      match resetStep 1 store [.i32 object] with
      | .Return [.i32 token] resetStore =>
          match reuseStep { unaryConstructorInfo with cidx := 9 } true
              #[.tagged] .object resetStore [.i32 token, .i32 47] with
          | .Return [.i32 result] next =>
              match readTag next.host.runtime.heap (Word32.ofUInt32 result),
                  readObjectField next.host.runtime.heap
                    (Word32.ofUInt32 result) 0 with
              | .ok tag, .ok field =>
                  token == object && result == object && tag == 9 &&
                    field.value == 47 && next.host.failure?.isNone
              | _, _ => false
          | _ => false
      | _ => false
  | _ => false

-- Ordinary objects update only their checked header reference count.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 object] store =>
      match incrementStep 2 true store [.i32 object] with
      | .Return [] next =>
          match next.host.runtime.heap.readLiveHeader (Word32.ofUInt32 object) with
          | .ok header =>
              header.refCount == 3 && next.host.failure?.isNone
          | .error _ => false
      | _ => false
  | _ => false

-- The concrete sharing query distinguishes a unique ordinary allocation
-- from the same allocation after one checked reference-count increment.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 object] uniqueStore =>
      match isSharedStep uniqueStore [.i32 object] with
      | .Return [.i32 unique] observedUnique =>
          match incrementStep 1 true observedUnique [.i32 object] with
          | .Return [] sharedStore =>
              match isSharedStep sharedStore [.i32 object] with
              | .Return [.i32 shared] observedShared =>
                  unique == 0 && shared == 1 &&
                    observedShared.host.failure?.isNone
              | _ => false
          | _ => false
      | _ => false
  | _ => false

-- Immediate objects are intrinsically shared and do not require a heap
-- header or semantic-handle lookup.
#guard match isSharedStep emptyHostStore [.i32 23] with
  | .Return [.i32 shared] store =>
      shared == 1 && store.host.failure?.isNone
  | _ => false

-- A tagged value promoted past wasm32's immediate range remains a checked
-- no-op even though its concrete word is a heap address.
#guard match naturalLiteralStep 2147483648 emptyHostStore [] with
  | .Return [.i32 object] store =>
      let cursor := store.host.runtime.heap.heapCursor
      match incrementStep 7 true store [.i32 object] with
      | .Return [] next =>
          match readTag next.host.runtime.heap (Word32.ofUInt32 object) with
          | .ok tag =>
              tag.toNat == 2147483648 &&
                next.host.runtime.heap.heapCursor == cursor &&
                next.host.failure?.isNone
          | .error _ => false
      | _ => false
  | _ => false

-- Promoted tags are also intrinsically shared even though their physical
-- representation occupies a checked heap allocation.
#guard match naturalLiteralStep 2147483648 emptyHostStore [] with
  | .Return [.i32 object] store =>
      match isSharedStep store [.i32 object] with
      | .Return [.i32 shared] next =>
          shared == 1 && next.host.failure?.isNone
      | _ => false
  | _ => false

-- Multi-decrement repeats the checked ordinary-header transition exactly and
-- leaves the object payload intact while the count remains positive.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 object] store =>
      match incrementStep 2 true store [.i32 object] with
      | .Return [] shared =>
          match decrementStep 2 true (some 1) shared [.i32 object] with
          | .Return [] next =>
              match next.host.runtime.heap.readLiveHeader
                    (Word32.ofUInt32 object),
                  readObjectField next.host.runtime.heap
                    (Word32.ofUInt32 object) 0 with
              | .ok header, .ok field =>
                  header.refCount == 1 && field.value == 23 &&
                    next.host.failure?.isNone
              | _, _ => false
          | _ => false
      | _ => false
  | _ => false

-- Count-one release marks the parent dead before recursively releasing its
-- owned ordinary child; both allocations end with canonical dead headers.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 child] childStore =>
      match allocCtorStep unaryConstructorInfo #[.object] .object childStore
          [.i32 child] with
      | .Return [.i32 parent] parentStore =>
          match decrementStep 1 true (some 1) parentStore [.i32 parent] with
          | .Return [] next =>
              match next.host.runtime.heap.readLiveHeader
                    (Word32.ofUInt32 child),
                  next.host.runtime.heap.readLiveHeader
                    (Word32.ofUInt32 parent) with
              | .error (.deadObject childAddress),
                  .error (.deadObject parentAddress) =>
                  childAddress == Word32.ofUInt32 child &&
                    parentAddress == Word32.ofUInt32 parent &&
                    next.host.failure?.isNone
              | _, _ => false
          | _ => false
      | _ => false
  | _ => false

-- Promoted tags share the heap-address bit pattern but retain the checked
-- decrement no-op contract and their complete tag payload.
#guard match naturalLiteralStep 2147483648 emptyHostStore [] with
  | .Return [.i32 object] store =>
      let cursor := store.host.runtime.heap.heapCursor
      match decrementStep 4 true none store [.i32 object] with
      | .Return [] next =>
          match readTag next.host.runtime.heap (Word32.ofUInt32 object) with
          | .ok tag =>
              tag.toNat == 2147483648 &&
                next.host.runtime.heap.heapCursor == cursor &&
                next.host.failure?.isNone
          | .error _ => false
      | _ => false
  | _ => false

-- Explicit deletion frees only the selected parent; unlike decrement it does
-- not recursively release the still-live owned child.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 child] childStore =>
      match allocCtorStep unaryConstructorInfo #[.object] .object childStore
          [.i32 child] with
      | .Return [.i32 parent] parentStore =>
          match deleteStep parentStore [.i32 parent] with
          | .Return [] next =>
              match next.host.runtime.heap.readLiveHeader
                    (Word32.ofUInt32 child),
                  next.host.runtime.heap.readLiveHeader
                    (Word32.ofUInt32 parent) with
              | .ok childHeader, .error (.deadObject parentAddress) =>
                  childHeader.refCount == 1 &&
                    parentAddress == Word32.ofUInt32 parent &&
                    next.host.failure?.isNone
              | _, _ => false
          | _ => false
      | _ => false
  | _ => false

-- A tag observation after explicit deletion reaches the same source-address
-- dead-object channel proved by `getTagStep_deadObject_of_refines`.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 object] store =>
      match deleteStep store [.i32 object] with
      | .Return [] deleted =>
          match getTagStep deleted [.i32 object] with
          | .Trap failed _ =>
              failed.host.failure? == some (.runtime (.source (.address
                (.deadObject (Word32.ofUInt32 object)))))
          | _ => false
      | _ => false
  | _ => false

-- Deleted constructors fault before projections or mutations can inspect
-- deliberately out-of-range coordinates; failed setters preserve all bytes.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 object] store =>
      match deleteStep store [.i32 object] with
      | .Return [] deleted =>
          let expected := some (.runtime (.source (.address
            (.deadObject (Word32.ofUInt32 object)))))
          let objectFault :=
            match objectProjStep 99 deleted [.i32 object] with
            | .Trap failed _ => failed.host.failure? == expected
            | _ => false
          let usizeFault :=
            match usizeProjStep 99 deleted [.i32 object] with
            | .Trap failed _ => failed.host.failure? == expected
            | _ => false
          let scalar8Fault :=
            match scalarProjStep 99 99 .uint8 deleted [.i32 object] with
            | .Trap failed _ => failed.host.failure? == expected
            | _ => false
          let scalar16Fault :=
            match scalarProjStep 99 99 .uint16 deleted [.i32 object] with
            | .Trap failed _ => failed.host.failure? == expected
            | _ => false
          let scalar32Fault :=
            match scalarProjStep 99 99 .uint32 deleted [.i32 object] with
            | .Trap failed _ => failed.host.failure? == expected
            | _ => false
          let scalar64Fault :=
            match scalarProjStep 99 99 .uint64 deleted [.i32 object] with
            | .Trap failed _ => failed.host.failure? == expected
            | _ => false
          let objectSetFault :=
            match objectSetStep 99 .object deleted [.i32 object, .i32 23] with
            | .Trap failed _ => failed.host.failure? == expected &&
                failed.host.runtime.heap.memory == deleted.host.runtime.heap.memory
            | _ => false
          let usizeSetFault :=
            match usizeSetStep 99 deleted [.i32 object, .i32 77] with
            | .Trap failed _ => failed.host.failure? == expected &&
                failed.host.runtime.heap.memory == deleted.host.runtime.heap.memory
            | _ => false
          let tagSetFault :=
            match setTagStep 7 deleted [.i32 object] with
            | .Trap failed _ => failed.host.failure? == expected &&
                failed.host.runtime.heap.memory == deleted.host.runtime.heap.memory
            | _ => false
          let scalar8SetFault :=
            match scalarSetStep 99 99 .uint8 deleted
                [.i32 object, .i32 255] with
            | .Trap failed _ => failed.host.failure? == expected &&
                failed.host.runtime.heap.memory == deleted.host.runtime.heap.memory
            | _ => false
          let scalar16SetFault :=
            match scalarSetStep 99 99 .uint16 deleted
                [.i32 object, .i32 65535] with
            | .Trap failed _ => failed.host.failure? == expected &&
                failed.host.runtime.heap.memory == deleted.host.runtime.heap.memory
            | _ => false
          let scalar32SetFault :=
            match scalarSetStep 99 99 .uint32 deleted
                [.i32 object, .i32 4294967295] with
            | .Trap failed _ => failed.host.failure? == expected &&
                failed.host.runtime.heap.memory == deleted.host.runtime.heap.memory
            | _ => false
          let scalar64SetFault :=
            match scalarSetStep 99 99 .uint64 deleted
                [.i32 object, .i64 18446744073709551615] with
            | .Trap failed _ => failed.host.failure? == expected &&
                failed.host.runtime.heap.memory == deleted.host.runtime.heap.memory
            | _ => false
          let incrementFault :=
            match incrementStep 7 false deleted [.i32 object] with
            | .Trap failed _ => failed.host.failure? == expected &&
                failed.host.runtime.heap.memory == deleted.host.runtime.heap.memory
            | _ => false
          let decrementFault :=
            match decrementStep 2 true none deleted [.i32 object] with
            | .Trap failed _ => failed.host.failure? == expected &&
                failed.host.runtime.heap.memory == deleted.host.runtime.heap.memory
            | _ => false
          let deleteFault :=
            match deleteStep deleted [.i32 object] with
            | .Trap failed _ => failed.host.failure? == expected &&
                failed.host.runtime.heap.memory == deleted.host.runtime.heap.memory
            | _ => false
          objectFault && usizeFault && scalar8Fault && scalar16Fault &&
            scalar32Fault && scalar64Fault && objectSetFault && usizeSetFault &&
            tagSetFault && scalar8SetFault && scalar16SetFault &&
            scalar32SetFault && scalar64SetFault && incrementFault &&
            decrementFault && deleteFault
      | _ => false
  | _ => false

-- The shared erased failed-reset encoding is an operation-specific delete
-- no-op; physical zero does not become an ordinary object address.
#guard match deleteStep emptyHostStore [.i32 0] with
  | .Return [] next =>
      next.host.runtime.heap.heapCursor ==
          emptyHostStore.host.runtime.heap.heapCursor &&
        next.host.runtime.heap.memory == emptyHostStore.host.runtime.heap.memory &&
        next.host.failure?.isNone
  | _ => false

-- Constructor-tag mutation rewrites only the checked header: the new tag is
-- visible while the existing object payload remains byte-for-byte decodable.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 object] store =>
      match setTagStep 19 store [.i32 object] with
      | .Return [] next =>
          match readTag next.host.runtime.heap (Word32.ofUInt32 object),
              readObjectField next.host.runtime.heap (Word32.ofUInt32 object) 0 with
          | .ok tag, .ok field =>
              tag == 19 && field.value == 23 && next.host.failure?.isNone
          | _, _ => false
      | _ => false
  | _ => false

-- Object-slot mutation preserves constructor metadata while replacing the
-- exact wasm32 field lane selected by the generated import.
#guard match allocCtorStep unaryConstructorInfo #[.tagged] .object emptyHostStore
    [.i32 23] with
  | .Return [.i32 object] store =>
      match objectSetStep 0 .tagged store [.i32 object, .i32 47] with
      | .Return [] next =>
          match readTag next.host.runtime.heap (Word32.ofUInt32 object),
              readObjectField next.host.runtime.heap (Word32.ofUInt32 object) 0 with
          | .ok tag, .ok field =>
              tag == 8 && field.value == 47 && next.host.failure?.isNone
          | _, _ => false
      | _ => false
  | _ => false

private def cacheDeclaration : Lean.Name := `FirTalos.Concrete.cachedValue

private def cacheStore : Wasm.Store Host := {
  emptyHostStore with
  host := { emptyHostStore.host with
    runtime := { emptyHostStore.host.runtime with
      globals := ConcreteGlobals.declare [(cacheDeclaration, .uint64)] } } }

-- Cache writes preserve the full i64 lane and return it unchanged for the
-- generated Wasm value-global update.
#guard match cacheSetStep cacheDeclaration .uint64 cacheStore
    [.i64 18446744073709551615] with
  | .Return [.i64 returned] store =>
      match store.host.runtime.readGlobal cacheDeclaration .uint64 with
      | .ok (.word64 cached) =>
          returned == 18446744073709551615 && cached == returned &&
            store.host.failure?.isNone
      | _ => false
  | _ => false

private def persistentCacheFixture :
    Except ConcreteError (Wasm.Store Host × Word32 × Word32) := do
  let immediate := Word32.encodeImmediate 11 (by decide)
  let (innerHeap, inner) ← allocateConstructor MemoryState.initial
    unaryConstructorInfo #[immediate]
  let (heap, outer) ← allocateConstructor innerHeap unaryConstructorInfo #[inner]
  let store : Wasm.Store Host := {
    emptyHostStore with
    host := { emptyHostStore.host with
      runtime := { emptyHostStore.host.runtime with
        heap
        globals := ConcreteGlobals.declare [(cacheDeclaration, .object)] } } }
  return (store, outer, inner)

-- Lean's cache transition marks the complete reachable object graph before
-- publishing the root. Both constructor headers become persistent with a
-- zero reference count, while the exact object word is retained globally.
#guard match persistentCacheFixture with
  | .ok (store, outer, inner) =>
      match cacheSetStep cacheDeclaration .object store
          [.i32 (UInt32.ofNat outer.value)] with
      | .Return [.i32 returned] next =>
          match next.host.runtime.heap.readLiveHeader outer,
              next.host.runtime.heap.readLiveHeader inner,
              next.host.runtime.readGlobal cacheDeclaration .object with
          | .ok outerHeader, .ok innerHeader, .ok (.word32 cached) =>
              returned == UInt32.ofNat outer.value && cached == outer &&
                outerHeader.persistent && innerHeader.persistent &&
                outerHeader.refCount == 0 && innerHeader.refCount == 0 &&
                next.host.failure?.isNone
          | _, _, _ => false
      | _ => false
  | .error _ => false

private def closureTarget : Lean.Name := `FirTalos.Concrete.closureTarget

private def closureStore : Wasm.Store Host := {
  emptyHostStore with
  host := { emptyHostStore.host with
    closureDispatch := #[closureTarget]
    closureDescriptors := #[#[.uint64]] } }

-- Partial application stores the exact typed capture and returns a concrete
-- heap address; no semantic closure or handle table participates at runtime.
#guard match partialApplyStep closureTarget 2 1 #[.uint64] .object closureStore
    [.i64 18446744073709551615] with
  | .Return [.i32 bits] store =>
      let object := Word32.ofUInt32 bits
      match projectClosureCapture store.host.runtime.heap
          store.host.closureDispatch store.host.closureDescriptors object
          closureTarget 2 1 0 .uint64 with
      | .ok (.word64 captured) =>
          captured == 18446744073709551615 && store.host.failure?.isNone
      | _ => false
  | _ => false

-- The generated trampoline's concrete metadata test takes closure ownership
-- and records the typed capture snapshot. Projection consumes the successful
-- matcher's returned store, even after exclusive application releases the
-- closure header, without consulting semantic handles.
#guard match partialApplyStep closureTarget 2 1 #[.uint64] .object closureStore
    [.i64 18446744073709551615] with
  | .Return [.i32 object] store =>
      match closureMatchesStep closureTarget 2 1 store [.i32 object] with
      | .Return [.i32 matched] matchedStore =>
          match closureMatchesStep `FirTalos.Concrete.otherTarget 2 1 store
                [.i32 object],
              closureProjStep closureTarget 2 1 0 .uint64 matchedStore
                [.i32 object] with
          | .Return [.i32 mismatch] mismatchedStore,
              .Return [.i64 captured] projectedStore =>
              matched == 1 && mismatch == 0 &&
                captured == 18446744073709551615 &&
                matchedStore.host.failure?.isNone &&
                mismatchedStore.host.failure?.isNone &&
                projectedStore.host.failure?.isNone
          | _, _ => false
      | _ => false
  | _ => false

private def refiningClosureStore : Wasm.Store Host := {
  emptyHostStore with
  host := { emptyHostStore.host with
    closureDispatch := #[closureTarget]
    closureDescriptors := #[#[.tagged]] } }

-- A closure retains the captured argument's precise descriptor kind, while
-- generated callee entry projects at the wider parameter kind. The concrete
-- host accepts exactly the compiler's `tagged ≤ tobject` refinement and
-- preserves the physical wasm32 word.
#guard match partialApplyStep closureTarget 2 1 #[.tagged] .object
    refiningClosureStore [.i32 3] with
  | .Return [.i32 object] store =>
      match closureMatchesStep closureTarget 2 1 store [.i32 object] with
      | .Return [.i32 matched] matchedStore =>
          match closureProjStep closureTarget 2 1 0 .tobject matchedStore
              [.i32 object] with
          | .Return [.i32 captured] projectedStore =>
              matched == 1 && captured == 3 &&
                projectedStore.host.failure?.isNone
          | _ => false
      | _ => false
  | _ => false

/-! ## Executable Talos Wasm Tests for Resident Sticky RC Helpers -/

private def stickyObjParam : Lean.FVarId := ⟨`stickyObj⟩

private def stickyResidentSourceModule : Fir.Wasm.Module :=
  let ops : Array Fir.Wasm.RuntimeOp := #[
    .inc 1 true,
    .inc 3 false,
    .inc (2 ^ 31 - 1) true,
    .inc (2 ^ 31) true,
    .inc (2 ^ 32) false,
    .dec 1 true none,
    .isShared,
    .closureMatches closureTarget 2 1]
  let mkVoidCall (name : Lean.Name) (op : Fir.Wasm.RuntimeOp) : Fir.Wasm.Function := {
    name
    params := #[(stickyObjParam, .tobject)]
    results := #[]
    locals := #[]
    body := [.localGet stickyObjParam, .call (.runtime op), .ret] }
  let mkU8Call (name : Lean.Name) (op : Fir.Wasm.RuntimeOp) : Fir.Wasm.Function := {
    name
    params := #[(stickyObjParam, .tobject)]
    results := #[.uint8]
    locals := #[]
    body := [.localGet stickyObjParam, .call (.runtime op), .ret] }
  let mkU32Call (name : Lean.Name) (op : Fir.Wasm.RuntimeOp) : Fir.Wasm.Function := {
    name
    params := #[(stickyObjParam, .tobject)]
    results := #[.uint32]
    locals := #[]
    body := [.localGet stickyObjParam, .call (.runtime op), .ret] }
  let fns : Array Fir.Wasm.Function := #[
    mkVoidCall `sticky_inc_1 (.inc 1 true),
    mkVoidCall `sticky_inc_3 (.inc 3 false),
    mkVoidCall `sticky_inc_thresh (.inc (2 ^ 31 - 1) true),
    mkVoidCall `sticky_inc_2p31 (.inc (2 ^ 31) true),
    mkVoidCall `sticky_inc_2p32 (.inc (2 ^ 32) false),
    mkVoidCall `sticky_dec_1 (.dec 1 true none),
    mkU8Call `sticky_is_shared .isShared,
    mkU32Call `sticky_closure_match (.closureMatches closureTarget 2 1)]
  { imports := ops.mapIdx Fir.Wasm.runtimeImport
    functions := fns
    exports := fns.map (·.name)
    initializers := #[]
    runtimeOperations := ops
    closureDispatch := #[closureTarget]
    closureDescriptors := #[#[.object]]
    globals := #[
      { kind := .tobject, init := .i32 0 },
      { kind := .uint32, init := .i32 0 }]
    memory := some Fir.Wasm.Emit.ResidentRuntime.residentMemory }

private def stickyResidentWasmModule? : Option Wasm.Module := do
  let m1 ← (Fir.Wasm.Emit.ResidentRuntime.internalizeIsShared
    stickyResidentSourceModule).toOption
  let m2 ← (Fir.Wasm.Emit.ResidentRuntime.internalizeClosureMatches m1).toOption
  let m3 ← (Fir.Wasm.Emit.ResidentReferenceCount.internalizeIncrements m2).toOption
  let m4 ← (Fir.Wasm.Emit.ResidentRelease.internalizeReleases m3).toOption
  let adapted ← (FirTalos.adapt m4).toOption
  return adapted.wasmModule

private def writeTestHeader (mem : Wasm.Mem) (addr kind flags rc allocBytes
    aux0 aux1 aux2 aux3 : UInt32) : Wasm.Mem :=
  let mem := mem.write32 (addr + UInt32.ofNat headerKindOffset) kind
  let mem := mem.write32 (addr + UInt32.ofNat headerFlagsOffset) flags
  let mem := mem.write32 (addr + UInt32.ofNat headerRefCountOffset) rc
  let mem := mem.write32 (addr + UInt32.ofNat headerAllocationBytesOffset) allocBytes
  let mem := mem.write32 (addr + UInt32.ofNat headerAux0Offset) aux0
  let mem := mem.write32 (addr + UInt32.ofNat headerAux1Offset) aux1
  let mem := mem.write32 (addr + UInt32.ofNat headerAux2Offset) aux2
  mem.write32 (addr + UInt32.ofNat headerAux3Offset) aux3

private def runResidentExport (mod : Wasm.Module) (name : String)
    (store : Wasm.Store Unit) (args : List Wasm.Value) : Wasm.Result Unit :=
  match mod.findExport name with
  | some idx => Wasm.run 200 mod idx store args { funcs := [] }
  | none => .Trap store "missing export"

-- Verify ResidentReferenceCount + ResidentRelease + ResidentRuntime (isShared)
-- directly in Talos starting from rc = 2^31 - 1:
--   inc 1 -> 0x80000000 (frozen, no trap)
--   inc 1 again -> stays 0x80000000
--   inc 3 / inc 2^31 / inc 2^32 from frozen -> stays 0x80000000
--   dec 1 from 0x80000000 -> stays 0x80000000 (no-op, stays live)
--   dec 1 from 0xffffffff -> stays 0xffffffff (no-op, stays live)
--   isShared on 0x7fffffff -> 1, on 0x80000000 -> 1, on 1 -> 0
#guard match stickyResidentWasmModule? with
  | none => false
  | some mod =>
      let addr : UInt32 := 1024
      let mem0 := writeTestHeader (Wasm.Mem.mk 1 (fun _ => 0)) addr
        ObjectKind.boxed.code liveFlag stickyRefCountThresholdU32 40 3 4 0 0
      let store0 : Wasm.Store Unit := {
        mem := mem0,
        globals := { globals := List.replicate mod.globals.length (Wasm.Value.i32 0) },
        host := () }
      match runResidentExport mod "sticky_is_shared" store0 [.i32 addr],
          runResidentExport mod "sticky_inc_1" store0 [.i32 addr] with
      | .Success [.i32 sharedBefore] _, .Success [] store1 =>
          let rc1 := store1.mem.read32 (addr + UInt32.ofNat headerRefCountOffset)
          match runResidentExport mod "sticky_is_shared" store1 [.i32 addr],
              runResidentExport mod "sticky_inc_1" store1 [.i32 addr],
              runResidentExport mod "sticky_inc_2p32" store1 [.i32 addr],
              runResidentExport mod "sticky_dec_1" store1 [.i32 addr] with
          | .Success [.i32 sharedFrozen] _,
            .Success [] storeIncAgain,
            .Success [] storeIncHuge,
            .Success [] storeDec =>
              let rcAgain := storeIncAgain.mem.read32 (addr + UInt32.ofNat headerRefCountOffset)
              let rcHuge := storeIncHuge.mem.read32 (addr + UInt32.ofNat headerRefCountOffset)
              let rcDec := storeDec.mem.read32 (addr + UInt32.ofNat headerRefCountOffset)
              let flagsDec := storeDec.mem.read32 (addr + UInt32.ofNat headerFlagsOffset)
              -- Also test dec on non-canonical frozen word 0xffffffff
              let memMax := writeTestHeader (Wasm.Mem.mk 1 (fun _ => 0)) addr
                ObjectKind.boxed.code liveFlag 0xffffffff 40 3 4 0 0
              let storeMax : Wasm.Store Unit := { store0 with mem := memMax }
              match runResidentExport mod "sticky_dec_1" storeMax [.i32 addr] with
              | .Success [] storeMaxDec =>
                  sharedBefore == 1 &&
                  rc1 == frozenRefCount &&
                  sharedFrozen == 1 &&
                  rcAgain == frozenRefCount &&
                  rcHuge == frozenRefCount &&
                  rcDec == frozenRefCount &&
                  flagsDec == liveFlag &&
                  storeMaxDec.mem.read32 (addr + UInt32.ofNat headerRefCountOffset) == 0xffffffff
              | _ => false
          | _, _, _, _ => false
      | _, _ => false

-- Verify bulk increments in Talos Wasm from rc = 1 and rc = 2^31 - 1:
--   rc = 2^31 - 1, inc 3 -> 0x80000000
--   rc = 1, inc (2^31 - 1) -> 0x80000000
--   rc = 1, inc (2^31) -> 0x80000000
--   rc = 1, inc (2^32) -> 0x80000000
--   rc = 1, isShared -> 0
#guard match stickyResidentWasmModule? with
  | none => false
  | some mod =>
      let addr : UInt32 := 1024
      let baseGlobals : Wasm.Globals :=
        { globals := List.replicate mod.globals.length (Wasm.Value.i32 0) }
      let memThresh := writeTestHeader (Wasm.Mem.mk 1 (fun _ => 0)) addr
        ObjectKind.boxed.code liveFlag stickyRefCountThresholdU32 40 3 4 0 0
      let memOne := writeTestHeader (Wasm.Mem.mk 1 (fun _ => 0)) addr
        ObjectKind.boxed.code liveFlag 1 40 3 4 0 0
      let sThresh : Wasm.Store Unit := { mem := memThresh, globals := baseGlobals, host := () }
      let sOne : Wasm.Store Unit := { mem := memOne, globals := baseGlobals, host := () }
      match runResidentExport mod "sticky_is_shared" sOne [.i32 addr],
          runResidentExport mod "sticky_inc_3" sThresh [.i32 addr],
          runResidentExport mod "sticky_inc_thresh" sOne [.i32 addr],
          runResidentExport mod "sticky_inc_2p31" sOne [.i32 addr],
          runResidentExport mod "sticky_inc_2p32" sOne [.i32 addr] with
      | .Success [.i32 sharedOne] _,
        .Success [] sBulk1,
        .Success [] sBulk2,
        .Success [] sBulk3,
        .Success [] sBulk4 =>
          sharedOne == 0 &&
          sBulk1.mem.read32 (addr + UInt32.ofNat headerRefCountOffset) == frozenRefCount &&
          sBulk2.mem.read32 (addr + UInt32.ofNat headerRefCountOffset) == frozenRefCount &&
          sBulk3.mem.read32 (addr + UInt32.ofNat headerRefCountOffset) == frozenRefCount &&
          sBulk4.mem.read32 (addr + UInt32.ofNat headerRefCountOffset) == frozenRefCount
      | _, _, _, _, _ => false

-- Verify ResidentRuntime closure application (beginClosureApplication) in Talos:
-- applying a frozen closure (rc = 0x80000000) with one owned heap capture (rc = 1)
-- keeps the closure frozen at 0x80000000 and increments the capture to rc = 2.
#guard match stickyResidentWasmModule? with
  | none => false
  | some mod =>
      let closureAddr : UInt32 := 1024
      let childAddr : UInt32 := 1120
      let mem0 := writeTestHeader (Wasm.Mem.mk 1 (fun _ => 0)) closureAddr
        ObjectKind.closure.code liveFlag frozenRefCount 40 0 2 1 0
      let mem1 := mem0.write32 (closureAddr + UInt32.ofNat headerBytes) childAddr
      let mem2 := writeTestHeader mem1 childAddr
        ObjectKind.boxed.code liveFlag 1 40 3 4 0 0
      let store0 : Wasm.Store Unit := {
        mem := mem2,
        globals := { globals := List.replicate mod.globals.length (Wasm.Value.i32 0) },
        host := () }
      match runResidentExport mod "sticky_closure_match" store0 [.i32 closureAddr] with
      | .Success [.i32 matched] store1 =>
          matched == 1 &&
          store1.mem.read32 (closureAddr + UInt32.ofNat headerRefCountOffset) == frozenRefCount &&
          store1.mem.read32 (childAddr + UInt32.ofNat headerRefCountOffset) == 2
      | _ => false

-- Verify ResidentByteArray.releaseConsumedFunction in Talos:
-- a frozen ByteArray (rc = 0x80000000) is neither decremented nor freed.
private def stickyByteArrayReleaseWasm? : Option Wasm.Module := do
  let recycleStub : Fir.Wasm.Function := {
    name := Fir.Wasm.Emit.ResidentAllocator.recycleName
    params := #[(stickyObjParam, .uint32)]
    results := #[]
    locals := #[]
    body := [.unreachable] }
  let mod : Fir.Wasm.Module := {
    imports := #[]
    functions := #[
      recycleStub,
      Fir.Wasm.Emit.ResidentByteArray.expectedAllocationFunction,
      Fir.Wasm.Emit.ResidentByteArray.validateFunction,
      Fir.Wasm.Emit.ResidentByteArray.releaseConsumedFunction]
    exports := #[Fir.Wasm.Emit.ResidentByteArray.releaseConsumedName]
    initializers := #[]
    runtimeOperations := #[]
    memory := some Fir.Wasm.Emit.ResidentRuntime.residentMemory }
  let adapted ← (FirTalos.adapt mod).toOption
  return adapted.wasmModule

#guard match stickyByteArrayReleaseWasm? with
  | none => false
  | some mod =>
      let addr : UInt32 := 1024
      let mem0 := writeTestHeader (Wasm.Mem.mk 1 (fun _ => 0)) addr
        ObjectKind.byteArray.code liveFlag frozenRefCount 40
        Fir.Wasm.Emit.ResidentByteArray.byteArrayMarker 4 8 0
      let store0 : Wasm.Store Unit := {
        mem := mem0, globals := { globals := [] }, host := () }
      match runResidentExport mod
          Fir.Wasm.Emit.ResidentByteArray.releaseConsumedName.toString
          store0 [.i32 addr] with
      | .Success [] store1 =>
          store1.mem.read32 (addr + UInt32.ofNat headerRefCountOffset) == frozenRefCount &&
          store1.mem.read32 (addr + UInt32.ofNat headerFlagsOffset) == liveFlag &&
          store1.mem.read32 (addr + UInt32.ofNat headerKindOffset) == ObjectKind.byteArray.code
      | _ => false

end FirTalos.Concrete

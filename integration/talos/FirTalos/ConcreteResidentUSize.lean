import Fir.Wasm.Emit.ResidentUSize
import FirTalos.ConcreteResidentNat
import FirTalos.ConcreteResidentPrimitives

namespace FirTalos.Concrete

open Fir.Wasm.Concrete

/-!
# Resident Nat-to-USize refinement

This module verifies the optimized `USize.ofNat` and `USize.ofNatLT`
helpers on pure wasm32 (`USize` = `i32`). Their shared dispatcher decodes
canonical tagged naturals directly; all other representations retain the
checked arbitrary-precision path. Both arms use typed `i64`/`i32` round-trip
casts without touching locals or memory.
-/

namespace ResidentUSize

/-- The two public helpers share one body but differ in their erased source
argument. -/
inductive NatConversionKind where
  | plain
  | withProof
  deriving DecidableEq

def conversionFunction : NatConversionKind → Fir.Wasm.Function
  | .plain => Fir.Wasm.Emit.ResidentUSize.ofNatFunction
  | .withProof => Fir.Wasm.Emit.ResidentUSize.ofNatLTFunction

/-- W6 spelling of W7's direct canonical-tag decode. -/
def immediateSource (value : Lean.FVarId) :
    List Fir.Wasm.Instruction := [
  .localGet value,
  .i32Const .uint32 1,
  .i32ShrU,
  .i64ExtendI32U .uint64,
  .i32WrapI64 .usize,
  .ret]

/-- The checked path deliberately validates before reading limb zero.  This
ordering is part of the failure contract for malformed representations. -/
def checkedSource (value : Lean.FVarId) :
    List Fir.Wasm.Instruction := [
  .localGet value,
  .call (.declaration
    Fir.Wasm.Emit.ResidentBigNumeric.validateNaturalName),
  .localGet value,
  .i32Const .uint32 0,
  .call (.declaration Fir.Wasm.Emit.ResidentBigNumeric.naturalLowName),
  .i64ExtendI32U .uint64,
  .i32WrapI64 .usize,
  .ret]

def immediateProgram (value : Nat) : Wasm.Program :=
  [.localGet value, .const 1, .shrU] ++
    ResidentPrimitives.unsignedI32RoundTrip ++ [.ret]

def checkedProgram (validate low value : Nat) : Wasm.Program := [
  .localGet value,
  .call validate,
  .localGet value,
  .const 0,
  .call low] ++ ResidentPrimitives.unsignedI32RoundTrip ++ [.ret]

/-- Target body skeleton. `fallback` is the exact adapted checked
arbitrary-precision arm; keeping it opaque makes the immediate theorem
independent of its implementation while preserving it byte for byte. -/
def conversionProgram (fallback : Wasm.Program) : Wasm.Program := [
  .localGet 0,
  .const 1,
  .and,
  .iff 0 0 (immediateProgram 0) fallback]

/-- The public emitter bodies expose the direct-return immediate arm and keep
the checked fallback opaque. -/
theorem conversionFunction_shape (kind : NatConversionKind) :
    ∃ fallback,
      (conversionFunction kind).body = [
        .localGet (conversionFunction kind).params[0]!.1,
        .i32Const .uint32 1,
        .i32And,
        .ifElse
          (immediateSource (conversionFunction kind).params[0]!.1)
          fallback] := by
  cases kind <;> refine ⟨_, rfl⟩

/-- Exact public shape, including the validation and generic low-limb accessor
calls used by the non-immediate arm. -/
theorem conversionFunction_shape_exact (kind : NatConversionKind) :
    (conversionFunction kind).body = [
      .localGet (conversionFunction kind).params[0]!.1,
      .i32Const .uint32 1,
      .i32And,
      .ifElse
        (immediateSource (conversionFunction kind).params[0]!.1)
        (checkedSource (conversionFunction kind).params[0]!.1)] := by
  cases kind <;> rfl

theorem conversionFunction_locals_size (kind : NatConversionKind) :
    (conversionFunction kind).locals.size = 0 := by
  cases kind <;> rfl

/-- The adapter preserves the direct tagged decode exactly. -/
theorem instructions_immediateSource
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {value : Lean.FVarId}
    {valueIndex : Nat}
    (valueFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList) value =
        some valueIndex) :
    FirTalos.instructions sourceModule sourceFunction labels
      (immediateSource value) = .ok (immediateProgram valueIndex) := by
  simp [immediateSource, immediateProgram,
    ResidentPrimitives.unsignedI32RoundTrip, FirTalos.instructions,
    FirTalos.instruction, valueFound, Bind.bind, Except.bind,
    pure, Except.pure]

/-- Exact adaptation of the checked arm.  The resolved indices are explicit so
later execution proofs can attach stable contracts to precisely the functions
installed by the linker. -/
theorem instructions_checkedSource
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {value : Lean.FVarId}
    {valueIndex validateIndex lowIndex : Nat}
    (valueFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList) value =
        some valueIndex)
    (validateFound : FirTalos.callIndex? sourceModule (.declaration
      Fir.Wasm.Emit.ResidentBigNumeric.validateNaturalName) =
        some validateIndex)
    (lowFound : FirTalos.callIndex? sourceModule (.declaration
      Fir.Wasm.Emit.ResidentBigNumeric.naturalLowName) = some lowIndex) :
    FirTalos.instructions sourceModule sourceFunction labels
      (checkedSource value) =
        .ok (checkedProgram validateIndex lowIndex valueIndex) := by
  simp [checkedSource, checkedProgram,
    ResidentPrimitives.unsignedI32RoundTrip, FirTalos.instructions,
    FirTalos.instruction, valueFound, validateFound, lowFound,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Adapting either complete helper preserves the optimized skeleton and the
entire checked fallback. -/
theorem instructions_conversionFunctionBody_of_shape
    {sourceModule : Fir.Wasm.Module} {kind : NatConversionKind}
    {sourceFallback : List Fir.Wasm.Instruction}
    {targetFallback : Wasm.Program}
    (shape :
      (conversionFunction kind).body = [
        .localGet (conversionFunction kind).params[0]!.1,
        .i32Const .uint32 1,
        .i32And,
        .ifElse
          (immediateSource (conversionFunction kind).params[0]!.1)
          sourceFallback])
    (fallbackAdapted : FirTalos.instructions sourceModule
      (conversionFunction kind) [none] sourceFallback = .ok targetFallback) :
    FirTalos.instructions sourceModule (conversionFunction kind) []
      (conversionFunction kind).body =
        .ok (conversionProgram targetFallback) := by
  rw [shape]
  have valueFound : FirTalos.findFVar?
      ((conversionFunction kind).params.toList ++
        (conversionFunction kind).locals.toList)
      (conversionFunction kind).params[0]!.1 = some 0 := by
    cases kind <;> decide
  have immediateAdapted := instructions_immediateSource
    (sourceModule := sourceModule) (labels := [none]) valueFound
  cases kind <;>
    simp [conversionProgram, FirTalos.instructions, FirTalos.instruction,
      valueFound, immediateAdapted, fallbackAdapted, Bind.bind,
      Except.bind, pure, Except.pure]

theorem adaptedConversionFunction_body_of_shape
    {sourceModule : Fir.Wasm.Module} {targetFunction : Wasm.Function}
    {kind : NatConversionKind} {sourceFallback : List Fir.Wasm.Instruction}
    {targetFallback : Wasm.Program}
    (adapted : FirTalos.function sourceModule (conversionFunction kind) =
      .ok targetFunction)
    (shape :
      (conversionFunction kind).body = [
        .localGet (conversionFunction kind).params[0]!.1,
        .i32Const .uint32 1,
        .i32And,
        .ifElse
          (immediateSource (conversionFunction kind).params[0]!.1)
          sourceFallback])
    (fallbackAdapted : FirTalos.instructions sourceModule
      (conversionFunction kind) [none] sourceFallback = .ok targetFallback) :
    targetFunction.body = conversionProgram targetFallback ++
      FirTalos.functionTerminal sourceModule (conversionFunction kind) := by
  exact ResidentNat.adaptedFunction_body_of_exact adapted
    (instructions_conversionFunctionBody_of_shape shape fallbackAdapted)

/-- Decoding an immediate payload recovers the exact `UInt32` word. -/
theorem immediateRaw_eq_payload (payload : UInt32)
    (fits : payload.toNat ≤ maxImmediatePayload) :
    UInt32.ofNat (Word32.encodeImmediate payload.toNat fits).value >>> 1 =
      payload := by
  rw [Word32.encodeImmediate_shr_one]
  exact UInt32.ofNat_toNat

/-- Stable proof boundary for the checked natural accessors on wasm32.
Validation must terminate first without changing the store.  The zero-index
low-limb accessor then exposes the natural modulo `2^32`, expressed by
`UInt32.ofNat`.  Implementations may use a promoted tag or any number of heap
limbs; clients do not depend on that layout choice. -/
structure CheckedNaturalCalls {host : Type}
    (env : Wasm.HostEnv host) (module : Wasm.Module)
    (validateIndex lowIndex : Nat) (store : Wasm.Store host)
    (word : UInt32) (natural : Nat) (lowWord : UInt32) : Prop where
  validate : ∀ tail,
    Wasm.TerminatesWith env module validateIndex store
      (.i32 word :: tail)
      (fun final values => final = store ∧ values = tail)
  low : ∀ tail,
    Wasm.TerminatesWith env module lowIndex store
      ([.i32 0, .i32 word] ++ tail)
      (fun final values => final = store ∧ values = .i32 lowWord :: tail)
  modulo : lowWord = UInt32.ofNat natural

/-- The checked sequence composes the validator and low-limb accessor into one
exact low-32 result and returns without touching locals or memory. -/
theorem wp_checkedProgram
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {locals : Wasm.Locals}
    {validateIndex lowIndex valueIndex : Nat}
    {word lowWord : UInt32} {natural : Nat}
    {tail : List Wasm.Value}
    (calls : CheckedNaturalCalls env module validateIndex lowIndex
      store word natural lowWord)
    (valueLocal : locals.get valueIndex = some (.i32 word))
    (returned : Q (.Return store (.i32 (UInt32.ofNat natural) :: tail))) :
    Wasm.wp module
      (checkedProgram validateIndex lowIndex valueIndex)
      Q store { locals with values := tail } env := by
  have valueLocalWith (values : List Wasm.Value) :
      ({ locals with values := values } : Wasm.Locals).get valueIndex =
        some (.i32 word) := by
    simpa using valueLocal
  unfold checkedProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    valueLocalWith]
  apply Wasm.wp_call_tw (calls.validate tail)
  intro final values validated
  rcases validated with ⟨rfl, valuesEq⟩
  rw [valuesEq]
  simp only [Wasm.wp_localGet_cons, valueLocalWith, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw (calls.low tail)
  intro final values lowRead
  rcases lowRead with ⟨rfl, valuesEq⟩
  rw [valuesEq]
  apply ResidentPrimitives.wp_unsignedI32RoundTrip
  rw [calls.modulo]
  simpa only [Wasm.wp_ret_cons] using returned

/-- The optimized arm decodes one canonical immediate word and returns the
exact `UInt32` payload directly.  Its postcondition contains the original
store and locals, making the absence of memory, allocation, ownership, and
scratch-local effects explicit. -/
theorem wp_immediateProgram
    {module : Wasm.Module} {env : Wasm.HostEnv α}
    {Q : Wasm.Assertion α} {store : Wasm.Store α}
    {locals : Wasm.Locals} {valueIndex : Nat}
    {payload : UInt32} {tail : List Wasm.Value}
    (fits : payload.toNat ≤ maxImmediatePayload)
    (valueLocal : locals.get valueIndex = some (.i32 (UInt32.ofNat
      (Word32.encodeImmediate payload.toNat fits).value)))
    (returned : Q (.Return store (.i32 payload :: tail))) :
    Wasm.wp module (immediateProgram valueIndex) Q store
      { locals with values := tail } env := by
  have valueLocal' :
      ({ locals with values := tail } : Wasm.Locals).get valueIndex =
        some (.i32 (UInt32.ofNat
          (Word32.encodeImmediate payload.toNat fits).value)) := by
    simpa using valueLocal
  unfold immediateProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    valueLocal', Wasm.wp_const_cons, Wasm.wp_shrU_cons]
  have shiftOne : (1 % 32 : UInt32) = 1 := by decide
  rw [shiftOne, immediateRaw_eq_payload payload fits]
  apply ResidentPrimitives.wp_unsignedI32RoundTrip
  simpa only [Wasm.wp_ret_cons] using returned

/-- The immediate dispatcher of either conversion helper returns the exact
USize word and leaves the checked fallback unreachable. -/
theorem wp_conversionProgramImmediate
    {module : Wasm.Module} {env : Wasm.HostEnv α}
    {Q : Wasm.Assertion α} {store : Wasm.Store α}
    {locals : Wasm.Locals}
    {payload : UInt32}
    {tail : List Wasm.Value} {fallback rest : Wasm.Program}
    (fits : payload.toNat ≤ maxImmediatePayload)
    (valueLocal : locals.get 0 = some (.i32 (UInt32.ofNat
      (Word32.encodeImmediate payload.toNat fits).value)))
    (returned : Q (.Return store (.i32 payload :: tail))) :
    Wasm.wp module (conversionProgram fallback ++ rest) Q store
      { locals with values := tail } env := by
  have valueLocal' :
      ({ locals with values := tail } : Wasm.Locals).get 0 =
        some (.i32 (UInt32.ofNat
          (Word32.encodeImmediate payload.toNat fits).value)) := by
    simpa using valueLocal
  have selected :
      1 &&& UInt32.ofNat
        (Word32.encodeImmediate payload.toNat fits).value = 1 := by
    rw [UInt32.and_comm (1 : UInt32)]
    apply UInt32.toNat_inj.mp
    simp [Word32.encodeImmediate]
  unfold conversionProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    valueLocal', Wasm.wp_const_cons, Wasm.wp_and_cons, selected]
  apply Wasm.wp_iff_cons rfl
  exact wp_immediateProgram fits valueLocal returned

/-- The complementary dispatcher branch validates a non-immediate natural,
reads its low limb through the stable accessor contract, and returns the
natural modulo `2^32` without touching locals or scratch memory. -/
theorem wp_conversionProgramChecked
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {locals : Wasm.Locals}
    {validateIndex lowIndex : Nat}
    {word lowWord : UInt32} {natural : Nat}
    {tail : List Wasm.Value} {rest : Wasm.Program}
    (calls : CheckedNaturalCalls env module validateIndex lowIndex
      store word natural lowWord)
    (notImmediate : 1 &&& word = 0)
    (valueLocal : locals.get 0 = some (.i32 word))
    (returned : Q (.Return store (.i32 (UInt32.ofNat natural) :: tail))) :
    Wasm.wp module
      (conversionProgram (checkedProgram validateIndex lowIndex 0) ++ rest)
      Q store { locals with values := tail } env := by
  have valueLocal' :
      ({ locals with values := tail } : Wasm.Locals).get 0 =
        some (.i32 word) := by
    simpa using valueLocal
  unfold conversionProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    valueLocal', Wasm.wp_const_cons, Wasm.wp_and_cons, notImmediate]
  apply Wasm.wp_iff_cons (c := (0 : UInt32)) (vs := tail) rfl
  simp only [if_neg (by simp : ¬ ((0 : UInt32) ≠ 0))]
  exact wp_checkedProgram calls valueLocal returned

/-- Physical call arguments in Talos operand-stack order.  `ofNatLT` carries
one compiler-generated erased argument above the natural word. -/
def callArguments (kind : NatConversionKind) (word : UInt32) :
    List Wasm.Value :=
  match kind with
  | .plain => [.i32 word]
  | .withProof => [.i32 0, .i32 word]

/-- The immediate path of both actual adapted helpers is a fuel-free defined
call.  It returns the exact source payload as a wasm32 USize word, with the
store and caller operand tail unchanged. -/
theorem terminatesWith_conversionFunctionImmediate_of_adapted
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {targetFunction : Wasm.Function} {functionIndex : Nat}
    {kind : NatConversionKind} {sourceFallback : List Fir.Wasm.Instruction}
    {targetFallback : Wasm.Program} {store : Wasm.Store host}
    {payload : UInt32} {tail : List Wasm.Value}
    (fits : payload.toNat ≤ maxImmediatePayload)
    (adapted : FirTalos.function sourceModule (conversionFunction kind) =
      .ok targetFunction)
    (notImport : module.imports[functionIndex]? = none)
    (found : module.funcs[functionIndex - module.imports.length]? =
      some targetFunction)
    (shape :
      (conversionFunction kind).body = [
        .localGet (conversionFunction kind).params[0]!.1,
        .i32Const .uint32 1,
        .i32And,
        .ifElse
          (immediateSource (conversionFunction kind).params[0]!.1)
          sourceFallback])
    (fallbackAdapted : FirTalos.instructions sourceModule
      (conversionFunction kind) [none] sourceFallback = .ok targetFallback) :
    Wasm.TerminatesWith env module functionIndex store
      (callArguments kind (UInt32.ofNat
        (Word32.encodeImmediate payload.toNat fits).value) ++ tail)
      (fun final values =>
        final = store ∧ values = .i32 payload :: tail) := by
  have signature := FirTalos.Correctness.function_preserves_signature adapted
  rcases signature with ⟨paramsEq, _localsEq, resultsEq⟩
  have body := adaptedConversionFunction_body_of_shape adapted shape
    fallbackAdapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [body]
  let word := UInt32.ofNat
    (Word32.encodeImmediate payload.toNat fits).value
  let arguments := callArguments kind word ++ tail
  let entry := targetFunction.toLocals
    (arguments.take targetFunction.numParams).reverse
  have valueLocal : entry.get 0 = some (.i32 word) := by
    cases kind <;>
      simp [entry, arguments, word, callArguments, Wasm.Function.toLocals,
        Wasm.Function.numParams, paramsEq, conversionFunction,
        Fir.Wasm.Emit.ResidentUSize.ofNatFunction,
        Fir.Wasm.Emit.ResidentUSize.ofNatLTFunction]
  have returned :
      FirTalos.Correctness.FunctionBodyPost targetFunction arguments
        (fun final values =>
          final = store ∧ values = .i32 payload :: tail)
        (.Return store [.i32 payload]) := by
    cases kind <;>
      simp [FirTalos.Correctness.FunctionBodyPost, arguments, callArguments,
        Wasm.Function.numParams, paramsEq, resultsEq, conversionFunction,
        Fir.Wasm.Emit.ResidentUSize.ofNatFunction,
        Fir.Wasm.Emit.ResidentUSize.ofNatLTFunction]
  simpa [entry, arguments, word, Wasm.Function.toLocals] using
    (wp_conversionProgramImmediate
      (module := module) (env := env) (store := store) (locals := entry)
      (fallback := targetFallback)
      (rest := FirTalos.functionTerminal sourceModule (conversionFunction kind))
      (tail := []) fits valueLocal returned)

/-- The promoted-tag and arbitrary-limb path of both actual adapted helpers
is a fuel-free defined call whenever the installed validator/accessor satisfy
`CheckedNaturalCalls`.  The result is the source Nat modulo `2^32`; validation
order, signatures, store, and caller tail are all preserved. -/
theorem terminatesWith_conversionFunctionChecked_of_adapted
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {targetFunction : Wasm.Function} {functionIndex : Nat}
    {kind : NatConversionKind} {store : Wasm.Store host}
    {validateIndex lowIndex : Nat}
    {word lowWord : UInt32} {natural : Nat}
    {tail : List Wasm.Value}
    (adapted : FirTalos.function sourceModule (conversionFunction kind) =
      .ok targetFunction)
    (validateFound : FirTalos.callIndex? sourceModule (.declaration
      Fir.Wasm.Emit.ResidentBigNumeric.validateNaturalName) =
        some validateIndex)
    (lowFound : FirTalos.callIndex? sourceModule (.declaration
      Fir.Wasm.Emit.ResidentBigNumeric.naturalLowName) = some lowIndex)
    (notImport : module.imports[functionIndex]? = none)
    (found : module.funcs[functionIndex - module.imports.length]? =
      some targetFunction)
    (calls : CheckedNaturalCalls env module validateIndex lowIndex
      store word natural lowWord)
    (notImmediate : 1 &&& word = 0) :
    Wasm.TerminatesWith env module functionIndex store
      (callArguments kind word ++ tail)
      (fun final values =>
        final = store ∧ values = .i32 (UInt32.ofNat natural) :: tail) := by
  have valueFound : FirTalos.findFVar?
      ((conversionFunction kind).params.toList ++
        (conversionFunction kind).locals.toList)
      (conversionFunction kind).params[0]!.1 = some 0 := by
    cases kind <;> decide
  have fallbackAdapted : FirTalos.instructions sourceModule
      (conversionFunction kind) [none]
      (checkedSource (conversionFunction kind).params[0]!.1) =
        .ok (checkedProgram validateIndex lowIndex 0) :=
    instructions_checkedSource valueFound validateFound lowFound
  have signature := FirTalos.Correctness.function_preserves_signature adapted
  rcases signature with ⟨paramsEq, _localsEq, resultsEq⟩
  have body := adaptedConversionFunction_body_of_shape adapted
    (conversionFunction_shape_exact kind) fallbackAdapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [body]
  let arguments := callArguments kind word ++ tail
  let entry := targetFunction.toLocals
    (arguments.take targetFunction.numParams).reverse
  have valueLocal : entry.get 0 = some (.i32 word) := by
    cases kind <;>
      simp [entry, arguments, callArguments, Wasm.Function.toLocals,
        Wasm.Function.numParams, paramsEq, conversionFunction,
        Fir.Wasm.Emit.ResidentUSize.ofNatFunction,
        Fir.Wasm.Emit.ResidentUSize.ofNatLTFunction]
  have returned :
      FirTalos.Correctness.FunctionBodyPost targetFunction arguments
        (fun final values =>
          final = store ∧ values = .i32 (UInt32.ofNat natural) :: tail)
        (.Return store [.i32 (UInt32.ofNat natural)]) := by
    cases kind <;>
      simp [FirTalos.Correctness.FunctionBodyPost, arguments, callArguments,
        Wasm.Function.numParams, paramsEq, resultsEq, conversionFunction,
        Fir.Wasm.Emit.ResidentUSize.ofNatFunction,
        Fir.Wasm.Emit.ResidentUSize.ofNatLTFunction]
  simpa [entry, arguments, Wasm.Function.toLocals] using
    (wp_conversionProgramChecked
      (module := module) (env := env) (store := store) (locals := entry)
      (rest := FirTalos.functionTerminal sourceModule
        (conversionFunction kind))
      (tail := []) calls notImmediate valueLocal returned)

/-- The exact physical result also satisfies W6's source-level USize value
relation. -/
theorem immediateResult_related (witness : RefinementWitness)
    (payload : UInt32) :
    ValueRel witness .usize (.word32 (Word32.ofUInt32 payload))
      (.usize payload.toUInt64) :=
  .usize (by simp [Word32.ofUInt32])

/-- Heap-classified words select the checked arm in the exact Wasm low-bit
test used by the generated helpers. -/
theorem checkedWord_selected (word : Word32)
    (heap : word.classify = .heap) :
    1 &&& UInt32.ofNat word.value = 0 := by
  have even := word.lowBit_zero_of_classify_heap heap
  apply UInt32.toNat_inj.mp
  simp [even, UInt32.toNat_ofNat_of_lt'
    (by simpa [wordModulus] using word.isLt)]

/-- Any related non-immediate `tobject`—an ordinary heap natural or a
promoted tagged natural—satisfies the checked-branch machine test. -/
theorem ObjectReferenceRel.checkedWord_selected
    {witness : RefinementWitness} {word : Word32}
    {reference : Fir.LeanIR.Impure.ObjectRef}
    (valid : witness.WellFormed)
    (related : ObjectReferenceRel witness word reference)
    (notOdd : word.value % 2 ≠ 1) :
    1 &&& UInt32.ofNat word.value = 0 :=
  ResidentUSize.checkedWord_selected word
    (related.classify_eq_heap_of_lowBit_ne_one valid notOdd)

/-- The checked modulo result is the exact W6 USize relation. -/
theorem checkedResult_related (witness : RefinementWitness) (natural : Nat) :
    ValueRel witness .usize (.word32 (Word32.ofUInt32 (UInt32.ofNat natural)))
      (.usize (UInt32.ofNat natural).toUInt64) :=
  .usize (by simp [Word32.ofUInt32])

end ResidentUSize

namespace ResidentBigNumeric

/-- Once validation of the same natural word is available, an ordinary
heap-natural relation constructs the complete USize conversion witness.  This
consumer bridge deliberately lives above both the layout/accessor layer and
`ResidentUSize.CheckedNaturalCalls`, keeping the lower BigNumeric module free
of a reverse dependency on Nat and USize. -/
theorem NaturalObjectRel.checkedNaturalCalls_of_validate
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {lowTarget : Wasm.Function}
    {validateIndex lowIndex : Nat}
    {heap : MemoryState} {store : Wasm.Store host}
    {address : Word32} {value : Nat} {header : Header}
    (related : NaturalObjectRel heap address value header)
    (large : maxTaggedPayload < value)
    (memoryRelated : ResidentMemoryRel heap store.mem)
    (lowAdapted : FirTalos.function sourceModule (sourceFunction .low) =
      .ok lowTarget)
    (lowNotImport : module.imports[lowIndex]? = none)
    (lowFound : module.funcs[lowIndex - module.imports.length]? =
      some lowTarget)
    (validateCall : ∀ tail,
      Wasm.TerminatesWith env module validateIndex store
        (.i32 (UInt32.ofNat address.value) :: tail)
        (fun final values => final = store ∧ values = tail)) :
    ∃ low : UInt32,
      ResidentUSize.CheckedNaturalCalls env module validateIndex lowIndex
        store (UInt32.ofNat address.value) value low := by
  obtain ⟨low, high, payloadInBounds, lowRead, _highRead, modulo⟩ :=
    NaturalObjectRel.firstWords related large
  have addressHeap :=
    (MemoryState.PrefixExtension.readLiveHeader_facts heap address header
      related.headerRead).1
  have lowEq : low = UInt32.ofNat value := by
    have modEq :
        ((UInt64.ofNat high.toNat <<< 32) ||| UInt64.ofNat low.toNat).toNat %
          2 ^ 32 = (UInt64.ofNat value).toNat % 2 ^ 32 :=
      congrArg (fun x : UInt64 => x.toNat % 2 ^ 32) modulo
    have lowLt : low.toNat < 2 ^ 32 := low.toNat_lt
    have highLt : high.toNat < 2 ^ 32 := high.toNat_lt
    have shiftEq :
        (UInt64.ofNat high.toNat <<< 32).toNat = high.toNat * 2 ^ 32 := by
      have high64 : (UInt64.ofNat high.toNat).toNat = high.toNat := by
        rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
      rw [UInt64.toNat_shiftLeft, high64]
      have shift32 : (32 : UInt64).toNat % 64 = 32 := by decide
      rw [shift32, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have low64 : (UInt64.ofNat low.toNat).toNat = low.toNat := by
      rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
    have orEq :
        ((UInt64.ofNat high.toNat <<< 32) ||| UInt64.ofNat low.toNat).toNat =
          high.toNat * 2 ^ 32 + low.toNat := by
      rw [UInt64.toNat_or, shiftEq, low64]
      have hOr := Nat.shiftLeft_add_eq_or_of_lt (a := high.toNat) (b := low.toNat)
        (i := 32) lowLt
      rw [Nat.shiftLeft_eq] at hOr
      exact hOr.symm
    have shiftMod :
        ((UInt64.ofNat high.toNat <<< 32) ||| UInt64.ofNat low.toNat).toNat %
          2 ^ 32 = low.toNat := by
      rw [orEq]
      omega
    have rhsMod : (UInt64.ofNat value).toNat % 2 ^ 32 = value % 2 ^ 32 := by
      have h64 : (UInt64.ofNat value).toNat = value % 2 ^ 64 := by
        simp [UInt64.toNat_ofNat']
      rw [h64]
      exact Nat.mod_mod_of_dvd value (by decide : 2 ^ 32 ∣ 2 ^ 64)
    apply UInt32.toNat_inj.mp
    rw [← shiftMod, modEq, rhsMod]
    simp [UInt32.toNat_ofNat']
  refine ⟨low, {
    validate := validateCall
    low := ?_
    modulo := lowEq }⟩
  intro tail
  apply terminatesWith_naturalLimbZero_of_concreteRead lowAdapted
    lowNotImport lowFound memoryRelated addressHeap
  · simp [byteOffset]
    omega
  · simpa [byteOffset] using lowRead

end ResidentBigNumeric

/-!
# Resident USize-to-Nat refinement

`USize.toNat` has the converse representation boundary.  Values below the
wasm32 tagged-natural threshold return a canonical object word directly;
larger 32-bit values delegate to the resident natural constructor with high
word `0`.  The latter owns representation choice, allocation, ownership, and
failure behavior.
-/

namespace ResidentUSizeToNat

def immediateProgram : Wasm.Program :=
  [.localGet 0, .const 1, .shl, .const 1, .or] ++
    ResidentPrimitives.unsignedI32RoundTrip ++ [.ret]

def checkedProgram (makeNaturalIndex : Nat) : Wasm.Program :=
  [.localGet 0] ++ ResidentPrimitives.unsignedI32RoundTrip ++ [
    .const 0,
    .call makeNaturalIndex] ++ ResidentPrimitives.unsignedI32RoundTrip ++ [.ret]

def toNatProgram (makeNaturalIndex : Nat) : Wasm.Program := [
  .localGet 0,
  .const 2147483648,
  .ltU,
  .iff 0 0 immediateProgram (checkedProgram makeNaturalIndex)]

/-- W6 spelling of W7's private direct tagged-natural arm. -/
def immediateSource (value : Lean.FVarId) :
    List Fir.Wasm.Instruction := [
  .localGet value,
  .i32Const .uint32 1,
  .i32Shl,
  .i32Const .uint32 1,
  .i32Or,
  .i64ExtendI32U .uint64,
  .i32WrapI64 .tagged,
  .ret]

/-- W6 spelling of the exact constructor arm, passing the 32-bit value as low
word and `0` as high word. -/
def checkedSource (value : Lean.FVarId) :
    List Fir.Wasm.Instruction := [
  .localGet value,
  .i64ExtendI32U .uint64,
  .i32WrapI64 .uint32,
  .i32Const .uint32 0,
  .call (.declaration Fir.Wasm.Emit.ResidentNumeric.makeNaturalName),
  .i64ExtendI32U .uint64,
  .i32WrapI64 .tobject,
  .ret]

/-- Public shape of `USize.toNat`; private emitter definitions do not become
part of the proof API. -/
theorem toNatFunction_shape :
    Fir.Wasm.Emit.ResidentUSize.toNatFunction.body = [
      .localGet Fir.Wasm.Emit.ResidentUSize.toNatFunction.params[0]!.1,
      .i32Const .usize 2147483648,
      .i32LtU,
      .ifElse
        (immediateSource
          Fir.Wasm.Emit.ResidentUSize.toNatFunction.params[0]!.1)
        (checkedSource
          Fir.Wasm.Emit.ResidentUSize.toNatFunction.params[0]!.1)] := by
  rfl

theorem toNatFunction_locals_size :
    Fir.Wasm.Emit.ResidentUSize.toNatFunction.locals.size = 0 := by
  rfl

/-- The adapter preserves the complete direct arm instruction for
instruction. -/
theorem instructions_immediateSource
    {sourceModule : Fir.Wasm.Module} {labels : LabelContext} :
    FirTalos.instructions sourceModule
      Fir.Wasm.Emit.ResidentUSize.toNatFunction labels
      (immediateSource
        Fir.Wasm.Emit.ResidentUSize.toNatFunction.params[0]!.1) =
        .ok immediateProgram := by
  have valueFound : FirTalos.findFVar?
      (Fir.Wasm.Emit.ResidentUSize.toNatFunction.params.toList ++
        Fir.Wasm.Emit.ResidentUSize.toNatFunction.locals.toList)
      Fir.Wasm.Emit.ResidentUSize.toNatFunction.params[0]!.1 = some 0 := by
    decide
  simp [immediateSource, immediateProgram,
    ResidentPrimitives.unsignedI32RoundTrip, FirTalos.instructions,
    FirTalos.instruction, valueFound, Bind.bind, Except.bind, pure,
    Except.pure]

/-- The adapter preserves the complete constructor arm. -/
theorem instructions_checkedSource
    {sourceModule : Fir.Wasm.Module} {labels : LabelContext}
    {makeNaturalIndex : Nat}
    (makeNaturalFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentNumeric.makeNaturalName) =
        some makeNaturalIndex) :
    FirTalos.instructions sourceModule
      Fir.Wasm.Emit.ResidentUSize.toNatFunction labels
      (checkedSource
        Fir.Wasm.Emit.ResidentUSize.toNatFunction.params[0]!.1) =
      .ok (checkedProgram makeNaturalIndex) := by
  have valueFound : FirTalos.findFVar?
      (Fir.Wasm.Emit.ResidentUSize.toNatFunction.params.toList ++
        Fir.Wasm.Emit.ResidentUSize.toNatFunction.locals.toList)
      Fir.Wasm.Emit.ResidentUSize.toNatFunction.params[0]!.1 = some 0 := by
    decide
  simp [checkedSource, checkedProgram,
    ResidentPrimitives.unsignedI32RoundTrip, FirTalos.instructions,
    FirTalos.instruction, valueFound, makeNaturalFound, Bind.bind,
    Except.bind, pure, Except.pure]

/-- Exact adaptation of the public helper body. -/
theorem instructions_toNatFunctionBody
    {sourceModule : Fir.Wasm.Module} {makeNaturalIndex : Nat}
    (makeNaturalFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentNumeric.makeNaturalName) =
        some makeNaturalIndex) :
    FirTalos.instructions sourceModule
      Fir.Wasm.Emit.ResidentUSize.toNatFunction []
      Fir.Wasm.Emit.ResidentUSize.toNatFunction.body =
        .ok (toNatProgram makeNaturalIndex) := by
  have valueFound : FirTalos.findFVar?
      (Fir.Wasm.Emit.ResidentUSize.toNatFunction.params.toList ++
        Fir.Wasm.Emit.ResidentUSize.toNatFunction.locals.toList)
      Fir.Wasm.Emit.ResidentUSize.toNatFunction.params[0]!.1 = some 0 := by
    decide
  have immediateAdapted : FirTalos.instructions sourceModule
      Fir.Wasm.Emit.ResidentUSize.toNatFunction [none]
      (immediateSource
        Fir.Wasm.Emit.ResidentUSize.toNatFunction.params[0]!.1) =
        .ok immediateProgram :=
    instructions_immediateSource
  have checkedAdapted : FirTalos.instructions sourceModule
      Fir.Wasm.Emit.ResidentUSize.toNatFunction [none]
      (checkedSource
        Fir.Wasm.Emit.ResidentUSize.toNatFunction.params[0]!.1) =
        .ok (checkedProgram makeNaturalIndex) :=
    instructions_checkedSource (labels := [none]) makeNaturalFound
  rw [toNatFunction_shape]
  simp [toNatProgram, FirTalos.instructions, FirTalos.instruction,
    valueFound, immediateAdapted, checkedAdapted, Bind.bind, Except.bind,
    pure, Except.pure]

/-- Successful adaptation installs the exposed program followed only by the
adapter's standard terminal suffix. -/
theorem adaptedToNatFunction_body
    {sourceModule : Fir.Wasm.Module} {targetFunction : Wasm.Function}
    {makeNaturalIndex : Nat}
    (adapted : FirTalos.function sourceModule
      Fir.Wasm.Emit.ResidentUSize.toNatFunction = .ok targetFunction)
    (makeNaturalFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentNumeric.makeNaturalName) =
        some makeNaturalIndex) :
    targetFunction.body = toNatProgram makeNaturalIndex ++
      FirTalos.functionTerminal sourceModule
        Fir.Wasm.Emit.ResidentUSize.toNatFunction := by
  exact ResidentNat.adaptedFunction_body_of_exact adapted
    (instructions_toNatFunctionBody makeNaturalFound)

/-- The direct machine sequence produces exactly the canonical W6 tagged-Nat
word. -/
theorem immediateWord_eq (payload : UInt32)
    (fits : payload.toNat < 2147483648) :
    (payload <<< (1 : UInt32)) ||| 1 =
      UInt32.ofNat
        (Word32.encodeImmediate payload.toNat (by
          unfold maxImmediatePayload
          omega)).value := by
  have shiftedFits : payload.toNat <<< 1 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]
    omega
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_one,
    Nat.reduceMod, Nat.mod_eq_of_lt shiftedFits, Word32.encodeImmediate,
    UInt32.toNat_ofNat]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1), Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- The below-threshold arm returns a canonical tagged object word with the
store and caller operand tail unchanged. -/
theorem wp_immediateProgram
    {module : Wasm.Module} {env : Wasm.HostEnv α}
    {Q : Wasm.Assertion α} {store : Wasm.Store α}
    {locals : Wasm.Locals} {payload : UInt32}
    {tail : List Wasm.Value}
    (fits : payload.toNat < 2147483648)
    (valueLocal : locals.get 0 = some (.i32 payload))
    (returned : Q (.Return store
      (.i32 (UInt32.ofNat (Word32.encodeImmediate payload.toNat (by
        unfold maxImmediatePayload
        omega)).value) :: tail))) :
    Wasm.wp module immediateProgram Q store
      { locals with values := tail } env := by
  have valueLocal' :
      ({ locals with values := tail } : Wasm.Locals).get 0 =
        some (.i32 payload) := by
    simpa using valueLocal
  unfold immediateProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    valueLocal', Wasm.wp_const_cons, Wasm.wp_shl_cons]
  have shiftOne : (1 % 32 : UInt32) = 1 := by decide
  rw [shiftOne]
  simp only [Wasm.wp_or_cons]
  rw [immediateWord_eq payload fits]
  apply ResidentPrimitives.wp_unsignedI32RoundTrip
  simpa only [Wasm.wp_ret_cons] using returned

/-- The dispatcher selects the no-allocation arm precisely below `2^31` and
leaves the constructor arm unreachable. -/
theorem wp_toNatProgramImmediate
    {module : Wasm.Module} {env : Wasm.HostEnv α}
    {Q : Wasm.Assertion α} {store : Wasm.Store α}
    {locals : Wasm.Locals} {payload : UInt32}
    {tail : List Wasm.Value} {rest : Wasm.Program}
    {makeNaturalIndex : Nat}
    (fits : payload.toNat < 2147483648)
    (valueLocal : locals.get 0 = some (.i32 payload))
    (returned : Q (.Return store
      (.i32 (UInt32.ofNat (Word32.encodeImmediate payload.toNat (by
        unfold maxImmediatePayload
        omega)).value) :: tail))) :
    Wasm.wp module (toNatProgram makeNaturalIndex ++ rest) Q store
      { locals with values := tail } env := by
  have valueLocal' :
      ({ locals with values := tail } : Wasm.Locals).get 0 =
        some (.i32 payload) := by
    simpa using valueLocal
  have selected : payload < (2147483648 : UInt32) := by
    rw [UInt32.lt_iff_toNat_lt]
    simpa using fits
  unfold toNatProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    valueLocal', Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    if_pos selected]
  apply Wasm.wp_iff_cons rfl
  exact wp_immediateProgram fits valueLocal returned

/-- The at-or-above-threshold arm passes `(payload, 0)` to the canonical
natural constructor without touching locals or scratch memory. -/
theorem wp_checkedProgram
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store resultStore : Wasm.Store host}
    {locals : Wasm.Locals}
    {makeNaturalIndex : Nat} {payload resultWord : UInt32}
    {tail : List Wasm.Value}
    (valueLocal : locals.get 0 = some (.i32 payload))
    (makeNaturalRun :
      Wasm.TerminatesWith env module makeNaturalIndex store
        ([.i32 0, .i32 payload] ++ tail)
        (fun final values =>
          final = resultStore ∧ values = .i32 resultWord :: tail))
    (returned : Q (.Return resultStore (.i32 resultWord :: tail))) :
    Wasm.wp module (checkedProgram makeNaturalIndex) Q store
      { locals with values := tail } env := by
  have valueLocal' :
      ({ locals with values := tail } : Wasm.Locals).get 0 =
        some (.i32 payload) := by
    simpa using valueLocal
  unfold checkedProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    valueLocal']
  apply ResidentPrimitives.wp_unsignedI32RoundTrip
  simp only [Wasm.wp_const_cons]
  apply Wasm.wp_call_tw makeNaturalRun
  intro final values completed
  rcases completed with ⟨rfl, rfl⟩
  apply ResidentPrimitives.wp_unsignedI32RoundTrip
  simpa only [Wasm.wp_ret_cons] using returned

/-- The dispatcher selects the constructor arm at and above `2^31`. -/
theorem wp_toNatProgramChecked
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store resultStore : Wasm.Store host}
    {locals : Wasm.Locals}
    {makeNaturalIndex : Nat} {payload resultWord : UInt32}
    {tail : List Wasm.Value} {rest : Wasm.Program}
    (wide : 2147483648 ≤ payload.toNat)
    (valueLocal : locals.get 0 = some (.i32 payload))
    (makeNaturalRun :
      Wasm.TerminatesWith env module makeNaturalIndex store
        ([.i32 0, .i32 payload] ++ tail)
        (fun final values =>
          final = resultStore ∧ values = .i32 resultWord :: tail))
    (returned : Q (.Return resultStore (.i32 resultWord :: tail))) :
    Wasm.wp module (toNatProgram makeNaturalIndex ++ rest) Q store
      { locals with values := tail } env := by
  have valueLocal' :
      ({ locals with values := tail } : Wasm.Locals).get 0 =
        some (.i32 payload) := by
    simpa using valueLocal
  have notSelected : ¬ payload < (2147483648 : UInt32) := by
    rw [UInt32.lt_iff_toNat_lt]
    simp
    omega
  unfold toNatProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    valueLocal', Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    if_neg notSelected]
  apply Wasm.wp_iff_cons (c := (0 : UInt32)) (vs := tail) rfl
  simp only [if_neg (by simp : ¬ ((0 : UInt32) ≠ 0))]
  exact wp_checkedProgram valueLocal makeNaturalRun returned

/-- `0x7fffffff` is the largest value admitted by the direct tagged arm. -/
theorem maxImmediateBoundary_selected :
    (0x7fffffff : UInt32).toNat < 2147483648 := by
  decide

theorem maxImmediateBoundary_word :
    UInt32.ofNat
      (Word32.encodeImmediate (0x7fffffff : UInt32).toNat (by
        unfold maxImmediatePayload
        decide)).value = 0xffffffff := by
  decide

/-- `0x80000000` is the first value delegated to the constructor. -/
theorem firstWideBoundary_not_selected :
    ¬(0x80000000 : UInt32).toNat < 2147483648 := by
  decide

/-- The direct arm of the actual adapted public helper is a fuel-free defined
call with unchanged world and exact caller tail. -/
theorem terminatesWith_toNatFunctionImmediate_of_adapted
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {targetFunction : Wasm.Function} {functionIndex makeNaturalIndex : Nat}
    {store : Wasm.Store host} {payload : UInt32}
    {tail : List Wasm.Value}
    (fits : payload.toNat < 2147483648)
    (adapted : FirTalos.function sourceModule
      Fir.Wasm.Emit.ResidentUSize.toNatFunction = .ok targetFunction)
    (makeNaturalFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentNumeric.makeNaturalName) =
        some makeNaturalIndex)
    (notImport : module.imports[functionIndex]? = none)
    (found : module.funcs[functionIndex - module.imports.length]? =
      some targetFunction) :
    Wasm.TerminatesWith env module functionIndex store
      (.i32 payload :: tail)
      (fun final values => final = store ∧
        values = .i32 (UInt32.ofNat
          (Word32.encodeImmediate payload.toNat (by
            unfold maxImmediatePayload
            omega)).value) :: tail) := by
  have signature := FirTalos.Correctness.function_preserves_signature adapted
  rcases signature with ⟨paramsEq, _localsEq, resultsEq⟩
  have body := adaptedToNatFunction_body adapted makeNaturalFound
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [body]
  let arguments := .i32 payload :: tail
  let entry := targetFunction.toLocals
    (arguments.take targetFunction.numParams).reverse
  have valueLocal : entry.get 0 = some (.i32 payload) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams,
      paramsEq, Fir.Wasm.Emit.ResidentUSize.toNatFunction]
  have returned :
      FirTalos.Correctness.FunctionBodyPost targetFunction arguments
        (fun final values => final = store ∧
          values = .i32 (UInt32.ofNat
            (Word32.encodeImmediate payload.toNat (by
              unfold maxImmediatePayload
              omega)).value) :: tail)
        (.Return store [.i32 (UInt32.ofNat
          (Word32.encodeImmediate payload.toNat (by
            unfold maxImmediatePayload
            omega)).value)]) := by
    simp [FirTalos.Correctness.FunctionBodyPost, arguments,
      Wasm.Function.numParams, paramsEq, resultsEq,
      Fir.Wasm.Emit.ResidentUSize.toNatFunction]
  simpa [entry, arguments, Wasm.Function.toLocals] using
    (wp_toNatProgramImmediate
      (module := module) (env := env) (store := store) (locals := entry)
      (makeNaturalIndex := makeNaturalIndex)
      (rest := FirTalos.functionTerminal sourceModule
        Fir.Wasm.Emit.ResidentUSize.toNatFunction)
      (tail := []) fits valueLocal returned)

/-- The constructor arm of the actual adapted public helper is a fuel-free
defined call whenever the installed constructor supplies its stable
termination contract. -/
theorem terminatesWith_toNatFunctionChecked_of_adapted
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {targetFunction : Wasm.Function} {functionIndex makeNaturalIndex : Nat}
    {store resultStore : Wasm.Store host} {payload resultWord : UInt32}
    {tail : List Wasm.Value}
    (wide : 2147483648 ≤ payload.toNat)
    (adapted : FirTalos.function sourceModule
      Fir.Wasm.Emit.ResidentUSize.toNatFunction = .ok targetFunction)
    (makeNaturalFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentNumeric.makeNaturalName) =
        some makeNaturalIndex)
    (notImport : module.imports[functionIndex]? = none)
    (found : module.funcs[functionIndex - module.imports.length]? =
      some targetFunction)
    (makeNaturalRun :
      Wasm.TerminatesWith env module makeNaturalIndex store
        [.i32 0, .i32 payload]
        (fun final values =>
          final = resultStore ∧ values = [.i32 resultWord])) :
    Wasm.TerminatesWith env module functionIndex store
      (.i32 payload :: tail)
      (fun final values =>
        final = resultStore ∧ values = .i32 resultWord :: tail) := by
  have signature := FirTalos.Correctness.function_preserves_signature adapted
  rcases signature with ⟨paramsEq, _localsEq, resultsEq⟩
  have body := adaptedToNatFunction_body adapted makeNaturalFound
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [body]
  let arguments := .i32 payload :: tail
  let entry := targetFunction.toLocals
    (arguments.take targetFunction.numParams).reverse
  have valueLocal : entry.get 0 = some (.i32 payload) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams,
      paramsEq, Fir.Wasm.Emit.ResidentUSize.toNatFunction]
  have returned :
      FirTalos.Correctness.FunctionBodyPost targetFunction arguments
        (fun final values =>
          final = resultStore ∧ values = .i32 resultWord :: tail)
        (.Return resultStore [.i32 resultWord]) := by
    simp [FirTalos.Correctness.FunctionBodyPost, arguments,
      Wasm.Function.numParams, paramsEq, resultsEq,
      Fir.Wasm.Emit.ResidentUSize.toNatFunction]
  simpa [entry, arguments, Wasm.Function.toLocals] using
    (wp_toNatProgramChecked
      (module := module) (env := env) (store := store)
      (resultStore := resultStore) (locals := entry)
      (makeNaturalIndex := makeNaturalIndex) (payload := payload)
      (resultWord := resultWord)
      (rest := FirTalos.functionTerminal sourceModule
        Fir.Wasm.Emit.ResidentUSize.toNatFunction)
      (tail := []) wide valueLocal makeNaturalRun returned)

end ResidentUSizeToNat

end FirTalos.Concrete

import FirTalos.HostedOracleBridge
import FirTalos.HostedExternalReplies
import Fir.Compiler.PrimitiveHeap
import Fir.Wasm.Concrete.SpecHeapRead
import Fir.Wasm.Concrete.SpecHeapRC

/-!
Regression for `FIR-BUG-hosted-event-loses-arguments` and `isPanicCore` metadata:
1. `ConcreteExternalEvent` retains `heapBefore` and `worldBefore`, allowing
   `HostServices.observe` to distinguish both panic messages (`"a"` vs `"b"`)
   and public string arguments at the same address (`1024`) with unchanged world (`0`).
2. `ExternalTypes`, `ExternalOperation`, `ConcreteExternalRequest`, and
   `ConcreteExternalEvent` carry `isPanicCore : Bool` computed at `Fir.Wasm.externalImport`
   via `Spec.isPanicCore`. The same observer can handle two declarations with
   one name and different external attributes. The lemmas below exercise
   panic reporting, successful ordinary replies and concrete failure tags.
-/

set_option autoImplicit false
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete FirTalos.HostedSteps

/-- Every string can be the first object of a memory, at the same address. -/
theorem stringAt (tables : ClosureTables) (x : String) (short : cellBytes (.string x) ≤ wordModulus - 1024) :
    ∃ (t : MemoryState) (a : Word32) (m : AddrMap), a.value = MemoryState.initial.heapCursor ∧
      HeapRel tables #[{ object := .string x }] t m ∧ readStringPayload t a = .ok (stringUtf8Bytes x) := by
  have rel : HeapRel tables #[] MemoryState.initial AddrMap.empty := .initial
  obtain ⟨t, a, ok⟩ := allocateLeaf_enough rel (o := .string x) rfl short
  obtain ⟨_, _, _, alloc, _⟩ := allocateString_decompose _ t x a ok
  have placed := allocateLeaf_placed rel (o := .string x) rfl ok
  obtain ⟨_, next, val⟩ := placed.related ⟨rel, fun _ _ h => by simp [AddrMap.empty] at h⟩
  exact ⟨t, a, _, rel.frontier.allocateObject_address alloc, next.1, next.1.read_string val rfl rfl⟩

/-- `PanicCoreReporterLaw` (with related `msg`/`ptr` and `defaultArg`/`v`),
updated to pass `runtime.heap` and `runtime.world` to `req.event`. -/
structure PanicCoreReporterLaw (services : HostServices) (mod : Spec.Module)
    (tables : ClosureTables) (tgt : TargetOracle) : Prop where
  reportCall : ∀ (decl : Spec.Decl) (attr : ExternAttrData) (req : ConcreteExternalRequest)
      (runtime : ConcreteRuntimeState) (am : AddrMap)
      (sourceHeap retainedHeap nextHeap : Spec.Heap .bits32)
      (v msg : Spec.Value .bits32) (defaultArg : ConcreteValue) (ptr : Word32) (message : String),
      mod.program.findDecl? req.name = some decl →
      decl.value = .extern attr →
      Spec.isPanicCore req.name attr = true →
      req.args = #[.word32 Word32.zero, defaultArg.toLaneValue, .word32 ptr] →
      readStringPayload runtime.heap ptr = .ok (stringUtf8Bytes message) →
      HeapRel tables sourceHeap runtime.heap am →
      SpecValueRel am defaultArg v →
      SpecValueRel am (.word32 ptr) msg →
      Spec.retains sourceHeap v = .ok retainedHeap →
      Spec.release retainedHeap msg = .ok nextHeap →
      (∃ mem am',
        (services.externals tgt).call req runtime =
          .ok { value := defaultArg.toLaneValue, heap := mem, world := runtime.world } ∧
        am.Extends am' ∧
        HeapRel tables nextHeap mem am' ∧
        (mem.heapCursor ≤ runtime.heap.heapCursor ∨ WithinCharge mem nextHeap)) ∧
      services.observe tgt (req.event runtime.heap runtime.world defaultArg.toLaneValue runtime.world) =
        some (.report message)

/-- Concrete panic-reporting `HostServices`: executes retain-default + release-message
on the concrete heap and decodes the pre-call string from `e.heapBefore`. -/
def panicServices (tables : ClosureTables) : HostServices where
  externals _ := {
    call := fun req runtime =>
      match req.args.toList with
      | [.word32 _, .word32 defaultWord, .word32 ptr] => do
          let mid ← incrementReference runtime.heap defaultWord 1 true
          let finalMem ← decrementReferenceOnce mid ptr true tables.descriptors
          return { value := .word32 defaultWord, heap := finalMem, world := runtime.world }
      | _ => .error (.source (.malformed "invalid panicCore arguments")) }
  observe _ e :=
    match e.args.toList with
    | [.word32 _, _, .word32 ptr] =>
        match readStringPayload e.heapBefore ptr with
        | .ok bytes => (String.fromUTF8? (ByteArray.mk bytes.toArray)).map Observed.report
        | .error _ => none
    | _ => none
  trap _ _ store := .goesWrong store.host.runtime.trace
  failed _ _ _ _ _ _ h := by cases h

private theorem specObjectRel_of_retains {am : AddrMap} {sourceHeap retainedHeap : Spec.Heap .bits32}
    {c : ConcreteValue} {v : Spec.Value .bits32}
    (hRel : SpecValueRel am c v) (hRet : Spec.retains sourceHeap v = .ok retainedHeap) :
    ∃ w : Word32, c = .word32 w ∧ SpecObjectRel am w v := by
  cases hRel with
  | erased => exact ⟨Word32.zero, rfl, .erased⟩
  | tagged p b => exact ⟨Word32.encodeImmediate p b, rfl, .tagged p b⟩
  | heap l a hMap hClass => exact ⟨a, rfl, .heap l a hMap hClass⟩
  | _ => simp [Spec.retains, Spec.ensure, Bind.bind, Except.bind] at hRet

private theorem specObjectRel_of_word32 {am : AddrMap} {w : Word32} {v : Spec.Value .bits32}
    (hRel : SpecValueRel am (.word32 w) v) (hNotScalar : ∀ s, v ≠ .scalar s) :
    SpecObjectRel am w v := by
  cases hRel with
  | erased => exact .erased
  | tagged p b => exact .tagged p b
  | heap l _ hMap hClass => exact .heap l w hMap hClass
  | _ => exact False.elim (hNotScalar _ rfl)

private theorem release_not_scalar {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hRel : Spec.release h v = .ok h') : ∀ s, v ≠ .scalar s := by
  intro s hEq; subst hEq
  simp [Spec.release, Spec.releaseAt] at hRel

private theorem fromUTF8?_stringUtf8Bytes (s : String) :
    String.fromUTF8? (ByteArray.mk (stringUtf8Bytes s).toArray) = some s := by
  have hBytes : ByteArray.mk (stringUtf8Bytes s).toArray = s.toByteArray := by
    cases s with
    | ofByteArray ba h =>
        cases ba with
        | mk data => rfl
  rw [hBytes]
  cases s with
  | ofByteArray ba h =>
      simp [String.fromUTF8?, h]

/-- Concrete inhabitant of `PanicCoreReporterLaw`: proves non-vacuity and exact
UTF-8 message recovery from `e.heapBefore`! -/
theorem panic_service_reporter_law (mod : Spec.Module) (tables : ClosureTables) (tgt : TargetOracle) :
    PanicCoreReporterLaw (panicServices tables) mod tables tgt := by
  constructor
  intro decl attr req runtime am sourceHeap retainedHeap nextHeap v msg defaultArg ptr message
    _ _ _ hArgs hRead hHeap hRelV hRelMsg hRet hRel
  obtain ⟨defaultWord, rfl, hObjV⟩ := specObjectRel_of_retains hRelV hRet
  have hObjMsg : SpecObjectRel am ptr msg :=
    specObjectRel_of_word32 hRelMsg (release_not_scalar hRel)
  obtain ⟨mid, hInc, hCurMid, hHeapMid⟩ := hHeap.inc_value hObjV hRet
  obtain ⟨finalMem, hDec, hCurFin, hHeapFin⟩ := hHeapMid.dec hObjMsg hRel
  constructor
  · refine ⟨finalMem, am, ?_, AddrMap.Extends.refl _, hHeapFin, .inl (by omega)⟩
    simp [panicServices, hArgs, ConcreteValue.toLaneValue, hInc, hDec, Bind.bind, Except.bind,
      pure, Except.pure]
  · simp [panicServices, ConcreteExternalRequest.event, hArgs, hRead, fromUTF8?_stringUtf8Bytes]

/-- Two panics with `"a"` vs `"b"` at the exact same address (`1024`) and unchanged
world (`0`) are now distinguished by `(panicServices tables).observe`. -/
theorem panic_service_distinguishes_same_address (tables : ClosureTables) (tgt : TargetOracle)
    (f : Name) :
    ∃ (tA tB : MemoryState) (a : Word32),
      a.value = MemoryState.initial.heapCursor ∧
      let zero : ConcreteValue := .word32 (Word32.encodeImmediate 0 (by decide))
      let req : ConcreteExternalRequest := {
        name := f, paramTypes := #[], resultType := .const `Nat [],
        paramKinds := #[], resultKind := .tobject,
        args := #[.word32 Word32.zero, zero.toLaneValue, .word32 a],
        isPanicCore := true }
      let eA := req.event tA 0 zero.toLaneValue 0
      let eB := req.event tB 0 zero.toLaneValue 0
      (panicServices tables).observe tgt eA = some (.report "a") ∧
      (panicServices tables).observe tgt eB = some (.report "b") ∧
      (panicServices tables).observe tgt eA ≠ (panicServices tables).observe tgt eB := by
  obtain ⟨tA, a, _, hAtA, _, hReadA⟩ := stringAt tables "a" (by decide)
  obtain ⟨tB, b, _, hAtB, _, hReadB⟩ := stringAt tables "b" (by decide)
  have hEqAB : a = b := by
    cases a; cases b; cases hAtA.trans hAtB.symm; rfl
  subst hEqAB
  let zero : ConcreteValue := .word32 (Word32.encodeImmediate 0 (by decide))
  let req : ConcreteExternalRequest := {
    name := f, paramTypes := #[], resultType := .const `Nat [],
    paramKinds := #[], resultKind := .tobject,
    args := #[.word32 Word32.zero, zero.toLaneValue, .word32 a],
    isPanicCore := true }
  have hObsA : (panicServices tables).observe tgt (req.event tA 0 zero.toLaneValue 0) =
      some (.report "a") := by
    simp [panicServices, req, ConcreteExternalRequest.event, hReadA, fromUTF8?_stringUtf8Bytes]
  have hObsB : (panicServices tables).observe tgt (req.event tB 0 zero.toLaneValue 0) =
      some (.report "b") := by
    simp [panicServices, req, ConcreteExternalRequest.event, hReadB, fromUTF8?_stringUtf8Bytes]
  refine ⟨tA, tB, a, hAtA, hObsA, hObsB, ?_⟩
  rw [hObsA, hObsB]
  intro hEq
  exact absurd (Observed.report.inj (Option.some.inj hEq)) (by decide)

/-- Concrete public-call `HostServices`: recovers the oracle's exact optional
observation by re-querying `tgt` with `e.heapBefore` and `e.worldBefore`. -/
def publicServices : HostServices where
  externals tgt := externalImplOfOracle tgt
  observe tgt e :=
    match tgt e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore e.worldBefore with
    | .ok _ _ _ obs => obs
    | _ => none
  trap _ _ store := .goesWrong store.host.runtime.trace
  failed _ _ _ _ _ _ h := by cases h

/-- `publicServices` unconditionally satisfies `ExternalOracleObservationLaw` for
every `TargetOracle`! -/
theorem public_service_observer_law (tgt : TargetOracle) :
    ExternalOracleObservationLaw publicServices tgt := by
  intro request runtime value heap world obs reply
  simp [publicServices, ConcreteExternalRequest.event, reply]

/-- Two public calls with `"a"` vs `"b"` at the exact same address (`1024`) and
world (`0`) produce distinct observations via `publicServices.observe`. -/
theorem public_service_distinguishes_same_address (tables : ClosureTables)
    (f : Name) (oA oB : Observed) (hNe : oA ≠ oB) :
    ∃ (tA tB : MemoryState) (a : Word32) (tgt : TargetOracle),
      a.value = MemoryState.initial.heapCursor ∧
      let zero : ConcreteValue := .word32 (Word32.encodeImmediate 0 (by decide))
      let req : ConcreteExternalRequest := {
        name := f, paramTypes := #[], resultType := .const `Nat [],
        paramKinds := #[], resultKind := .tobject,
        args := #[.word32 a], isPanicCore := false }
      let eA := req.event tA 0 zero.toLaneValue 0
      let eB := req.event tB 0 zero.toLaneValue 0
      ExternalOracleObservationLaw publicServices tgt ∧
      publicServices.observe tgt eA = some oA ∧
      publicServices.observe tgt eB = some oB ∧
      publicServices.observe tgt eA ≠ publicServices.observe tgt eB := by
  obtain ⟨tA, a, _, hAtA, _, hReadA⟩ := stringAt tables "a" (by decide)
  obtain ⟨tB, b, _, hAtB, _, hReadB⟩ := stringAt tables "b" (by decide)
  have hEqAB : a = b := by
    cases a; cases b; cases hAtA.trans hAtB.symm; rfl
  subst hEqAB
  let zero : ConcreteValue := .word32 (Word32.encodeImmediate 0 (by decide))
  let req : ConcreteExternalRequest := {
    name := f, paramTypes := #[], resultType := .const `Nat [],
    paramKinds := #[], resultKind := .tobject,
    args := #[.word32 a], isPanicCore := false }
  let tgt : TargetOracle := fun _ args mem w =>
    match args.toList with
    | [.word32 ptr] =>
        match readStringPayload mem ptr with
        | .ok bytes =>
            if bytes == stringUtf8Bytes "a" then .ok zero mem w (some oA)
            else if bytes == stringUtf8Bytes "b" then .ok zero mem w (some oB)
            else .ok zero mem w none
        | .error _ => .ok zero mem w none
    | _ => .ok zero mem w none
  have hNeAB : stringUtf8Bytes "b" ≠ stringUtf8Bytes "a" := by decide
  have hObsA : publicServices.observe tgt (req.event tA 0 zero.toLaneValue 0) = some oA := by
    simp [publicServices, req, ConcreteExternalRequest.event, tgt, hReadA, ConcreteValue.ofLaneValue]
  have hObsB : publicServices.observe tgt (req.event tB 0 zero.toLaneValue 0) = some oB := by
    simp [publicServices, req, ConcreteExternalRequest.event, tgt, hReadB, hNeAB, ConcreteValue.ofLaneValue]
  refine ⟨tA, tB, a, tgt, hAtA, public_service_observer_law tgt, hObsA, hObsB, ?_⟩
  rw [hObsA, hObsB]
  intro hEq
  exact hNe (Option.some.inj hEq)

/-- The same host dispatches both kinds of request. The reporter reads
the pre-call heap. The ordinary path replays the oracle on the original
arguments and world. -/
def unifiedHostedServices (tables : ClosureTables) : HostServices where
  externals tgt := {
    call := fun req runtime =>
      if req.isPanicCore then
        match req.args.toList with
        | [.word32 _, .word32 defaultWord, .word32 ptr] => do
            let mid ← incrementReference runtime.heap defaultWord 1 true
            let finalMem ← decrementReferenceOnce mid ptr true tables.descriptors
            return { value := .word32 defaultWord, heap := finalMem, world := runtime.world }
        | _ => .error (.source (.malformed "invalid panicCore arguments"))
      else
        match ExternalOracleReply tgt req runtime with
        | .ok value heap world _ => .ok { value := value.toLaneValue, heap, world }
        | .refuse reason => .error (.source (.externalFailure req.name reason))
        | .panic message => .error (.source (.malformed message))
        | .exhausted witness => .error (.hostExhausted witness) }
  observe tgt e :=
    if e.isPanicCore then
      match e.args.toList with
      | [.word32 _, _, .word32 ptr] =>
          match readStringPayload e.heapBefore ptr with
          | .ok bytes => (String.fromUTF8? (ByteArray.mk bytes.toArray)).map Observed.report
          | .error _ => none
      | _ => none
    else
      match tgt e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore e.worldBefore with
      | .ok _ _ _ obs => obs
      | _ => none
  trap _ _ store :=
    match store.host.failure? with
    | some (.runtime (.source (.runtime (.externalFailure name reason)))) =>
        .definedFail store.host.runtime.trace store.host.runtime.world (.externalRefusal name reason)
    | some (.runtime (.source (.runtime (.malformed message)))) =>
        .definedFail store.host.runtime.trace store.host.runtime.world (.panic message)
    | _ => .goesWrong store.host.runtime.trace
  failed _ _ store _ _ _ h := by
    split at h <;> cases h

/-- `unifiedHostedServices` satisfies the panicCore reporter law for every request
tagged with `req.isPanicCore = true` (which `Fir.Wasm.externalImport` sets whenever
`Spec.isPanicCore decl.name attr = true`). -/
theorem unified_panic_reporter_step (tables : ClosureTables) (tgt : TargetOracle)
    (req : ConcreteExternalRequest) (runtime : ConcreteRuntimeState) (am : AddrMap)
    (sourceHeap retainedHeap nextHeap : Spec.Heap .bits32)
    (v msg : Spec.Value .bits32) (defaultArg : ConcreteValue) (ptr : Word32) (message : String)
    (hFlag : req.isPanicCore = true)
    (hArgs : req.args = #[.word32 Word32.zero, defaultArg.toLaneValue, .word32 ptr])
    (hRead : readStringPayload runtime.heap ptr = .ok (stringUtf8Bytes message))
    (hHeap : HeapRel tables sourceHeap runtime.heap am)
    (hRelV : SpecValueRel am defaultArg v)
    (hRelMsg : SpecValueRel am (.word32 ptr) msg)
    (hRet : Spec.retains sourceHeap v = .ok retainedHeap)
    (hRel : Spec.release retainedHeap msg = .ok nextHeap) :
    (∃ mem am',
      ((unifiedHostedServices tables).externals tgt).call req runtime =
        .ok { value := defaultArg.toLaneValue, heap := mem, world := runtime.world } ∧
      am.Extends am' ∧
      HeapRel tables nextHeap mem am' ∧
      mem.heapCursor ≤ runtime.heap.heapCursor) ∧
    (unifiedHostedServices tables).observe tgt
      (req.event runtime.heap runtime.world defaultArg.toLaneValue runtime.world) =
      some (.report message) := by
  obtain ⟨defaultWord, rfl, hObjV⟩ := specObjectRel_of_retains hRelV hRet
  have hObjMsg : SpecObjectRel am ptr msg :=
    specObjectRel_of_word32 hRelMsg (release_not_scalar hRel)
  obtain ⟨mid, hInc, hCurMid, hHeapMid⟩ := hHeap.inc_value hObjV hRet
  obtain ⟨finalMem, hDec, hCurFin, hHeapFin⟩ := hHeapMid.dec hObjMsg hRel
  constructor
  · refine ⟨finalMem, am, ?_, AddrMap.Extends.refl _, hHeapFin, by omega⟩
    simp [unifiedHostedServices, hFlag, hArgs, ConcreteValue.toLaneValue, hInc, hDec,
      Bind.bind, Except.bind, pure, Except.pure]
  · simp [unifiedHostedServices, ConcreteExternalRequest.event, hFlag, hArgs, hRead,
      fromUTF8?_stringUtf8Bytes]

/-- An ordinary successful call can be replayed from its event alone. -/
theorem unified_ordinary_ok_step (tables : ClosureTables) (tgt : TargetOracle)
    (req : ConcreteExternalRequest) (runtime : ConcreteRuntimeState)
    (value : ConcreteValue) (heap : MemoryState) (world : Nat) (obs : Option Observed)
    (hFlag : req.isPanicCore = false)
    (hReply : tgt req.name (req.args.map ConcreteValue.ofLaneValue) runtime.heap runtime.world =
      .ok value heap world obs) :
    ((unifiedHostedServices tables).externals tgt).call req runtime =
      .ok { value := value.toLaneValue, heap, world } ∧
    (unifiedHostedServices tables).observe tgt
      (req.event runtime.heap runtime.world value.toLaneValue world) = obs := by
  simp [unifiedHostedServices, ExternalOracleReply, ConcreteExternalRequest.event, hFlag, hReply]

/-- The concrete call preserves the difference between an ordinary panic,
a refusal and an exhausted oracle, even if all strings coincide. This checks
the service's failure encoding. Trap classification is a separate step. -/
theorem unified_ordinary_failure_steps (tables : ClosureTables) (tgt : TargetOracle)
    (req : ConcreteExternalRequest) (runtime : ConcreteRuntimeState)
    (hFlag : req.isPanicCore = false) :
    let reply := ExternalOracleReply tgt req runtime
    let called := ((unifiedHostedServices tables).externals tgt).call req runtime
    (∀ reason, reply = .refuse reason →
      called = .error (.source (.externalFailure req.name reason))) ∧
    (∀ message, reply = .panic message →
      called = .error (.source (.malformed message))) ∧
    (∀ witness, reply = .exhausted witness →
      called = .error (.hostExhausted witness)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> intro _ hReply <;>
    simp [unifiedHostedServices, hFlag, hReply]

private def stackLimit : ExhaustionWitness :=
  ⟨.callStack, "push", 17, 2, 1, by decide⟩

private def codeLimit : ExhaustionWitness :=
  ⟨.tableOrCode, "extend", 29, 7, 3, by decide⟩

private def refusedByLimit (limit : ExhaustionWitness) : TargetOracle :=
  fun _ _ _ _ => .exhausted limit

/-- The two limits survive the service boundary as distinct errors. -/
theorem different_limits (tables : ClosureTables) (req : ConcreteExternalRequest)
    (runtime : ConcreteRuntimeState) (hFlag : req.isPanicCore = false) :
    stackLimit.kind ≠ codeLimit.kind ∧
    ((unifiedHostedServices tables).externals (refusedByLimit stackLimit)).call req runtime ≠
      ((unifiedHostedServices tables).externals (refusedByLimit codeLimit)).call req runtime := by
  have distinct : stackLimit ≠ codeLimit := by
    intro h
    exact (show stackLimit.kind ≠ codeLimit.kind by decide) (congrArg ExhaustionWitness.kind h)
  exact ⟨by decide, by simp [unifiedHostedServices, hFlag, ExternalOracleReply, refusedByLimit,
    distinct]⟩

/-- The oracle's witness reaches the classifier intact. Only the location of
the call in the enclosing interpreter can change. -/
theorem external_limit_observed (oracle : TargetOracle) (req : ConcreteExternalRequest)
    (store : Wasm.Store Host) (witness : ExhaustionWitness) (time : Nat)
    (fallback : Nat → Wasm.Store Host → HostedOutcome)
    (reply : ExternalOracleReply oracle req store.host.runtime = .exhausted witness) :
    (externalImplOfOracle oracle).call req store.host.runtime = .error (.hostExhausted witness) ∧
    ∀ (err : ConcreteError),
      (externalImplOfOracle oracle).call req store.host.runtime = .error err →
      classifyHeapTrap (viewEvents id) fallback time
          {store with host.failure? := some (.runtime err.toTrap)} =
        .exhausted store.host.runtime.trace store.host.runtime.world
          {witness with stepIndex := time} := by
  have call : (externalImplOfOracle oracle).call req store.host.runtime =
      .error (.hostExhausted witness) := by
    simp [externalImplOfOracle, reply]
  refine ⟨call, ?_⟩
  intro err h
  cases Except.error.inj (call.symm.trans h)
  rfl

#print axioms external_limit_observed
#print axioms different_limits

/-- The declaration name alone cannot distinguish the two protocols.
The production ABI classifier preserves the relevant external attribute. -/
theorem same_name_distinct_attribute_guard (tables : ClosureTables) (tgt : TargetOracle) :
    let sameName : Name := `sameNameExtern
    let objExpr : Expr := Lean.Compiler.LCNF.ImpureType.tobject
    let p0 : Spec.Param := ⟨⟨`p0⟩, `p0, Lean.Compiler.LCNF.ImpureType.erased, false⟩
    let p1 : Spec.Param := ⟨⟨`p1⟩, `p1, objExpr, true⟩
    let p2 : Spec.Param := ⟨⟨`p2⟩, `p2, objExpr, false⟩
    let panicAttr : ExternAttrData := { entries := [.standard `c "lean_panic_fn_borrowed"] }
    let ordAttr : ExternAttrData := { entries := [.standard `c "my_ordinary_c_fn"] }
    let declPanic : Spec.Decl := {
      name := sameName, levelParams := [], type := objExpr,
      params := #[p0, p1, p2], value := .extern panicAttr,
      inlineAttr? := none }
    let declOrd : Spec.Decl := {
      name := sameName, levelParams := [], type := objExpr,
      params := #[p0, p1, p2], value := .extern ordAttr,
      inlineAttr? := none }
    Spec.isPanicCore sameName panicAttr = true ∧
    Spec.isPanicCore sameName ordAttr = false ∧
    ∃ (impPanic impOrd : Fir.Wasm.Import) (typesPanic typesOrd : ExternalTypes),
      Fir.Wasm.externalImport declPanic = .ok impPanic ∧
      Fir.Wasm.externalImport declOrd = .ok impOrd ∧
      impPanic.externalTypes? = some typesPanic ∧
      impOrd.externalTypes? = some typesOrd ∧
      typesPanic.isPanicCore = true ∧
      typesOrd.isPanicCore = false ∧
      ∀ (args : Array LaneValue) (runtime : ConcreteRuntimeState)
        (am : AddrMap) (sourceHeap retainedHeap nextHeap : Spec.Heap .bits32)
        (v msg : Spec.Value .bits32) (defaultArg : ConcreteValue) (ptr : Word32) (message : String),
        let reqPanic := concreteExternalRequest
          (externalOperationOfImport sameName typesPanic impPanic) .tobject args
        let reqOrd := concreteExternalRequest
          (externalOperationOfImport sameName typesOrd impOrd) .tobject args
        reqPanic.name = reqOrd.name ∧
        (args = #[.word32 Word32.zero, defaultArg.toLaneValue, .word32 ptr] →
          readStringPayload runtime.heap ptr = .ok (stringUtf8Bytes message) →
          HeapRel tables sourceHeap runtime.heap am →
          SpecValueRel am defaultArg v →
          SpecValueRel am (.word32 ptr) msg →
          Spec.retains sourceHeap v = .ok retainedHeap →
          Spec.release retainedHeap msg = .ok nextHeap →
          (unifiedHostedServices tables).observe tgt
            (reqPanic.event runtime.heap runtime.world defaultArg.toLaneValue runtime.world) =
            some (.report message)) ∧
        (∀ value heap world obs,
          tgt sameName (args.map ConcreteValue.ofLaneValue) runtime.heap runtime.world =
            .ok value heap world obs →
          ((unifiedHostedServices tables).externals tgt).call reqOrd runtime =
            .ok { value := value.toLaneValue, heap, world } ∧
          (unifiedHostedServices tables).observe tgt
            (reqOrd.event runtime.heap runtime.world value.toLaneValue world) = obs) := by
  dsimp only
  have hIsP : Spec.isPanicCore `sameNameExtern { entries := [.standard `c "lean_panic_fn_borrowed"] } = true := by
    decide
  have hNotP : Spec.isPanicCore `sameNameExtern { entries := [.standard `c "my_ordinary_c_fn"] } = false := by
    decide
  have hSig : ExternalTypes.signature {
      params := #[Lean.Compiler.LCNF.ImpureType.erased, Lean.Compiler.LCNF.ImpureType.tobject,
        Lean.Compiler.LCNF.ImpureType.tobject],
      result := Lean.Compiler.LCNF.ImpureType.tobject } =
      .ok { params := #[.erased, .tobject, .tobject], results := #[.tobject] } := rfl
  let typesPanic : ExternalTypes := {
    params := #[Lean.Compiler.LCNF.ImpureType.erased, Lean.Compiler.LCNF.ImpureType.tobject,
      Lean.Compiler.LCNF.ImpureType.tobject],
    result := Lean.Compiler.LCNF.ImpureType.tobject,
    isPanicCore := true }
  let typesOrd : ExternalTypes := {
    params := #[Lean.Compiler.LCNF.ImpureType.erased, Lean.Compiler.LCNF.ImpureType.tobject,
      Lean.Compiler.LCNF.ImpureType.tobject],
    result := Lean.Compiler.LCNF.ImpureType.tobject,
    isPanicCore := false }
  let sig : Signature := { params := #[.erased, .tobject, .tobject], results := #[.tobject] }
  let impPanic : Fir.Wasm.Import := {
    key := .external `sameNameExtern, moduleName := "lean.extern",
    itemName := Symbol.spelling `sameNameExtern, signature := sig,
    externalTypes? := some typesPanic }
  let impOrd : Fir.Wasm.Import := {
    key := .external `sameNameExtern, moduleName := "lean.extern",
    itemName := Symbol.spelling `sameNameExtern, signature := sig,
    externalTypes? := some typesOrd }
  refine ⟨hIsP, hNotP, impPanic, impOrd, typesPanic, typesOrd, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp [Fir.Wasm.externalImport, hSig, hIsP, typesPanic, impPanic, sig,
      Bind.bind, Except.bind, pure, Except.pure]
  · simp [Fir.Wasm.externalImport, hSig, hNotP, typesOrd, impOrd, sig,
      Bind.bind, Except.bind, pure, Except.pure]
  · intro args runtime am sourceHeap retainedHeap nextHeap v msg defaultArg ptr message
    refine ⟨rfl, ?_, ?_⟩
    · intro hArgs hRead hHeap hRelV hRelMsg hRet hRel
      exact (unified_panic_reporter_step tables tgt _ runtime am sourceHeap retainedHeap nextHeap
        v msg defaultArg ptr message rfl hArgs hRead hHeap hRelV hRelMsg hRet hRel).2
    · intro value heap world obs hReply
      exact unified_ordinary_ok_step tables tgt _ runtime value heap world obs rfl hReply

#print axioms panic_service_reporter_law
#print axioms panic_service_distinguishes_same_address
#print axioms public_service_observer_law
#print axioms public_service_distinguishes_same_address
#print axioms unified_panic_reporter_step
#print axioms unified_ordinary_ok_step
#print axioms unified_ordinary_failure_steps
#print axioms same_name_distinct_attribute_guard

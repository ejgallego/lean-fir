import FirBlueprint.Targets.ExceptBind
import FirBlueprint.Targets.NatAddCompilation
import FirBlueprint.Targets.NatAddValidatedModule
import Fir.Wasm.Emit.ResidentLinker
import FirTalos.ConcreteResidentNat
import FirTalos.ConcreteResolver

/-!
# Resident-linked execution of the Nat.add capture

The kernel proof takes successful production link and adaptation equations
and the linked export's physical shape. In this revision,
`ResidentRelease.specializeCheckedDecrementInstructions` and the numeric
linker's instruction rewrites are opaque partial definitions. The kernel
has no equations for reducing them on the captured body. The executable
check at the end runs the actual lowering, linker, adapter and export on
20 and 22. It contributes no premise to the kernel proof.
-/

set_option autoImplicit false

open private validationExternals from Fir.Validation.LCNF
open private checkPostconditions from Fir.Wasm.Emit.ResidentLinker

namespace FirBlueprint.Targets

open Lean Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Correctness
open FirTalos.Concrete (Host)

/-- The production available-policy closes this capture's retained external
and exports the entry with the resident allocator interface. -/
def natAddResidentPolicy (symbolic : Fir.Wasm.Module) : ResidentLinker.Policy :=
  ResidentLinker.closedApplicationAvailablePolicy symbolic #[``sourceNatAdd]

/-- A successful production link validates its result and closes every
function import. The result also owns the resident linear memory. -/
theorem natAddResidentLinkPostconditions
    {symbolic linked : Fir.Wasm.Module}
    (linkedOk : ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic =
      .ok linked) :
    validateModule linked = .ok () ∧ linked.imports = #[] ∧
      linked.memory = some ResidentRuntime.residentMemory := by
  have checked : checkPostconditions (natAddResidentPolicy symbolic) linked = .ok () := by
    unfold ResidentLinker.linkModule at linkedOk
    obtain ⟨_, _, linkedOk⟩ := exceptBindOk linkedOk
    cases valid : validateModule symbolic with
    | error err => simp only [valid] at linkedOk; cases linkedOk
    | ok value =>
      cases value
      simp only [valid] at linkedOk
      obtain ⟨_, _, linkedOk⟩ := exceptBindOk linkedOk
      have releases : (natAddResidentPolicy symbolic).steps.contains .releases = true := by
        cases getTag : symbolic.runtimeOperations.contains RuntimeOp.getTag <;>
          cases isShared : symbolic.runtimeOperations.contains RuntimeOp.isShared <;>
          simp [natAddResidentPolicy, ResidentLinker.closedApplicationAvailablePolicy,
            ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
            show (ResidentLinker.Step.releases == .releases) = true from rfl]
      simp only [releases, ↓reduceIte] at linkedOk
      split at linkedOk
      · simp only [natAddResidentPolicy, ResidentLinker.closedApplicationAvailablePolicy,
          Bool.false_eq_true, ↓reduceIte] at linkedOk
        obtain ⟨_, _, linkedOk⟩ := exceptBindOk linkedOk
        obtain ⟨_, _, linkedOk⟩ := exceptBindOk linkedOk
        obtain ⟨_, checked, same⟩ := exceptBindOk linkedOk
        cases same
        exact checked
      · cases linkedOk
  unfold checkPostconditions at checked
  cases valid : validateModule linked with
  | error err => simp only [valid] at checked; cases checked
  | ok value =>
    cases value
    simp only [valid, natAddResidentPolicy, ResidentLinker.closedApplicationAvailablePolicy,
      Bool.true_and] at checked
    split at checked
    · cases checked
    next memory =>
      split at checked
      · cases checked
      next imports =>
        refine ⟨rfl, ?_, ?_⟩
        · exact Array.isEmpty_iff.mp (by simpa using imports)
        · have same : (linked.memory == some ResidentRuntime.residentMemory) = true := by
            simpa [bne] using Bool.eq_false_of_not_eq_true memory
          cases found : linked.memory with
          | none => simp [found] at same
          | some decl =>
            rw [found] at same
            rcases decl with ⟨pagesMin, pagesMax, exportName⟩
            change ((pagesMin == 1) && ((pagesMax == none) &&
              (exportName == some "memory"))) = true at same
            simpa [ResidentRuntime.residentMemory] using same

/-- Physical entry shape with the two cold branches exposed. The immediate
arm is inlined by the production policy before the resident fallback call. -/
def natAddResidentEntry (nonImmediate overflow : Wasm.Program) : Wasm.Function := {
  params := [.i32, .i32]
  locals := [.i32, .i32, .i32, .i32, .i32]
  results := [.i32]
  body :=
    [.localGet 0, .localGet 1, .localSet 4, .localSet 3] ++
    FirTalos.Concrete.ResidentPrimitives.immediateNaturalPairTest 3 4 ++
    [.iff 0 0
      (FirTalos.Concrete.ResidentPrimitives.immediateNaturalPayload 3 ++
       FirTalos.Concrete.ResidentPrimitives.immediateNaturalPayload 4 ++
       [.add, .localSet 5, .localGet 5, .const 2147483648, .ltU,
        .iff 0 0
          [.localGet 5, .extendUI32, .constI64 1, .shlI64, .constI64 1,
            .orI64, .wrapI64, .localSet 6]
          overflow])
      nonImmediate,
     .localGet 6, .localSet 2, .localGet 2, .ret] }

/-- The canonical i32 representation of an immediate natural. -/
def natAddImmediateWord (n : Nat) (fits : n ≤ maxImmediatePayload) : Wasm.Value :=
  .i32 (UInt32.ofNat (Word32.encodeImmediate n fits).value)

private theorem inlineBoxImmediate (n : Nat) (fits : n ≤ maxImmediatePayload) :
    UInt32.ofNat (((UInt64.ofNat (UInt32.ofNat n).toNat <<< (1 % 64)) ||| 1).toNat %
      2 ^ 32) = UInt32.ofNat (Word32.encodeImmediate n fits).value := by
  have n32 : n < UInt32.size := by
    simp [maxImmediatePayload, UInt32.size] at fits ⊢
    omega
  have shifted64 : n * 2 < 2 ^ 64 := by
    change n * 2 < 18446744073709551616
    unfold maxImmediatePayload at fits
    omega
  have bit : n * 2 ||| 1 = n * 2 + 1 := by
    simpa [Nat.mul_comm] using
      (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) n).symm
  have encoded32 : n * 2 + 1 < 2 ^ 32 := by
    change n * 2 + 1 < 4294967296
    unfold maxImmediatePayload at fits
    omega
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
    UInt32.toNat_ofNat_of_lt' n32,
    show (1 % 64 : UInt64).toNat % 64 = 1 from rfl,
    show (1 : UInt64).toNat = 1 from rfl, Nat.shiftLeft_eq,
    show 2 ^ 1 = 2 from rfl, Word32.encodeImmediate,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (by decide)) shifted64),
    Nat.mod_eq_of_lt shifted64, bit, Nat.mod_eq_of_lt encoded32]

/-- The inlined addition depends on neither the cold branches nor
the type index attached by the binary decoder. -/
private theorem natAddImmediateBody
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host} (nonImmediate overflow : Wasm.Program)
    (typeIdx : Option Nat)
    (left right : Nat) (sumFits : left + right ≤ maxImmediatePayload) :
    let f := { natAddResidentEntry nonImmediate overflow with typeIdx }
    let args := [natAddImmediateWord right (by omega), natAddImmediateWord left (by omega)]
    Wasm.wp module f.body
      (FunctionBodyPost f args (fun final values => final = store ∧
        values = [natAddImmediateWord (left + right) sumFits]))
      store (f.toLocals (args.take f.numParams).reverse) env := by
  have leftFits : left ≤ maxImmediatePayload := by omega
  have rightFits : right ≤ maxImmediatePayload := by omega
  have leftTag : 1 &&& UInt32.ofNat (Word32.encodeImmediate left leftFits).value = 1 := by
    rw [UInt32.and_comm, Word32.encodeImmediate_and_one]
  have rightTag : 1 &&& UInt32.ofNat (Word32.encodeImmediate right rightFits).value = 1 := by
    rw [UInt32.and_comm, Word32.encodeImmediate_and_one]
  have leftDecode := Word32.encodeImmediate_shr_one left leftFits
  have rightDecode := Word32.encodeImmediate_shr_one right rightFits
  have sumLt : UInt32.ofNat (left + right) < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt']
    · change left + right < 2147483648
      unfold maxImmediatePayload at sumFits
      omega
    · change left + right < 4294967296
      unfold maxImmediatePayload at sumFits
      omega
  intro f args
  simp only [f, args, natAddResidentEntry, Wasm.Function.numParams, Wasm.Function.toLocals,
    Wasm.ValueType.zero, List.map_cons, List.map_nil, natAddImmediateWord,
    FirTalos.Concrete.ResidentPrimitives.immediateNaturalPairTest,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.wp_const_cons,
    Wasm.wp_and_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceLT, ↓reduceIte, leftTag, rightTag]
  apply Wasm.wp_iff_cons (c := 1) rfl
  rw [ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
  simp only [FirTalos.Concrete.ResidentPrimitives.immediateNaturalPayload,
    List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons,
    Wasm.wp_shrU_cons, show (1 % 32 : UInt32) = 1 from rfl,
    Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get,
    Wasm.Locals.set?, List.length_cons, List.length_nil, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceLT, ↓reduceIte, leftDecode, rightDecode,
    FirTalos.Concrete.ResidentNat.uint32_ofNat_add_comm left right, ite_eq_left sumLt]
  apply Wasm.wp_iff_cons (c := 1) rfl
  rw [ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
  simp [Wasm.Function.numParams, FunctionBodyPost]
  simpa using inlineBoxImmediate (left + right) sumFits

/-- On immediate inputs whose sum also fits, the inlined caller completes
without consulting either cold branch or touching the store. -/
private theorem natAddResidentEntryTerminates
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host} {entry : Nat} {nonImmediate overflow : Wasm.Program}
    (noImport : module.imports[entry]? = none)
    (found : module.funcs[entry - module.imports.length]? =
      some (natAddResidentEntry nonImmediate overflow))
    (left right : Nat) (sumFits : left + right ≤ maxImmediatePayload) :
    Wasm.TerminatesWith env module entry store
      [natAddImmediateWord right (by omega), natAddImmediateWord left (by omega)]
      (fun final values => final = store ∧
        values = [natAddImmediateWord (left + right) sumFits]) := by
  apply terminatesWith_of_wp_body_at noImport found
  exact natAddImmediateBody nonImmediate overflow none left right sumFits

/-- The immediate source representation, paired with `natAddImmediateWord`
on the Wasm side. -/
def natAddTaggedValue (n : Nat) : Value :=
  .object (.tagged (UInt64.ofNat n))

private theorem immediateLtUInt64 {n : Nat} (fits : n ≤ maxImmediatePayload) :
    n < UInt64.size := by
  change n < 18446744073709551616
  unfold maxImmediatePayload at fits
  omega

private theorem natAddTaggedArgument (runtime : RuntimeState) (n : Nat)
    (fits : n ≤ maxImmediatePayload) :
    NatArgument runtime (natAddTaggedValue n) n := by
  simpa only [natAddTaggedValue, UInt64.toNat_ofNat_of_lt' (immediateLtUInt64 fits)] using
    (NatArgument.tagged (before := runtime) (UInt64.ofNat n))

private theorem natAddTaggedResult (runtime : RuntimeState) (left right : Nat)
    (sumFits : left + right ≤ maxImmediatePayload) :
    literal runtime (.nat (left + right)) =
      (runtime, natAddTaggedValue (left + right)) := by
  have sourceFits : left + right ≤ maxTaggedPayload := by
    unfold maxImmediatePayload at sumFits
    unfold maxTaggedPayload
    omega
  simp [literal, sourceFits, natAddTaggedValue]

/-- The captured source program returns the canonical tagged sum and keeps
its heap. The observation retains the source interpreter's external event. -/
theorem natAddResidentSourceObservation (runtime : RuntimeState) (left right : Nat)
    (sumFits : left + right ≤ maxImmediatePayload) :
    ∃ observation,
      ExecEvaluates validationExternals
        (initialState natAddProgram natAddDeclaration.name
          #[natAddTaggedValue left, natAddTaggedValue right] runtime) observation ∧
      observation.outcome = .returned (natAddTaggedValue (left + right)) ∧
      observation.heap = runtime.heap := by
  obtain ⟨steps, done, _⟩ :=
    natAddCapturedExecution runtime (natAddTaggedValue left) (natAddTaggedValue right)
      left right (natAddTaggedArgument runtime left (by omega))
      (natAddTaggedArgument runtime right (by omega))
  refine ⟨_, ⟨5, _, steps, done⟩, ?_, ?_⟩
  · simp [observe, natAddCapturedFinalValue, natAddTaggedResult runtime left right sumFits]
  · simp [observe, natAddCapturedFinalState, natAddCapturedFinalRuntime,
      FirTalos.Concrete.semanticNaturalExternalResponse,
      natAddTaggedResult runtime left right sumFits]

/-- With no active data segments, the adapted resident instance starts with the
allocator's one-page zero memory, its checked frontier initializer, and a concrete
empty heap related to the initial source runtime. The host contains the rejecting default. -/
theorem natAddResidentLinkedInitial
    {symbolic linked : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    (linkedOk : ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic =
      .ok linked)
    (adapted : FirTalos.adapt linked = .ok target)
    (noData : linked.dataSegments = #[])
    (frontier : target.wasmModule.globals[0]?.map Wasm.GlobalDecl.init =
      some (.i32 (UInt32.ofNat heapBase))) :
    let store := FirTalos.Concrete.initialStore linked target.wasmModule
    store.host.externals = FirTalos.Concrete.rejectExternalImpl ∧
    FirTalos.Concrete.ResidentAllocatorRel store.host.runtime.heap store 0 ∧
    ConcreteRuntimeRel store.host.runtime
      (initialWitness linked.closureDispatch linked.closureDescriptors) ({} : RuntimeState) := by
  obtain ⟨_, _, memory⟩ := natAddResidentLinkPostconditions linkedOk
  obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout adapted
  refine ⟨rfl, FirTalos.Concrete.ResidentAllocatorRel.initial ?_ ?_,
    ConcreteRuntimeRel.moduleInitial linked.closureDispatch linked.closureDescriptors
      (FirTalos.Concrete.cacheDeclarations linked)⟩
  · rw [layout, memory, noData]
    rfl
  · simpa only [FirTalos.Concrete.initialStore, Wasm.Module.initialStore, List.getElem?_map]
      using frontier

/-- Production linking and adaptation supply a validated, import-free module.
Given the physical shape of its named export, the immediate arm returns the
canonical word of the value observed by the source interpreter and keeps the
entire Wasm store. The physical shape remains an explicit premise because
this base's linker uses opaque partial rewrites. -/
theorem natAddResidentLinkedPreservation
    {symbolic linked : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    (lowered : lowerSupported natAddProgram = .ok symbolic)
    (linkedOk : ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic =
      .ok linked)
    (adapted : FirTalos.adapt linked = .ok target)
    (entryShape : ∃ entry nonImmediate overflow,
      target.wasmModule.findExport natAddDeclaration.name.toString = some entry ∧
      target.wasmModule.funcs[entry]? = some (natAddResidentEntry nonImmediate overflow))
    (runtime : RuntimeState) (left right : Nat)
    (sumFits : left + right ≤ maxImmediatePayload)
    {observation : Observation} {value : Value}
    (evaluated : ExecEvaluates validationExternals
      (initialState natAddProgram natAddDeclaration.name
        #[natAddTaggedValue left, natAddTaggedValue right] runtime) observation)
    (returned : observation.outcome = .returned value) :
    validateModule symbolic = .ok () ∧ validateModule linked = .ok () ∧
    linked.imports = #[] ∧ target.wasmModule.imports = [] ∧
    value = natAddTaggedValue (left + right) ∧ observation.heap = runtime.heap ∧
    ∃ entry, target.wasmModule.findExport natAddDeclaration.name.toString = some entry ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) target.wasmModule entry
        (FirTalos.Concrete.initialStore linked target.wasmModule)
        [natAddImmediateWord right (by omega), natAddImmediateWord left (by omega)]
        (fun final values =>
          final = FirTalos.Concrete.initialStore linked target.wasmModule ∧
          values = [natAddImmediateWord (left + right) sumFits]) := by
  obtain ⟨entry, nonImmediate, overflow, exported, found⟩ := entryShape
  obtain ⟨valid, zeroImports, _⟩ := natAddResidentLinkPostconditions linkedOk
  obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout adapted
  have emptyImports : target.wasmModule.imports = [] := by simp [layout, zeroImports]
  obtain ⟨expected, ⟨steps, final, run, done⟩, outcome, heap⟩ :=
    natAddResidentSourceObservation runtime left right sumFits
  obtain ⟨steps', final', run', done'⟩ := evaluated
  have finalEq := ExecSteps.final_eq_of_done run done run' done'
  have observationEq : expected = observation :=
    ExecResult.done.inj (done.symm.trans (finalEq ▸ done'))
  subst observation
  have inputValid :=
    (natAddValidateModuleIffCacheEmptyOfCanonicalAbi lowered abiKind?_tobject).2 natAddCacheEmpty
  refine ⟨inputValid, valid, zeroImports, emptyImports,
    Outcome.returned.inj (returned.symm.trans outcome), heap, entry, exported, ?_⟩
  exact natAddResidentEntryTerminates (by simp [emptyImports])
    (by simpa [emptyImports] using found) left right sumFits

-- Exercise the production pipeline on the kernel-checked capture read back
-- as data. This build-time check adds no logical axiom.
open Lean.Elab.Command in
run_cmd do
  let program ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``natAddProgram
  let .ok symbolic := lowerSupported program
    | throwError "resident Nat.add: captured program failed lowering"
  let .ok linked := ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic
    | throwError "resident Nat.add: production linking failed"
  unless linked.imports.isEmpty do
    throwError "resident Nat.add: {linked.imports.size} symbolic imports remain"
  let .ok target := FirTalos.adapt linked
    | throwError "resident Nat.add: Talos adaptation failed"
  let module := target.wasmModule
  unless module.imports.isEmpty do
    throwError "resident Nat.add: {module.imports.length} Talos imports remain"
  let some entry := module.findExport (``sourceNatAdd).toString
    | throwError "resident Nat.add: adapted entry export is absent"
  let store := FirTalos.Concrete.initialStore linked module
  unless store.mem.pages == 1 &&
      store.globals.globals[0]? == some (.i32 (UInt32.ofNat heapBase)) do
    throwError "resident Nat.add: resident memory or allocator frontier is uninitialized"
  match Wasm.run 64 module entry store
      [natAddImmediateWord 22 (by decide), natAddImmediateWord 20 (by decide)]
      Wasm.HostEnv.empty with
  | .Success [.i32 85] _ => pure ()
  | _ => throwError "resident Nat.add: 20 + 22 did not return the tagged word 85"

end FirBlueprint.Targets

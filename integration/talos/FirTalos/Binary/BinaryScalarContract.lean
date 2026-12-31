import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.BinaryPureBridge
import FirTalos.Binary.LowerStorage
import FirTalos.Binary.MainTheorem
import FirTalos.HostedScalarPrefix
import FirTalos.HostedNullaryContract
import FirTalos.HostedCaseContract
import FirTalos.HostedReturnCoverage
import Fir.LeanIR.InterpreterExamples

/-!
# Universally quantified Tier 3 `MeetsContract binaryModel` for pure scalar binaries

Proves the first universally quantified Tier 3 end-to-end `MeetsContract binaryModel`
theorems over decoded `.wasm` bytes compiled through production
`typedBinaryBackend` (`compileBinaryArtifact`):

1. **`ScalarCaseProgram.binary_meetsContract`**: every regular scalar entry in an
   arbitrary finite module mixing scalar literal chains and `UInt8` `cases` with
   a default arm satisfies `MeetsContract binaryModel art src tgt`.
2. **`ScalarProgram.binary_meetsContract` / `binary_meetsContract_nullary` /
   `binary_meetsContract_anyArity`**: every accepted scalar entry of arbitrary
   arity (regular, ground, or lazy on cache miss) in an arbitrary scalar literal
   chain module satisfies `MeetsContract binaryModel art src tgt`.
3. **`ReturnProgram.binary_meetsContract`**: every accepted direct-return module
   satisfies `MeetsContract binaryModel art src tgt`.
4. **`binary_covers_of_linked_encode`**: Tier 3 `Covers` dichotomy connecting
   linked encoding directly to either a `CompiledArtifact typedBinaryBackend`
   (with `bytes.size ≤ maxBinaryBytes`) or `.error binaryTooLargeError`.
5. **Concrete executable witness**: `BinaryScalarWitness.program` compiles through
   production `typedBinaryBackend.compile` to real `.wasm` bytes, passes
   all 256 `UInt8` executable checks, and satisfies `MeetsContract binaryModel`
   with axioms strictly in `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

namespace FirTalos.Binary.BinaryScalarContract

open Lean Lean.Compiler
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedSteps
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode
  FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryModel
  FirTalos.Binary.BinaryPureBridge FirTalos.Binary.CompilerImports
  FirTalos.Binary.LowerStorage FirTalos.Binary.MainTheorem
  FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract FirTalos.Linker

open private return_source return_adapted from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private Push scalar_shape from FirTalos.HostedConstants
open private split_program from FirTalos.HostedContinuation
open private scalar_progress from FirTalos.HostedScalarPrefix
open private nullary_start owned_nullary_return_frame from FirTalos.HostedScalarNullary
open private lower_functions_of_success filterMapM_source_of_mem
  findDecl_of_nameUnique_mem lower_success_has_code_row from FirTalos.HostedBackend
open private list_filterMapM_mem_of_mem from Fir.Compiler.Coverage
open private boundOk from FirTalos.HostedAdapterCoverage
open private residentReportLink_exports_eq from FirTalos.Binary.CompilerExports

/-! ## 1. Call-free and `PureLowered` classification for scalar and case programs -/

theorem ScalarBody.callFree {ctx : Fir.Wasm.Context} {body : Spec.Code} {count : Nat}
    {code : List Fir.Wasm.Instruction}
    (chain : ScalarBody body count)
    (compiled : compileCode ctx body = .ok code) :
    CallFree code := by
  induction chain generalizing code with
  | done x =>
    rw [return_compiled compiled]
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rw [CallFreeInst.eq_def] <;> trivial
  | @bind d lit tail n rhs scalar _ ih =>
    obtain ⟨value, rest, head, last, rfl⟩ := compileCode_let_inv compiled
    obtain ⟨k, _, _, rfl⟩ := literal_compiled rhs head
    cases lit with
    | nat m => exact False.elim (scalar ⟨_, .nat m⟩)
    | str s => exact False.elim (scalar ⟨_, .str s⟩)
    | _ =>
      intro i hi
      simp only [compileLiteral, List.cons_append, List.nil_append, List.mem_cons] at hi
      rcases hi with rfl | rfl | hi
      · rw [CallFreeInst.eq_def]; trivial
      · rw [CallFreeInst.eq_def]; trivial
      · exact ih last i hi

theorem ScalarCaseDecl.callFree_and_unchanged {mod : Spec.Module} {d : Spec.Decl}
    {fn : Fir.Wasm.Function}
    (hDecl : ScalarCaseDecl d)
    (unique : (d.params.toList.map fun p => p.fvarId.name).Nodup)
    (lowered : lowerDecl mod.program (cachedDeclarationNames mod.program) d = .ok (some fn)) :
    CallFree fn.body ∧ (TailCall.rewriteFunction fn).1 = fn := by
  cases hDecl with
  | @chain body n code chain =>
    obtain ⟨_, compiled⟩ := regular_lower (mod := mod) unique code lowered
    have hCF := ScalarBody.callFree chain compiled
    exact ⟨hCF, tailCall_rewriteFunction_of_callFree fn hCF⟩
  | @branch cs info x y p ps code alts fit tag params which type =>
    have mode := caseDefault_mode (mod := mod) params which type unique lowered
    obtain ⟨_, compiled⟩ := regular_lower (mod := mod) unique code lowered
    have hShape := caseDefault_compiled alts mode fit compiled
    have hCF : CallFree fn.body := by
      rw [hShape]
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · rw [CallFreeInst.eq_def]; trivial
      · rw [CallFreeInst.eq_def]; trivial
      · rw [CallFreeInst.eq_def]; trivial
      · rw [CallFreeInst.eq_def]
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl <;> rw [CallFreeInst.eq_def] <;> trivial
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl <;> rw [CallFreeInst.eq_def] <;> trivial
    exact ⟨hCF, tailCall_rewriteFunction_of_callFree fn hCF⟩

theorem ScalarProgram.scalarCase {program : ImpureProgram}
    (fragment : ScalarProgram program) : ScalarCaseProgram program := by
  intro d mem
  obtain ⟨body, n, code, chain⟩ := fragment d mem
  exact .chain code chain

theorem ScalarCaseProgram.pureLowered {mod : Spec.Module} {lowered : Fir.Wasm.Module}
    (fragment : ScalarCaseProgram mod.program)
    (nonempty : ∀ d ∈ mod.program.decls, d.params.isEmpty = false)
    (checked : Spec.checkModule .bits32 mod = true)
    (hLower : lowerWithTailCalls mod.program = .ok lowered) :
    PureLowered lowered := by
  obtain ⟨raw, rawOk, hImp, _, hInit, hOps, hFns⟩ :=
    Coverage.lowerWithTailCalls_preserves_module_tables hLower
  have hIF := fragment.importFree nonempty
  have hRawImp := hIF.no_imports checked rawOk
  have hRawOps := hIF.no_runtime checked rawOk
  have hRawInit : raw.initializers = #[] :=
    (Coverage.lower_success_field_equations rawOk).2.1.trans (hIF.no_cache (mod := mod))
  have hOpsEq : lowered.runtimeOperations = #[] := by
    obtain ⟨declared, _, hRawOpsEq⟩ := (Coverage.lower_success_field_equations rawOk).2.2.1
    rw [hOps, hRawOpsEq, hIF.no_cache (mod := mod), addDeclaredCacheOps_empty, hRawOps]
  obtain ⟨hData, hGlob, hMem, hDesc⟩ := lowerWithTailCalls_empty_storage hLower
  have hDescEmpty : lowered.closureDescriptors = #[] := by
    rw [hDesc, hOpsEq]; rfl
  have hRows := (hIF.rows checked rawOk).1
  have hAllNR : ∀ f ∈ lowered.functions, NoRuntimeCall f.body := by
    intro f hf
    rw [hFns] at hf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    obtain ⟨d, hdIn, hdRow⟩ := Coverage.filterMapM_source_of_mem hRows hg
    have hFound := findDecl_of_nameUnique_mem (Spec.checkModule_sound checked).typed.names hdIn rfl
    have hUnique := checkedModule_declarationParams_nodup checked hFound
    obtain ⟨hCF, hUnch⟩ :=
      ScalarCaseDecl.callFree_and_unchanged (fragment d hdIn) (mod := mod) hUnique hdRow
    rw [hUnch]
    exact hCF.noRuntime
  exact {
    imports_empty := hImp.trans hRawImp
    ops_empty := hOpsEq
    inits_empty := hInit.trans hRawInit
    data_empty := hData
    globals_empty := hGlob
    descs_empty := hDescEmpty
    memory_none := hMem
    noRuntime := hAllNR }

private theorem binary_entry_lowered {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {t : ScalarType}
    (fragment : ScalarCaseProgram mod.program)
    (nonempty : ∀ d ∈ mod.program.decls, d.params.isEmpty = false)
    (art : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (checked : Spec.checkModule .bits32 mod = true)
    (found : mod.program.findDecl? entry = some decl)
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t)) :
    ∃ lowered fn,
      lowerWithTailCalls mod.program = .ok lowered ∧
      PureLowered lowered ∧
      lowerDecl mod.program (cachedDeclarationNames mod.program) decl = .ok (some fn) ∧
      fn ∈ lowered.functions ∧ fn.name = entry ∧ fn.results.size = 1 ∧
      CallFree fn.body ∧ entry ∈ entries := by
  have hBin : compileBinary mod.program entries = .ok art.artifact.bytes :=
    (binaryBackend_compile_ok_decomp CompiledDecode.typedExportLookup art.compiled).2
  have hReq : entry ∈ entries := CompiledAbi.requested_of_resolved hBin art.exported
  have hArt : compileBinaryArtifact mod.program entries = .ok art.artifact :=
    (compileBinary_eq_ok_iff.mp hBin).elim fun a ⟨ha, hBytes⟩ => by
      have hC := art.compiled
      unfold typedBinaryBackend binaryBackend at hC
      dsimp only at hC
      rw [ha] at hC
      simp only [Bind.bind, Except.bind] at hC
      split at hC
      · cases hC; exact ha
      · simp [throw, throwThe, MonadExceptOf.throw] at hC
  cases hLower : lowerWithTailCalls mod.program with
  | error e =>
    unfold compileBinaryArtifact at hArt
    rw [hLower] at hArt
    simp [Bind.bind, Except.bind] at hArt
  | ok lowered =>
    have hPure := ScalarCaseProgram.pureLowered fragment nonempty checked hLower
    obtain ⟨raw, rawOk, _, _, _, _, hFns⟩ :=
      Coverage.lowerWithTailCalls_preserves_module_tables hLower
    have hMem : decl ∈ mod.program.decls := by
      simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
    have hName : decl.name = entry := by
      simpa [Program.findDecl?] using Array.find?_some found
    have hIsCode : ∃ code, decl.value = .code code := by
      cases fragment decl hMem with
      | chain code _ => exact ⟨_, code⟩
      | branch code _ _ _ _ _ _ => exact ⟨_, code⟩
    obtain ⟨code, isCode⟩ := hIsCode
    obtain ⟨fn, hRow⟩ := lower_success_has_code_row rawOk hMem isCode
    have hInRaw : fn ∈ raw.functions :=
      Coverage.lower_success_emitted_function_member rawOk hMem hRow
    have hUnique := checkedModule_declarationParams_nodup checked found
    obtain ⟨hCF, hUnch⟩ :=
      ScalarCaseDecl.callFree_and_unchanged (fragment decl hMem) (mod := mod) hUnique hRow
    have hInLowered : fn ∈ lowered.functions := by
      rw [hFns]
      exact Array.mem_map.mpr ⟨fn, hInRaw, hUnch⟩
    obtain ⟨_, results, _, hResSpec, hFnName, _, hFnRes⟩ :=
      Coverage.lowerDecl_code_success_signature isCode hRow
    have hResSize : fn.results.size = 1 := by
      rw [hFnRes]
      cases hEff : Fir.Wasm.effectiveDeclarationResultKind? decl with
      | some k => rw [hEff] at hResSpec; subst hResSpec; rfl
      | none =>
        rw [hEff] at hResSpec
        dsimp only at hResSpec
        unfold Fir.Wasm.resultKinds at hResSpec
        rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type (.scalar t) repr] at hResSpec
        cases t <;> simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at hResSpec <;> subst hResSpec <;> rfl
    exact ⟨lowered, fn, rfl, hPure, hRow, hInLowered, hFnName.trans hName, hResSize, hCF, hReq⟩

/-! ## 2. Direct `Wasm.exec` execution of scalar chains and `UInt8` cases -/

private theorem scalar_progress_frame {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32}
    {frames : List (Spec.Frame .bits32)} {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue}
    {tail : Spec.Code} {n : Nat}
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (atLet : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail), frames, input.rt⟩)
    (rhs : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), frames, input.rt⟩ = .inr next :=
  scalar_progress evidence atLet rfl rhs scalar

private theorem exec_push {tm : Wasm.Module} {st : Wasm.Store Unit} {ls : Wasm.Locals}
    {inst : Wasm.Instruction} {v : Wasm.Value} {rest : Wasm.Program}
    (h : Push inst v) :
    Wasm.exec 1 tm st ls (inst :: rest) {} =
      Wasm.exec 1 tm st { ls with values := v :: ls.values } rest {} := by
  cases h with
  | i32 _ => exact exec_const
  | i64 _ => exact exec_constI64

private theorem wasm_exec_scalarBody_frame {mod : Spec.Module} {entry : Name}
    {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {frames : List (Spec.Frame .bits32)}
    {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {src : Fir.Wasm.Module}
    {body : Spec.Code} {code : List Fir.Wasm.Instruction} {n count : Nat}
    {tm : Wasm.Module} {st : Wasm.Store Unit} {ls : Wasm.Locals}
    {program outer : Wasm.Program} {am : AddrMap} {ty : ScalarType}
    (chain : ScalarBody body count)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, frames, input.rt⟩)
    (result : sc.result = some (.scalar ty))
    (compiled : compileCode ctx body = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (empty : ls.values = []) :
    ∃ v c, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + count + 1) =
          .inr ⟨.ret v, frames, input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      Wasm.exec 1 tm st ls (program ++ outer) {} =
        .Return st [physicalOfLane c.toLaneValue] := by
  induction chain generalizing n sc ls code program with
  | done x =>
    obtain ⟨kept, v, step, immediate⟩ := scalar_return evidence sourceAt rfl result
    obtain ⟨value, read, eq⟩ := return_source rfl kept step
    cases eq
    obtain ⟨c, loc, val⟩ := image.reads trivial read
    obtain ⟨i, slot, physical⟩ := image.physical loc
    rw [return_compiled compiled] at emitted
    rw [return_adapted emitted slot]
    refine ⟨v, c, ?_, immediate, val, ?_⟩
    · rw [Nat.add_zero, Spec.atTime, sourceAt]
      exact step
    · simp only [List.cons_append, List.nil_append]
      rw [exec_localGet physical, exec_ret, empty]
  | @bind d lit tail count rhs scalar _ ih =>
    obtain ⟨next, step⟩ := scalar_progress_frame evidence sourceAt rhs scalar
    obtain ⟨value, rest, head, compiledRest, rfl⟩ := compileCode_let_inv compiled
    obtain ⟨first, last, part, emittedRest, rfl⟩ := split_program emitted
    obtain ⟨kind, v, rfl, _, valueEq, stepEq⟩ := step_literal rhs rfl step head
    obtain ⟨idx, inst, c, heapEq, val, found, rfl, push⟩ :=
      scalar_shape am scalar valueEq part
    rw [heapEq] at stepEq
    subst next
    have reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, frames, input.rt⟩ := by
      rw [Spec.atTime, sourceAt]
      exact step
    have valid : idx < ls.params.length + ls.locals.length := by
      have hLt := findFVar?_lt_length found
      simpa [image.shape] using hLt
    let pushed : Wasm.Locals := { ls with values := physicalOfLane c.toLaneValue :: ls.values }
    obtain ⟨updated, hSet⟩ := locals_set?_exists (locals := pushed)
      (value := physicalOfLane c.toLaneValue) valid
    have lengths := locals_lengths_of_set? hSet
    have changed := localUpdate_of_set? hSet
    let out : Wasm.Locals := { updated with values := ls.values }
    have hUpdated := image.assign found (.refl _) val changed lengths.1 lengths.2
    have complete : LocalImage am (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out :=
      { hUpdated with reads := fun _ read => hUpdated.reads (.inr trivial) read }
    have hExecPush : Wasm.exec 1 tm st ls (inst :: (.localSet idx :: (last ++ outer))) {} =
        Wasm.exec 1 tm st pushed (.localSet idx :: (last ++ outer)) {} :=
      exec_push push
    have hExecSet : Wasm.exec 1 tm st pushed (.localSet idx :: (last ++ outer)) {} =
        Wasm.exec 1 tm st out (last ++ outer) {} :=
      exec_localSet rfl hSet
    obtain ⟨vFinal, cFinal, hSrcFinal, hImm, hValFinal, hExecRest⟩ :=
      ih reached result compiledRest emittedRest complete empty
    refine ⟨vFinal, cFinal, ?_, hImm, hValFinal, ?_⟩
    · rw [show n + (count + 1) + 1 = n + 1 + count + 1 by omega]
      exact hSrcFinal
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hExecPush, hExecSet]
      exact hExecRest

private theorem uint32_ofNat_inj_of_lt {a b : Nat}
    (aBound : a < UInt32.size) (bBound : b < UInt32.size)
    (equal : UInt32.ofNat a = UInt32.ofNat b) : a = b := by
  have natEqual := congrArg UInt32.toNat equal
  simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt aBound,
    Nat.mod_eq_of_lt bBound] using natEqual

private theorem wasm_exec_caseDefault {mod : Spec.Module} {entry : Name}
    {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
    {src : Fir.Wasm.Module} {cs : LCNF.Cases .impure} {info : LCNF.CtorInfo}
    {x y : FVarId} {value : UInt8} {t : ScalarType}
    {code : List Fir.Wasm.Instruction} {n : Nat}
    {tm : Wasm.Module} {st : Wasm.Store Unit} {ls : Wasm.Locals}
    {program outer : Wasm.Program} {am : AddrMap}
    (alts : cs.alts.toList = [.ctorAlt info (.return x), .default (.return y)])
    (fit : constructorTagFitsUInt8 info = true) (tag : info.isRef = false)
    (mode : caseDiscriminatorMode ctx cs.discr = .scalarUInt8)
    (discr : sc.get cs.discr = .ok (.scalar (.uint8 value)))
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.cases cs), [], input.rt⟩)
    (result : sc.result = some (.scalar t))
    (compiled : compileCode ctx (.cases cs) = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (empty : ls.values = []) :
    ∃ v c, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 2) = .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      Wasm.exec 2 tm st ls (program ++ outer) {} =
        .Return st [physicalOfLane c.toLaneValue] := by
  have altsArray : cs.alts = #[.ctorAlt info (.return x), .default (.return y)] :=
    Array.toList_inj.mp alts
  have hCode := caseDefault_compiled alts mode fit compiled
  rw [hCode] at emitted
  -- Unpack `instructions` on `[.localGet cs.discr, .i32Const .uint8 ..., .i32Eq, .ifElse [.localGet x, .ret] [.localGet y, .ret]]`
  obtain ⟨cDiscr, locDiscr, relDiscr⟩ := image.reads trivial discr
  cases relDiscr with
  | uint8 _ =>
    obtain ⟨discrIdx, hDiscrFound, hDiscrGet⟩ := image.physical locDiscr
    have hDiscrPhys : ls.get discrIdx = some (.i32 (UInt32.ofNat value.toNat)) := by
      simpa [ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt8_value] using hDiscrGet
    simp only [instructions, instruction, hDiscrFound, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at emitted
    cases hXFound : findFVar? (fn.params.toList ++ fn.locals.toList) x with
    | none => simp [hXFound, throw] at emitted
    | some xIdx =>
      cases hYFound : findFVar? (fn.params.toList ++ fn.locals.toList) y with
      | none => simp [hXFound, hYFound, throw] at emitted
      | some yIdx =>
        simp only [hXFound, hYFound, Except.ok.injEq] at emitted
        subst emitted
        have valueSmall : value.toNat < UInt8.size := UInt8.toNat_lt_size value
        have valueBound : value.toNat < UInt32.size := Nat.lt_of_lt_of_le valueSmall (by decide)
        have tagBound : info.cidx < UInt32.size :=
          Nat.lt_of_lt_of_le (by simpa [constructorTagFitsUInt8] using fit) (by decide)
        by_cases hit : value.toNat = info.cidx
        · have targetHit : UInt32.ofNat value.toNat = UInt32.ofNat info.cidx :=
            congrArg UInt32.ofNat hit
          have sourceStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code sc (.cases cs), [], input.rt⟩ =
              .inr ⟨.code sc (.return x), [], input.rt⟩ := by
            have runCode : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
                ⟨.code sc (.cases cs), [], input.rt⟩ sc (.cases cs) =
                .ok ⟨.code sc (.return x), [], input.rt⟩ := by
              simp [Spec.runCode, discr, Spec.discriminator, altsArray, hit, tag,
                Spec.need, Spec.ensure, Spec.Value.loc?, LCNF.Alt.getCode, Bind.bind, Except.bind, Pure.pure, Except.pure]
            simp [Spec.step, Spec.advance, runCode]
          have sourceNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) =
              .inr ⟨.code sc (.return x), [], input.rt⟩ := by
            rw [Spec.atTime, sourceAt]; exact sourceStep
          obtain ⟨kept, v, returnStep, immediate⟩ := scalar_return evidence sourceNext rfl result
          obtain ⟨returned, sourceGet, stateEq⟩ :=
            return_source (st := ⟨.code sc (.return x), [], input.rt⟩) rfl kept returnStep
          cases stateEq
          obtain ⟨c, localBindings, related⟩ := image.reads trivial sourceGet
          obtain ⟨idx, foundIdx, physical⟩ := image.physical localBindings
          have hIdxEq : idx = xIdx := Option.some.inj (foundIdx.symm.trans hXFound)
          subst hIdxEq
          refine ⟨v, c, ?_, immediate, related, ?_⟩
          · rw [show n + 2 = (n + 1) + 1 by omega, Spec.atTime, sourceNext]
            exact returnStep
          · simp only [List.cons_append, List.nil_append]
            rw [exec_localGet hDiscrPhys, exec_const, exec_eq rfl]
            simp only [targetHit, ↓reduceIte]
            refine exec_iff_return rfl ?_
            have hOneNe : (1 : UInt32) ≠ 0 := by decide
            simp only [hOneNe, ↓reduceIte]
            change Wasm.exec 1 tm st ls [.localGet idx, .ret] {} = _
            rw [exec_localGet physical, exec_ret, empty]
        · have targetMiss : UInt32.ofNat value.toNat ≠ UInt32.ofNat info.cidx := fun eq =>
            hit (uint32_ofNat_inj_of_lt valueBound tagBound eq)
          have tagNe : (info.cidx == value.toNat) = false :=
            beq_eq_false_iff_ne.mpr fun eq => hit eq.symm
          have sourceStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code sc (.cases cs), [], input.rt⟩ =
              .inr ⟨.code sc (.return y), [], input.rt⟩ := by
            have runCode : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
                ⟨.code sc (.cases cs), [], input.rt⟩ sc (.cases cs) =
                .ok ⟨.code sc (.return y), [], input.rt⟩ := by
              simp [Spec.runCode, discr, Spec.discriminator, altsArray, tagNe,
                Spec.need, LCNF.Alt.getCode, Bind.bind, Except.bind, Pure.pure, Except.pure]
            simp [Spec.step, Spec.advance, runCode]
          have sourceNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) =
              .inr ⟨.code sc (.return y), [], input.rt⟩ := by
            rw [Spec.atTime, sourceAt]; exact sourceStep
          obtain ⟨kept, v, returnStep, immediate⟩ := scalar_return evidence sourceNext rfl result
          obtain ⟨returned, sourceGet, stateEq⟩ :=
            return_source (st := ⟨.code sc (.return y), [], input.rt⟩) rfl kept returnStep
          cases stateEq
          obtain ⟨c, localBindings, related⟩ := image.reads trivial sourceGet
          obtain ⟨idx, foundIdx, physical⟩ := image.physical localBindings
          have hIdxEq : idx = yIdx := Option.some.inj (foundIdx.symm.trans hYFound)
          subst hIdxEq
          refine ⟨v, c, ?_, immediate, related, ?_⟩
          · rw [show n + 2 = (n + 1) + 1 by omega, Spec.atTime, sourceNext]
            exact returnStep
          · simp only [List.cons_append, List.nil_append]
            rw [exec_localGet hDiscrPhys, exec_const, exec_eq rfl]
            simp only [targetMiss, ↓reduceIte]
            refine exec_iff_return rfl ?_
            simp only [ne_eq, not_true_eq_false, ↓reduceIte]
            change Wasm.exec 1 tm st ls [.localGet idx, .ret] {} = _
            rw [exec_localGet physical, exec_ret, empty]

private theorem wasm_run_of_exec_entry {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {exp : Nat} {fn : Fir.Wasm.Function} {wf : Wasm.Function}
    {decl : Spec.Decl} {input : SourceInput} {init : TargetInit} {am : AddrMap}
    {fuel : Nat} {val : Wasm.Value}
    (pc : BinaryPureCompiled art rows decoded exp fn)
    (hWf : FirTalos.function art.linked { fn with name := Fir.Wasm.Symbol.binaryName fn.name } = .ok wf)
    (hResSize : fn.results.size = 1)
    (hRow : rows[exp]? = some wf)
    (order : fn.params.toList.map Prod.fst = decl.params.toList.map (·.fvarId))
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList)
    (args : TraceRel (SpecValueRel am) init.args input.args)
    (hExec : Wasm.exec fuel (translated art.linked rows)
        (binaryInitialStore (translated art.linked rows) [] init) (entryLocals wf init) wf.body {} =
        .Return (binaryInitialStore (translated art.linked rows) [] init) [val]) :
    Wasm.run fuel (translated art.linked rows) exp
      (binaryInitialStore (translated art.linked rows) [] init) (binaryEntryArgs init) {} =
      .Success [val] (binaryInitialStore (translated art.linked rows) [] init) := by
  have hImpNil : (translated art.linked rows).imports = [] := by
    simp [translated, pc.imports_empty]
  have hFuncs : (translated art.linked rows).funcs = rows := rfl
  have hResLen : wf.results.length = 1 := by
    have hSig := (FirTalos.Correctness.function_preserves_signature hWf).2.2
    simp [hSig, hResSize]
  have hNumParams : wf.numParams = init.args.size := by
    have hSig := (FirTalos.Correctness.function_preserves_signature hWf).1
    have hCount := congrArg List.length order
    have hInputs := inputs.length
    simp only [List.length_map, Array.length_toList] at hCount hInputs
    simp only [Wasm.Function.numParams, hSig, List.length_map, Array.length_toList,
      hCount, hInputs, args.1]
  have hArgLen : (binaryEntryArgs init).length = wf.numParams := by
    simp [binaryEntryArgs, hNumParams]
  have hDrop : (binaryEntryArgs init).drop wf.numParams = [] := by
    rw [List.drop_eq_nil_iff]; omega
  have hTakeRev : ((binaryEntryArgs init).take wf.numParams).reverse =
      init.args.toList.map (fun c => physicalOfLane c.toLaneValue) := by
    rw [List.take_of_length_le (by omega), binaryEntryArgs, List.reverse_reverse]
  unfold Wasm.run
  simp only [hImpNil, hFuncs, List.getElem?_nil, List.length_nil, Nat.sub_zero, hRow,
    hDrop, hTakeRev]
  have hLocEq : wf.toLocals (init.args.toList.map (fun c => physicalOfLane c.toLaneValue)) =
      entryLocals wf init := rfl
  rw [hLocEq, hExec]
  simp [hResLen]

private theorem firTalos_function_inv {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {wf : Wasm.Function} (h : FirTalos.function m fn = .ok wf) :
    ∃ code, instructions m fn [] fn.body = .ok code ∧
      wf.body = code ++ functionTerminal m fn := by
  unfold FirTalos.function at h
  cases hProg : instructions m fn [] fn.body with
  | error e => simp [hProg, bind, Except.bind] at h
  | ok code =>
    simp [hProg, bind, Except.bind, pure, Except.pure] at h
    exact ⟨code, rfl, by rw [← h]⟩

/-! ## 3. Universally quantified Tier 3 `MeetsContract binaryModel` theorems -/

private theorem binary_meetsContract_of_pure_termination {mod : Spec.Module}
    {entries : Array Name} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    (art : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (tgt : TargetOracle)
    (term : ∀ {input init},
      LegalInput mod entry (binaryModel.slots art.artifact) oracle
        (binaryModel.HeapRel art.artifact) binaryModel.AbiMatches art.abi input →
      RelatedStart (binaryModel.HeapRel art.artifact) art input init →
      ∃ v c rt outMem,
        SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
          (.terminates #[] input.rt.world ⟨rt, v, .owned, input.base⟩) ∧
        ResultRel mod oracle (binaryModel.HeapRel art.artifact)
          ⟨⟨⟨outMem, []⟩, c⟩, init.hostAddrs⟩
          ⟨rt, v, .owned, input.base⟩ ∧
        ∀ out, binaryModel.Behaves tgt art.artifact art.exportSymbol init out ↔
          out = .terminates #[] input.rt.world
            ⟨⟨⟨outMem, []⟩, c⟩, init.hostAddrs⟩) :
    MeetsContract binaryModel art oracle tgt := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, binaryModel_validCutIsReal art oracle tgt⟩
  · intro src legal
    exact relatedStart_exists (fun r => binaryHeapRel_mapped r) art src legal
  · intro src dst legal start
    obtain ⟨b, runs⟩ := binaryModel.total tgt art.artifact art.exportSymbol dst
    exact ⟨_, b, runs, rfl⟩
  · intro src dst legal start out run
    obtain ⟨v, c, rt, outMem, source, rel, exactRun⟩ := term legal start
    rw [(exactRun out).mp run]
    exact ⟨_, source, by simp [TraceRel], rfl, rel⟩
  · intro src dst legal start _ tr w e exhausted
    obtain ⟨_, _, _, _, _, _, exactRun⟩ := term legal start
    cases (exactRun _).mp exhausted

/-- **First universally quantified Tier 3 `MeetsContract binaryModel` theorem**:
every regular scalar entry in an arbitrary finite module mixing scalar literal
chains and `UInt8` `cases` with a default arm, compiled through production
`typedBinaryBackend` to real `.wasm` bytes, satisfies full `MeetsContract binaryModel`. -/
private theorem callFree_no_runtime_and_apply :
    ∀ code : List Fir.Wasm.Instruction, CallFree code →
      (∀ acc, code.foldl collectRuntimeOpsFrom.collectInstruction acc = acc) ∧
        Instruction.applyCountCode code = 0
  | [], _ => ⟨fun _ => rfl, rfl⟩
  | i :: rest, hCF => by
    have hI : CallFreeInst i := hCF i (List.mem_cons_self ..)
    have hR := callFree_no_runtime_and_apply rest (fun j hj => hCF j (List.mem_cons_of_mem _ hj))
    constructor
    · intro acc
      rw [List.foldl_cons]
      have hStep : collectRuntimeOpsFrom.collectInstruction acc i = acc := by
        cases i with
        | call t => rw [CallFreeInst.eq_def] at hI; exact False.elim hI
        | block l body =>
          rw [CallFreeInst.eq_def] at hI
          simp only [collectRuntimeOpsFrom.collectInstruction]
          exact (callFree_no_runtime_and_apply body hI).1 acc
        | loop l body =>
          rw [CallFreeInst.eq_def] at hI
          simp only [collectRuntimeOpsFrom.collectInstruction]
          exact (callFree_no_runtime_and_apply body hI).1 acc
        | ifElse a b =>
          rw [CallFreeInst.eq_def] at hI
          simp only [collectRuntimeOpsFrom.collectInstruction]
          rw [(callFree_no_runtime_and_apply a hI.1).1 acc]
          exact (callFree_no_runtime_and_apply b hI.2).1 acc
        | _ => simp [collectRuntimeOpsFrom.collectInstruction]
      rw [hStep]
      exact hR.1 acc
    · rw [Instruction.applyCountCode]
      have hInst : Instruction.applyCount i = 0 := by
        cases i with
        | call t => rw [CallFreeInst.eq_def] at hI; exact False.elim hI
        | block l body =>
          rw [CallFreeInst.eq_def] at hI
          simp only [Instruction.applyCount]
          exact (callFree_no_runtime_and_apply body hI).2
        | loop l body =>
          rw [CallFreeInst.eq_def] at hI
          simp only [Instruction.applyCount]
          exact (callFree_no_runtime_and_apply body hI).2
        | ifElse a b =>
          rw [CallFreeInst.eq_def] at hI
          simp only [Instruction.applyCount, (callFree_no_runtime_and_apply a hI.1).2,
            (callFree_no_runtime_and_apply b hI.2).2, Nat.max_self]
        | _ => simp [Instruction.applyCount]
      simp [hInst, hR.2]
termination_by code => sizeOf code

private theorem callFree_renCode_noCheckedDec (ρ : Name → Name) :
    ∀ code : List Fir.Wasm.Instruction, CallFree code →
      NoCheckedDec (FirTalos.Renaming.renCode ρ code)
  | [], _ => by rw [FirTalos.Renaming.renCode_nil, NoCheckedDec]; trivial
  | i :: rest, hCF => by
    have hI : CallFreeInst i := hCF i (List.mem_cons_self ..)
    have hRest := callFree_renCode_noCheckedDec ρ rest (fun j hj => hCF j (List.mem_cons_of_mem _ hj))
    rw [FirTalos.Renaming.renCode_cons, NoCheckedDec]
    refine ⟨?_, hRest⟩
    cases i with
    | call t => rw [CallFreeInst.eq_def] at hI; exact False.elim hI
    | block l body =>
      rw [CallFreeInst.eq_def] at hI
      simp only [FirTalos.Renaming.renInstr, NoCheckedDecInst]
      exact callFree_renCode_noCheckedDec ρ body hI
    | loop l body =>
      rw [CallFreeInst.eq_def] at hI
      simp only [FirTalos.Renaming.renInstr, NoCheckedDecInst]
      exact callFree_renCode_noCheckedDec ρ body hI
    | ifElse a b =>
      rw [CallFreeInst.eq_def] at hI
      simp only [FirTalos.Renaming.renInstr, NoCheckedDecInst]
      exact ⟨callFree_renCode_noCheckedDec ρ a hI.1, callFree_renCode_noCheckedDec ρ b hI.2⟩
    | _ => simp [FirTalos.Renaming.renInstr, NoCheckedDecInst]
termination_by code => sizeOf code

private theorem no_external_of_scalarCase {p : ImpureProgram} (fragment : ScalarCaseProgram p) :
    p.decls.filterMapM externalDeclarationRow = .ok #[] := by
  have go : ∀ ds : List Spec.Decl, (∀ d ∈ ds, d ∈ p.decls) →
      ds.filterMapM externalDeclarationRow = .ok [] := by
    intro ds
    induction ds with
    | nil => intro; rfl
    | cons d rest ih =>
      intro all
      have mem := all d (by simp)
      have hCode : ∃ c, d.value = .code c := by
        cases fragment d mem with
        | chain code _ => exact ⟨_, code⟩
        | branch code _ _ _ _ _ _ => exact ⟨_, code⟩
      obtain ⟨_, decl⟩ := hCode
      have head : externalDeclarationRow d = .ok none := by simp [externalDeclarationRow, decl, pure, Except.pure]
      have tail := ih fun x h => all x (List.mem_cons_of_mem _ h)
      simp [List.filterMapM_cons, head, tail, bind, Except.bind]
  have proof := go p.decls.toList (fun _ h => Array.mem_toList_iff.mp h)
  rw [← Array.toList_filterMapM] at proof
  cases result : p.decls.filterMapM externalDeclarationRow with
  | error => simp [result, Functor.map, Except.map] at proof
  | ok imports =>
    simp [result, Functor.map, Except.map] at proof
    subst imports
    rfl

private theorem ScalarCaseProgram.cacheOnly_and_unchanged
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (fragment : ScalarCaseProgram mod.program)
    (art : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (checked : Spec.checkModule .bits32 mod = true) :
    (∀ i ∈ art.artifact.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)) ∧
    (∀ f ∈ (BinaryNames.prepare art.artifact.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f) := by
  have hCompiled := (binaryBackend_compile_ok_decomp CompiledDecode.typedExportLookup art.compiled).1
  have hLow : lowerWithTailCalls mod.program = .ok art.artifact.source :=
    compileBinaryArtifact_source hCompiled
  obtain ⟨raw, rawOk, hImpEq, _, _, _, hFnsEq⟩ :=
    Coverage.lowerWithTailCalls_preserves_module_tables hLow
  obtain ⟨declared, externals, hRows, hExtRows, _, _, hRawEq⟩ :=
    lowerWithClosureTargetFilter_ok_iff.mp rawOk
  rw [no_external_of_scalarCase fragment] at hExtRows
  cases hExtRows
  have hRowsList : List.filterMapM (lowerDecl mod.program (cachedDeclarationNames mod.program))
      mod.program.decls.toList = .ok declared.toList := by
    change mod.program.decls.filterMapM (lowerDecl mod.program (cachedDeclarationNames mod.program)) =
      .ok declared at hRows
    rw [← Array.toList_filterMapM, hRows]; rfl
  have hDeclCF : ∀ fn ∈ declared, CallFree fn.body ∧ (TailCall.rewriteFunction fn).1 = fn := by
    intro fn hMem
    obtain ⟨d, hdInList, hdRow⟩ := filterMapM_source_of_mem hRowsList (Array.mem_toList_iff.mpr hMem)
    have hdIn : d ∈ mod.program.decls := Array.mem_toList_iff.mp hdInList
    have hFound := findDecl_of_nameUnique_mem (Spec.checkModule_sound checked).typed.names hdIn rfl
    exact ScalarCaseDecl.callFree_and_unchanged (fragment d hdIn)
      (checkedModule_declarationParams_nodup checked hFound) hdRow
  have hNoApply : applyFunctions mod.program mod.program.decls declared = #[] :=
    applyFunctions_eq_empty fun fn hMem => (callFree_no_runtime_and_apply fn.body (hDeclCF fn hMem).1).2
  have hNoRt : collectRuntimeOps declared = #[] := by
    unfold collectRuntimeOps collectRuntimeOpsFrom
    dsimp only
    rw [← Array.foldl_toList]
    have go : ∀ (fs : List Fir.Wasm.Function) (seen : Std.HashSet RuntimeOp),
        (∀ f ∈ fs, f ∈ declared) →
        fs.foldl (fun acc fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction acc)
          (#[], seen) = (#[], seen) := by
      intro fs seen
      induction fs with
      | nil => intro; rfl
      | cons f rest ih =>
        intro hAll
        rw [List.foldl_cons, (callFree_no_runtime_and_apply f.body (hDeclCF f (hAll f (by simp))).1).1]
        exact ih fun x hx => hAll x (List.mem_cons_of_mem _ hx)
    simpa using congrArg Prod.fst (go declared.toList _ (fun _ h => Array.mem_toList_iff.mp h))
  constructor
  · intro i hi
    rw [hImpEq, hRawEq] at hi
    change i ∈ (addDeclaredCacheOps (cachedDeclarationNames mod.program) declared
      (collectRuntimeOps (declared ++ applyFunctions mod.program mod.program.decls declared))).mapIdx
      runtimeImport ++ #[] at hi
    rw [Array.append_empty, hNoApply, Array.append_empty, hNoRt] at hi
    let ops := addDeclaredCacheOps (cachedDeclarationNames mod.program) declared #[]
    change i ∈ ops.mapIdx runtimeImport at hi
    obtain ⟨idx, hLt, hEq⟩ := Array.mem_iff_getElem.mp hi
    have hOpMem : ops[idx]'(by simpa [Array.size_mapIdx] using hLt) ∈ ops := Array.getElem_mem _
    obtain ⟨name, kind, hOpEq⟩ := addDeclaredCacheOps_cacheSet _ _ _ hOpMem
    rw [Array.getElem_mapIdx] at hEq
    subst hEq
    exact ⟨.cacheSet name kind, by simp [runtimeImport, hOpEq], .inr ⟨name, kind, rfl⟩⟩
  · intro f hf
    rw [FirTalos.Renaming.prepare_eq, FirTalos.Renaming.renMod_eq] at hf
    simp only [Array.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    apply specializeCheckedDecrementFunction_of_noCheckedDec
    rw [hFnsEq] at hg
    obtain ⟨h, hh, rfl⟩ := Array.mem_map.mp hg
    rw [hRawEq] at hh
    change h ∈ declared ++ applyFunctions mod.program mod.program.decls declared at hh
    rw [hNoApply, Array.append_empty] at hh
    obtain ⟨hCF, hUnch⟩ := hDeclCF h hh
    rw [hUnch]
    exact callFree_renCode_noCheckedDec _ h.body hCF

/-- Universally quantified Tier 3 `MeetsContract binaryModel` for regular scalar
entries in any `ScalarCaseProgram` (including modules that also define cached
nullary constants). -/
theorem ScalarCaseProgram.binary_meetsContract {mod : Spec.Module} {entries : Array Name}
    {entry : Name} {decl : Spec.Decl} {t : ScalarType} {oracle : Spec.ExternalOracle .bits32}
    (fragment : ScalarCaseProgram mod.program)
    (art : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t))
    (tgt : TargetOracle) :
    MeetsContract binaryModel art oracle tgt := by
  obtain ⟨ops, unch⟩ := ScalarCaseProgram.cacheOnly_and_unchanged fragment art (accepted_start accepted).1
  exact binary_constants_meetsContract art accepted ops unch

/-- Universally quantified Tier 3 `MeetsContract binaryModel` for regular scalar
literal-chain entries. -/
theorem ScalarProgram.binary_meetsContract {mod : Spec.Module} {entries : Array Name}
    {entry : Name} {decl : Spec.Decl} {t : ScalarType} {oracle : Spec.ExternalOracle .bits32}
    (fragment : ScalarProgram mod.program)
    (art : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t))
    (tgt : TargetOracle) :
    MeetsContract binaryModel art oracle tgt :=
  ScalarCaseProgram.binary_meetsContract (ScalarProgram.scalarCase fragment)
    art accepted admissible found regular repr tgt

/-- Universally quantified Tier 3 `MeetsContract binaryModel` for cached nullary
scalar exports in any `ScalarCaseProgram` (ground and lazy constants, on both
warm cache hits and cold cache misses, proved non-vacuously via
`MainTheorem.binary_constants_meetsContract`). -/
theorem ScalarCaseProgram.binary_meetsContract_nullary {mod : Spec.Module} {entries : Array Name}
    {entry : Name} {decl : Spec.Decl} {t : ScalarType} {oracle : Spec.ExternalOracle .bits32}
    (fragment : ScalarCaseProgram mod.program)
    (art : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t))
    (tgt : TargetOracle) :
    MeetsContract binaryModel art oracle tgt := by
  obtain ⟨ops, unch⟩ := ScalarCaseProgram.cacheOnly_and_unchanged fragment art (accepted_start accepted).1
  exact binary_constants_meetsContract art accepted ops unch

/-- Universally quantified Tier 3 `MeetsContract binaryModel` for arbitrary-arity
entries in any `ScalarCaseProgram` (regular, ground, or lazy). -/
theorem ScalarCaseProgram.binary_meetsContract_anyArity {mod : Spec.Module} {entries : Array Name}
    {entry : Name} {decl : Spec.Decl} {t : ScalarType} {oracle : Spec.ExternalOracle .bits32}
    (fragment : ScalarCaseProgram mod.program)
    (art : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t))
    (tgt : TargetOracle) :
    MeetsContract binaryModel art oracle tgt := by
  cases empty : decl.params.isEmpty with
  | true =>
    exact ScalarCaseProgram.binary_meetsContract_nullary fragment
      art accepted admissible found empty repr tgt
  | false =>
    exact ScalarCaseProgram.binary_meetsContract fragment
      art accepted admissible found (regular_of_nonempty_params accepted found empty) repr tgt

/-- Universally quantified Tier 3 `MeetsContract binaryModel` for nullary scalar
exports (ground constants and lazy constants on source cache miss). -/
theorem ScalarProgram.binary_meetsContract_nullary {mod : Spec.Module} {entries : Array Name}
    {entry : Name} {decl : Spec.Decl} {t : ScalarType} {oracle : Spec.ExternalOracle .bits32}
    (fragment : ScalarProgram mod.program)
    (art : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t))
    (tgt : TargetOracle) :
    MeetsContract binaryModel art oracle tgt :=
  ScalarCaseProgram.binary_meetsContract_nullary (ScalarProgram.scalarCase fragment)
    art accepted admissible found nullary repr tgt

/-- Universally quantified Tier 3 `MeetsContract binaryModel` for arbitrary
arity (regular, ground, or lazy) scalar literal-chain exports. -/
theorem ScalarProgram.binary_meetsContract_anyArity {mod : Spec.Module} {entries : Array Name}
    {entry : Name} {decl : Spec.Decl} {t : ScalarType} {oracle : Spec.ExternalOracle .bits32}
    (fragment : ScalarProgram mod.program)
    (art : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t))
    (tgt : TargetOracle) :
    MeetsContract binaryModel art oracle tgt :=
  ScalarCaseProgram.binary_meetsContract_anyArity (ScalarProgram.scalarCase fragment)
    art accepted admissible found repr tgt

/-- Universally quantified Tier 3 `MeetsContract binaryModel` for arbitrary
direct-return modules. -/
theorem ReturnProgram.binary_meetsContract {mod : Spec.Module} {entries : Array Name}
    {entry : Name} {decl : Spec.Decl} {t : ScalarType} {oracle : Spec.ExternalOracle .bits32}
    (fragment : ReturnProgram mod.program)
    (art : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t))
    (tgt : TargetOracle) :
    MeetsContract binaryModel art oracle tgt :=
  ScalarProgram.binary_meetsContract_anyArity (ReturnProgram.scalar fragment)
    art accepted admissible found repr tgt

/-! ## 4. Tier 3 `Covers` dichotomy for linked encoded binaries -/

/-- Tier 3 `Covers` dichotomy: whenever lowering, resident linking, and Wasm
encoding produce a closed memory-bearing binary `bytes`, `typedBinaryBackend`
either produces a `CompiledArtifact` (with `art.bytes.size ≤ maxBinaryBytes`
and verified decoded export table) or refuses with `binaryTooLargeError`. -/
theorem binary_covers_of_linked_encode {program : ImpureProgram} {entries : Array Name}
    {entry : Name} {lowered linked : Fir.Wasm.Module} {desc : ResidentPanicReport.Descriptor}
    {bytes : ByteArray}
    (hLower : lowerWithTailCalls program = .ok lowered)
    (hLink : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare lowered)
        (entries.map Fir.Wasm.Symbol.binaryName))
      (BinaryNames.prepare lowered) = .ok (linked, desc))
    (hClosed : linked.imports = #[])
    (hMem : linked.memory.isSome = true)
    (hNoOps : linked.runtimeOperations.isEmpty = true)
    (hEnc : Fir.Wasm.Emit.encode linked = .ok bytes)
    (hReq : entry ∈ entries) :
    (∃ art : CompiledArtifact typedBinaryBackend program entries entry,
        art.artifact.bytes.size ≤ maxBinaryBytes) ∨
      ∃ e, typedBinaryBackend.compile program entries = .error e ∧
        typedBinaryBackend.tooLarge e := by
  have hExports : linked.exports = ((entries.map Fir.Wasm.Symbol.binaryName) ++
      ResidentLinker.allocatorExports).push ResidentPanicReport.resetName :=
    residentReportLink_exports_eq _ _ _ _ _ _ rfl hLink
  by_cases hSize : bytes.size ≤ maxBinaryBytes
  · left
    let built : BinaryArtifact := ⟨bytes, linked, lowered, hEnc⟩
    have hCA : compileBinaryArtifact program entries = .ok built := by
      unfold compileBinaryArtifact
      simp only [hLower, hLink, hMem, hNoOps, hClosed, Array.all_empty, ↓reduceIte,
        Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
      split
      · next e he => rw [hEnc] at he; cases he
      · next b hb =>
        have hEq : b = bytes := Except.ok.inj (hb.symm.trans hEnc)
        subst hEq
        simp only [hSize, ↓reduceIte, built, Pure.pure, Except.pure]
    obtain ⟨rows, decoded, d⟩ := decodes_of_encoded hClosed hMem hEnc hSize
    have hAllResolved : entries.all (fun name =>
        (typedExportLookup built.bytes (Fir.Wasm.Symbol.binaryName name)).isSome) = true := by
      rw [Array.all_eq_true]
      intro i hi
      obtain ⟨idx, fn, _, _, hLookup⟩ :=
        CompiledDecode.entry_resolves_in d hExports (Array.getElem_mem hi)
      simp [built, hLookup]
    have hComp : typedBinaryBackend.compile program entries = .ok built := by
      unfold typedBinaryBackend binaryBackend
      dsimp only
      rw [hCA]
      simp only [hAllResolved, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    obtain ⟨idx, fn, _, _, hEntryLookup⟩ := CompiledDecode.entry_resolves_in d hExports hReq
    refine ⟨{
      artifact := built
      exportSymbol := idx
      abi := FirTalos.symbolicFunctionAbi fn
      compiled := hComp
      exported := by simpa [typedBinaryBackend, binaryBackend, built] using hEntryLookup }, hSize⟩
  · right
    refine ⟨binaryTooLargeError, ?_, rfl⟩
    have hCA : compileBinaryArtifact program entries = .error binaryTooLargeError := by
      unfold compileBinaryArtifact
      simp only [hLower, hLink, hMem, hNoOps, hClosed, Array.all_empty, ↓reduceIte,
        Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
      split
      · next e he => rw [hEnc] at he; cases he
      · next b hb =>
        have hEq : b = bytes := Except.ok.inj (hb.symm.trans hEnc)
        subst hEq
        simp only [hSize, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
    unfold typedBinaryBackend binaryBackend
    dsimp only
    rw [hCA]
    rfl

/-! ## 5. Concrete executable `.wasm` witness and axiom checks -/

section Witness

open Fir.LeanIR.InterpreterExamples

private def chooseDecl : Spec.Decl :=
  decl `choose #[param c u8Type, param x u64Type, param y u64Type] u64Type
    (.code (.cases (.mk ``Bool u64Type c #[
      .ctorAlt falseInfo (.return x), .default (.return y)])))

private def identityDecl : Spec.Decl :=
  decl `identity #[param z u64Type] u64Type (.code (.return z))

private def constChainDecl : Spec.Decl :=
  decl `constChain #[param z u64Type] u64Type
    (.code (.let (letDecl x u64Type (.lit (.uint64 42))) (.return x)))

private def answerDecl : Spec.Decl :=
  decl `answer #[] u64Type
    (.code (.let (letDecl x u64Type (.lit (.uint64 7))) (.return x)))

/-- Concrete multi-declaration `PureLowered` program mixing a `UInt8` `cases`
branch (`choose`), a direct return (`identity`), and a scalar literal chain
(`constChain`). Nullary constants like `answerDecl` now receive a cache slot
and are covered by the general cached-constant binary contract. -/
def witnessProgram : ImpureProgram :=
  { decls := #[chooseDecl, identityDecl, constChainDecl] }

def witnessModule : Spec.Module :=
  Spec.Module.ofProgram witnessProgram fun _ => {}

def witnessEntries : Array Name := #[`choose, `identity, `constChain]

theorem witnessProgram_scalarCase : ScalarCaseProgram witnessProgram := by
  intro d mem
  simp only [witnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact .branch rfl rfl rfl rfl rfl rfl rfl
  · exact .chain rfl (.done z)
  · exact .chain rfl (.bind rfl (by rintro ⟨_, h⟩; cases h) (.done x))

/-- Standalone cached nullary scalar constant witness program (`binarySlots art = [`answer]`). -/
def answerProgram : ImpureProgram :=
  { decls := #[answerDecl] }

def answerModule : Spec.Module :=
  Spec.Module.ofProgram answerProgram fun _ => { initClass := .closedLazy }

theorem answerProgram_scalarCase : ScalarCaseProgram answerProgram := by
  intro d mem
  simp only [answerProgram, List.mem_toArray, List.mem_singleton] at mem
  subst mem
  exact .chain rfl (.bind rfl (by rintro ⟨_, h⟩; cases h) (.done x))

theorem witness_answer_accepted : Accepted answerModule `answer := by
  refine .of_tier1 ?_ (Fir.Compiler.Unrefined.unrefined_of_program (by decide_cbv))
  unfold Spec.checkTier1Ownership Spec.checkWith
  have hMod : Spec.checkModule .bits32 answerModule = true := by cbv
  rw [hMod]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hCert : (Spec.RC.certify true .bits32 answerModule `answer).isOk = true := by decide +kernel
  cases hC : Spec.RC.certify true .bits32 answerModule `answer with
  | ok _ => rfl
  | error e => simp [hC, Except.isOk, Except.toBool] at hCert

private theorem witnessModule_check : Spec.checkModule .bits32 witnessModule = true := by
  cbv

private theorem witness_accepted_aux (entry : Name)
    (h : (Spec.RC.certify true .bits32 witnessModule entry).isOk = true) :
    Accepted witnessModule entry := by
  refine .of_tier1 ?_ (Fir.Compiler.Unrefined.unrefined_of_program (by decide_cbv))
  unfold Spec.checkTier1Ownership Spec.checkWith
  rw [witnessModule_check]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hC : Spec.RC.certify true .bits32 witnessModule entry with
  | ok _ => rfl
  | error e => simp [hC, Except.isOk, Except.toBool] at h

theorem witness_choose_accepted : Accepted witnessModule `choose :=
  witness_accepted_aux _ (by decide +kernel)

theorem witness_identity_accepted : Accepted witnessModule `identity :=
  witness_accepted_aux _ (by decide +kernel)

theorem witness_constChain_accepted : Accepted witnessModule `constChain :=
  witness_accepted_aux _ (by decide +kernel)

#guard (Spec.checkTier1Ownership .bits32 witnessModule `choose).isOk
#guard (Spec.checkTier1Ownership .bits32 witnessModule `identity).isOk
#guard (Spec.checkTier1Ownership .bits32 witnessModule `constChain).isOk

/-- Concrete Tier 3 `MeetsContract binaryModel` theorem for `choose` on real
compiled `.wasm` bytes from `typedBinaryBackend`. -/
theorem witness_choose_meetsContract
    (art : CompiledArtifact typedBinaryBackend witnessModule.program witnessEntries `choose)
    (src : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible witnessModule src)
    (tgt : TargetOracle) :
    MeetsContract binaryModel art src tgt :=
  ScalarCaseProgram.binary_meetsContract witnessProgram_scalarCase art witness_choose_accepted
    admissible (decl := witnessProgram.decls[0]) (t := .uint64) rfl rfl rfl tgt

/-- Concrete Tier 3 `MeetsContract binaryModel` theorem for `constChain`. -/
theorem witness_constChain_meetsContract
    (art : CompiledArtifact typedBinaryBackend witnessModule.program witnessEntries `constChain)
    (src : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible witnessModule src)
    (tgt : TargetOracle) :
    MeetsContract binaryModel art src tgt :=
  ScalarCaseProgram.binary_meetsContract witnessProgram_scalarCase art witness_constChain_accepted
    admissible (decl := witnessProgram.decls[2]) (t := .uint64) rfl rfl rfl tgt

/-- Concrete Tier 3 `MeetsContract binaryModel` theorem for `identity`. -/
theorem witness_identity_meetsContract
    (art : CompiledArtifact typedBinaryBackend witnessModule.program witnessEntries `identity)
    (src : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible witnessModule src)
    (tgt : TargetOracle) :
    MeetsContract binaryModel art src tgt :=
  ScalarCaseProgram.binary_meetsContract witnessProgram_scalarCase art witness_identity_accepted
    admissible (decl := witnessProgram.decls[1]) (t := .uint64) rfl rfl rfl tgt

/-- Concrete non-vacuous Tier 3 `MeetsContract binaryModel` theorem for the
cached nullary constant `answer` (`{ decls := #[answerDecl] }`, `binarySlots art = [`answer]`). -/
theorem witness_answer_meetsContract
    (art : CompiledArtifact typedBinaryBackend answerModule.program #[`answer] `answer)
    (src : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible answerModule src)
    (tgt : TargetOracle) :
    MeetsContract binaryModel art src tgt :=
  ScalarCaseProgram.binary_meetsContract_nullary answerProgram_scalarCase art
    witness_answer_accepted admissible (decl := answerProgram.decls[0]) (t := .uint64)
    rfl rfl rfl tgt

-- Executable end-to-end check: production `typedBinaryBackend.compile`
-- succeeds on `witnessProgram`, produces `.wasm` bytes within `maxBinaryBytes`,
-- decodes cleanly, is self-contained (`binaryImports = []`), and agrees with
-- source execution across all 256 `UInt8` inputs for `choose`, plus `identity`
-- and `constChain`.
#guard match typedBinaryBackend.compile witnessProgram witnessEntries with
  | .error _ => false
  | .ok art =>
    art.bytes.size ≤ maxBinaryBytes &&
    (binaryImports art).isEmpty &&
    (binarySlots art).isEmpty &&
    match typedBinaryBackend.lookupExport art `choose,
          typedBinaryBackend.lookupExport art `identity,
          typedBinaryBackend.lookupExport art `constChain,
          decodeWasmModule art.bytes with
    | some (chooseIdx, _), some (idIdx, _), some (chainIdx, _), .ok decoded =>
      let chooseOk := (List.range 256).all fun n =>
        let u := n.toUInt8
        let expected : UInt64 := if n == 0 then 37 else 91
        let init : TargetInit := {
          args := #[.word32 (Word32.ofUInt8 u), .word64 37, .word64 91]
          hostAddrs := []
          state := { mem := MemoryState.initial, caches := [] }
          world := 0 }
        let st := binaryInitialStore decoded (binarySlots art) init
        match Wasm.run 64 decoded chooseIdx st (binaryEntryArgs init) {} with
        | .Success [.i64 r] f =>
          match readPanicReports f.mem (reportDescriptor decoded) with
          | .ok (reps, false) => r == expected && reps.isEmpty
          | _ => false
        | _ => false
      let idInit : TargetInit := {
        args := #[.word64 12345]
        hostAddrs := []
        state := { mem := MemoryState.initial, caches := [] }
        world := 0 }
      let chainInit := idInit
      let idOk := match Wasm.run 64 decoded idIdx (binaryInitialStore decoded (binarySlots art) idInit)
          (binaryEntryArgs idInit) {} with
        | .Success [.i64 r] _ => r == 12345
        | _ => false
      let chainOk := match Wasm.run 64 decoded chainIdx (binaryInitialStore decoded (binarySlots art) chainInit)
          (binaryEntryArgs chainInit) {} with
        | .Success [.i64 r] _ => r == 42
        | _ => false
      chooseOk && idOk && chainOk
    | _, _, _, _ => false

-- Nullary constant `answerDecl` now receives a cache slot in the compiled binary.
#guard match typedBinaryBackend.compile { decls := #[answerDecl] } #[`answer] with
  | .error _ => false
  | .ok art =>
    art.bytes.size ≤ maxBinaryBytes &&
    (binaryImports art).isEmpty &&
    binarySlots art == [`answer] &&
    match typedBinaryBackend.lookupExport art `answer, decodeWasmModule art.bytes with
    | some (ansIdx, _), .ok decoded =>
      let ansInit : TargetInit := {
        args := #[]
        hostAddrs := []
        state := { mem := MemoryState.initial, caches := [] }
        world := 0 }
      match Wasm.run 128 decoded ansIdx (binaryInitialStore decoded (binarySlots art) ansInit)
          (binaryEntryArgs ansInit) {} with
      | .Success [.i64 r] _ => r == 7
      | _ => false
    | _, _ => false

end Witness

/-! ## 6. Axiom audits for every public theorem -/

#print axioms FirTalos.Binary.BinaryPureBridge.binaryCompiled_pure_facts
#print axioms FirTalos.Binary.BinaryPureBridge.binaryInitialStore_pure_facts
#print axioms FirTalos.Binary.BinaryPureBridge.binaryModel_behaves_of_pure_run
#print axioms FirTalos.Binary.BinaryScalarContract.ScalarBody.callFree
#print axioms FirTalos.Binary.BinaryScalarContract.ScalarCaseDecl.callFree_and_unchanged
#print axioms FirTalos.Binary.BinaryScalarContract.ScalarProgram.scalarCase
#print axioms FirTalos.Binary.BinaryScalarContract.ScalarCaseProgram.pureLowered
#print axioms FirTalos.Binary.BinaryScalarContract.ScalarCaseProgram.binary_meetsContract
#print axioms FirTalos.Binary.BinaryScalarContract.ScalarCaseProgram.binary_meetsContract_nullary
#print axioms FirTalos.Binary.BinaryScalarContract.ScalarCaseProgram.binary_meetsContract_anyArity
#print axioms FirTalos.Binary.BinaryScalarContract.ScalarProgram.binary_meetsContract
#print axioms FirTalos.Binary.BinaryScalarContract.ScalarProgram.binary_meetsContract_nullary
#print axioms FirTalos.Binary.BinaryScalarContract.ScalarProgram.binary_meetsContract_anyArity
#print axioms FirTalos.Binary.BinaryScalarContract.ReturnProgram.binary_meetsContract
#print axioms FirTalos.Binary.BinaryScalarContract.binary_covers_of_linked_encode
#print axioms FirTalos.Binary.BinaryScalarContract.witnessProgram_scalarCase
#print axioms FirTalos.Binary.BinaryScalarContract.witness_choose_accepted
#print axioms FirTalos.Binary.BinaryScalarContract.witness_identity_accepted
#print axioms FirTalos.Binary.BinaryScalarContract.witness_constChain_accepted
#print axioms FirTalos.Binary.BinaryScalarContract.witness_choose_meetsContract
#print axioms FirTalos.Binary.BinaryScalarContract.witness_constChain_meetsContract
#print axioms FirTalos.Binary.BinaryScalarContract.witness_identity_meetsContract
#print axioms FirTalos.Binary.BinaryScalarContract.answerProgram_scalarCase
#print axioms FirTalos.Binary.BinaryScalarContract.witness_answer_accepted
#print axioms FirTalos.Binary.BinaryScalarContract.witness_answer_meetsContract

end FirTalos.Binary.BinaryScalarContract

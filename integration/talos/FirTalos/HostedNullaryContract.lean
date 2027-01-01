import FirTalos.HostedScalarNullary
import FirTalos.HostedScalarCoverage
import FirTalos.HostedInstanceStart
import Fir.LeanIR.InterpreterExamples

/-!
# Cached ground and lazy scalar exports

Every nullary non-void non-erased scalar constant receives a dedicated
cache slot in `cachedDeclarationNames` and is routed through `CachedExport.route`.
On a warm cache hit the routed export returns the cached lane immediately;
on a cold cache miss it evaluates the scalar body, publishes the result via
`.cacheSet`, updates the slot globals, and returns the lane.

Both cases (as well as regular entries in mixed modules) are discharged
non-vacuously by `compiled_meetsContract_hosted`, accompanied by an
executable and kernel-checked nullary witness (`nullaryAnswerProgram`).
-/

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace Fir.Compiler.Primitives
open Fir.Compiler (concreteOfScalar)
open private initializeCacheSlots readDeclaredCaches readDeclaredCachesFrom from FirTalos.HostedCacheState

variable {mod : Spec.Module} {entry : Name} {entries : Array Name} {decl : Spec.Decl}
  {t : ScalarType} {input : SourceInput} {init : TargetInit} {tables : ClosureTables}
  {oracle : Spec.ExternalOracle .bits32} {src : Spec.ExternalOracle .bits32}

private theorem initializeCacheSlots_nil (store : Wasm.Store Host)
    (decls : List (Name × AbiKind)) (index : Nat) :
    initializeCacheSlots store decls [] index = store := by
  induction decls generalizing index with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨nm, kd⟩
    unfold initializeCacheSlots
    split
    · rfl
    · simp only [List.lookup_nil]
      exact ih (index + 1)

private theorem initializeInstance_nil (art : HostedArtifact) (init : TargetInit)
    (externals : ConcreteExternalImpl) (empty : init.state.caches = []) :
    initializeInstance art init externals = entryStore art init externals := by
  unfold initializeInstance
  rw [empty]
  exact initializeCacheSlots_nil _ _ 0

private theorem readDeclaredCachesFrom_entryStore_zero
    (art : HostedArtifact) (init : TargetInit) (externals : ConcreteExternalImpl) :
    ∀ (decls : List (Name × AbiKind)) (index : Nat),
      (∀ i n k, decls[i]? = some (n, k) →
        (cacheDeclarations art.symbolic)[index + i]? = some (n, k)) →
      readDeclaredCachesFrom decls (entryStore art init externals) index = []
  | [], _, _ => rfl
  | (nm, kd) :: rest, index, hAt => by
    have hHead : (cacheDeclarations art.symbolic)[index]? = some (nm, kd) := by
      simpa using hAt 0 nm kd rfl
    have hEmpty := cacheDeclarations_entryStore_empty art init externals index nm kd hHead
    have hTail : readDeclaredCachesFrom rest (entryStore art init externals) (index + 1) = [] :=
      readDeclaredCachesFrom_entryStore_zero art init externals rest (index + 1)
        (fun i n k h => by
          have := hAt (i + 1) n k h
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
    unfold readDeclaredCachesFrom
    rw [hTail, hEmpty.flag]
    rfl

private theorem readInstance_entryStore_nil (art : HostedArtifact) (init : TargetInit)
    (externals : ConcreteExternalImpl) (empty : init.state.caches = []) :
    readInstance art init (entryStore art init externals) = [] := by
  unfold readInstance readDeclaredCaches
  dsimp only
  rw [readDeclaredCachesFrom_entryStore_zero art init externals (cacheDeclarations art.symbolic) 0
    (fun i n k h => by simpa using h), empty]
  rfl

/-- The contract applies to a real input at every unary scalar signature
in any `ScalarProgram` (including modules that also define cached nullary
constants). Execution from initial memory and empty caches terminates with
a concrete result, empty trace, and unchanged initial memory. -/
theorem ScalarProgram.unary_terminates
    (fragment : ScalarProgram mod.program)
    (compiled : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod src)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    {param : Spec.Param} (unary : decl.params = #[param])
    (value : Spec.ScalarValue .bits32)
    (paramType : ImpureType.ofExpr? param.type = some (.scalar value.type))
    (services : HostServices) (oracle : TargetOracle) :
    let model := hostedModel services
    let input : SourceInput := ⟨#[.scalar value], [], {}⟩
    ∃ arg result : ConcreteValue,
      let init : TargetInit := ⟨#[arg], [], ⟨MemoryState.initial, []⟩, 0⟩
      LegalInput mod entry (model.slots compiled.artifact) src
        (model.HeapRel compiled.artifact) model.AbiMatches compiled.abi input ∧
      RelatedStart (model.HeapRel compiled.artifact) compiled input init ∧
      ∀ out, model.Behaves oracle compiled.artifact compiled.exportSymbol init out ↔
        out = .terminates #[] 0 ⟨⟨init.state,result⟩,[]⟩ := by
  obtain ⟨legal, related⟩ := regularUnaryScalarInput_legal_and_relatedStart
    (slots := instanceSlots compiled.artifact) (src := src)
    compiled (hostedBackend_abi compiled accepted.start.1)
    found unary paramType regular (ClosureTables.ofModule compiled.artifact.symbolic)
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨_, count, code, chain⟩ := fragment _ mem
  obtain ⟨_, hosts, resolved⟩ := fragment.compiled compiled accepted
  obtain ⟨_, _, f, selected, translated⟩ := compiled_function compiled
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted.1 legal.args legal.owned admissible
  let init : TargetInit := ⟨#[concreteOfScalar value], [], ⟨MemoryState.initial, []⟩, 0⟩
  have ⟨_, _, _, args⟩ := related
  obtain ⟨d, lookup, inputs⟩ := legal.args.params
  rw [found] at lookup; cases lookup
  obtain ⟨ty, resultTy, entered⟩ :=
    regular_start (oracle := src) accepted found regular code inputs
  rw [scalar] at resultTy; cases resultTy
  have unique := checkedModule_declarationParams_nodup accepted.start.1 found
  have lower := direct_lowered compiled accepted found code chain
    (Fir.Compiler.CacheArity.regular_not_cached mod entry accepted.start.1 found regular)
  obtain ⟨order, compiledBody⟩ := regular_lower unique code lower
  obtain ⟨image⟩ := entry_locals (ty := .scalar t) order unique inputs args translated
  unfold FirTalos.function at translated
  cases prog : instructions compiled.artifact.symbolic compiled.exportSymbol.symbolicFunction []
      compiled.exportSymbol.symbolicFunction.body with
  | error => simp [prog, bind, Except.bind] at translated
  | ok codeWasm =>
    simp [prog, bind, Except.bind, pure, Except.pure] at translated
    subst f
    let art : HostedArtifact := compiled.artifact
    let sym : HostedExport := compiled.exportSymbol
    have hInitEq : initializeInstance art init (services.externals oracle) =
        entryStore art init (services.externals oracle) :=
      initializeInstance_nil art init (services.externals oracle) rfl
    have hReadEq : readInstance art init
        (entryStore art init (services.externals oracle)) = [] :=
      readInstance_entryStore_nil art init (services.externals oracle) rfl
    obtain ⟨v, result, _, _, _, terminal⟩ := chain.run (time := 0) (ty := t)
      (outer := functionTerminal art.symbolic sym.symbolicFunction)
      (store := entryStore art init (services.externals oracle))
      (cache := readInstance art init)
      (trap := services.trap oracle) (wm := art.adapted.wasmModule) (env := hosts.env)
      evidence entered rfl compiledBody prog image rfl rfl
    refine ⟨concreteOfScalar value, result, legal, related, fun out => ?_⟩
    change (∃ raw, instanceRunsIn .frontier services oracle art sym init raw ∧
        out = keepHost init raw) ↔ _
    unfold instanceRunsIn
    dsimp only
    rw [hInitEq]
    have hNoFail : (entryStore art init (services.externals oracle)).host.failure?.isSome = false := rfl
    have hRes : resolveHostsIn .frontier art.symbolic = .ok hosts := resolved
    have hSel : art.adapted.wasmModule.funcs[sym.sourceIndex]? = some {
        params := sym.symbolicFunction.params.toList.map fun entry => abiKind entry.2
        locals := sym.symbolicFunction.locals.toList.map fun entry => abiKind entry.2
        body := codeWasm ++ functionTerminal art.symbolic sym.symbolicFunction
        results := sym.symbolicFunction.results.toList.map abiKind } := selected
    simp only [hNoFail, Bool.false_eq_true, ↓reduceIte, rawAtIn, hRes, hSel]
    constructor
    · rintro ⟨raw, ⟨outRun, hRun, rfl⟩, rfl⟩
      have hEq := TraceRuns.unique
        (HostedRuntimeLaws.resolvedTargetTraceStepLaw art.adaptedFromSource resolved)
        hRun (.finite terminal)
      subst hEq
      rw [hReadEq]
      simp [filterMapEvents, keepHost, entryStore, FirTalos.Concrete.initialStore,
        FirTalos.Concrete.initialHost, init]
    · intro hOut
      subst hOut
      refine ⟨.terminates #[] 0 ⟨⟨MemoryState.initial, []⟩, result⟩, ⟨_, .finite terminal, ?_⟩, rfl⟩
      rw [hReadEq]
      simp [filterMapEvents, entryStore, FirTalos.Concrete.initialStore,
        FirTalos.Concrete.initialHost, init]

/-- All legal calls to a requested nullary scalar export (ground or lazy,
warm cache hit or cold cache miss) satisfy the hosted contract non-vacuously. -/
theorem ScalarProgram.meetsContract_nullary
    (fragment : ScalarProgram mod.program)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (request : entry ∈ entries)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (target : TargetOracle) :
    MeetsContract (hostedModel hostedServices) art oracle target := by
  have _ := found; have _ := nullary; have _ := scalar
  exact compiled_meetsContract_hosted art oracle target accepted
    (closuresReady_of_compile art) request admissible
    (fragment.oracleRel _ oracle target)

/-- A scalar result suffices for arbitrary accepted entry arities, including
cached ground and lazy nullary exports as well as regular entries. The
artifact is chosen before oracles. -/
theorem ScalarProgram.compile_meetsContract_anyArity {t : ScalarType}
    (fragment : ScalarProgram mod.program) (accepted : Accepted mod entry)
    (supported : FirTalos.hostedBackend.Supported mod.program entries) (member : entry ∈ entries)
    (found : mod.program.findDecl? entry = some decl)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t)) :
    ∃ art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry,
      PublicImported mod ((hostedModel hostedServices).imports art.artifact) ∧
        ∀ src, Spec.ExternalOracle.Admissible mod src → ∀ oracle,
          MeetsContract (hostedModel hostedServices) art src oracle := by
  obtain ⟨art⟩ := fragment.covers accepted supported member
  refine ⟨art, ?_, ?_⟩
  · intro external present attr eq
    obtain ⟨_, _, ret, _⟩ := fragment _ present
    rw [ret] at eq
    contradiction
  · intro src admissible oracle
    cases empty : decl.params.isEmpty with
    | true =>
      exact fragment.meetsContract_nullary art accepted admissible member found empty scalar oracle
    | false =>
      exact fragment.meetsContract art accepted admissible found
        (regular_of_nonempty_params accepted found empty) scalar oracle

section NullaryWitness

open Fir.LeanIR.InterpreterExamples

def nullaryAnswerDecl : Spec.Decl :=
  Fir.LeanIR.InterpreterExamples.decl `answer #[] u64Type
    (.code (.let (letDecl x u64Type (.lit (.uint64 42))) (.return x)))

def nullaryAnswerProgram : ImpureProgram :=
  { decls := #[nullaryAnswerDecl] }

def nullaryAnswerModule : Spec.Module :=
  Spec.Module.ofProgram nullaryAnswerProgram fun _ => { initClass := .closedLazy }

/-- Non-vacuity witness: `nullaryAnswerProgram` is a genuine nullary `ScalarProgram`. -/
theorem nullaryAnswerProgram_scalar : ScalarProgram nullaryAnswerProgram := by
  intro d hd
  simp only [nullaryAnswerProgram, List.mem_toArray, List.mem_singleton] at hd
  subst hd
  refine ⟨_, 1, rfl, .bind (d := letDecl x u64Type (.lit (.uint64 42)))
    (lit := .uint64 42) rfl (by rintro ⟨_, h⟩; cases h) (.done x)⟩

theorem nullaryAnswer_accepted : Accepted nullaryAnswerModule `answer := by
  refine .of_tier1 ?_ (Fir.Compiler.Unrefined.unrefined_of_program (by decide_cbv))
  unfold Spec.checkTier1Ownership Spec.checkWith
  have hMod : Spec.checkModule .bits32 nullaryAnswerModule = true := by cbv
  rw [hMod]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hCert : (Spec.RC.certify true .bits32 nullaryAnswerModule `answer).isOk = true := by
    decide +kernel
  cases hC : Spec.RC.certify true .bits32 nullaryAnswerModule `answer with
  | ok _ => rfl
  | error e => simp [hC, Except.isOk, Except.toBool] at hCert

/-- Non-vacuous hosted contract instantiation for the cached nullary export `answer`. -/
theorem nullaryAnswer_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend nullaryAnswerModule.program #[`answer] `answer)
    (src : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible nullaryAnswerModule src)
    (tgt : TargetOracle) :
    MeetsContract (hostedModel hostedServices) art src tgt :=
  ScalarProgram.meetsContract_nullary nullaryAnswerProgram_scalar art nullaryAnswer_accepted
    admissible (by simp) (decl := nullaryAnswerDecl) (t := .uint64) rfl rfl rfl tgt

/-- Non-vacuous end-to-end compilation + contract witness for nullary `answer`. -/
theorem nullaryAnswer_compile_meetsContract :
    ∃ art : CompiledArtifact FirTalos.hostedBackend nullaryAnswerModule.program #[`answer] `answer,
      PublicImported nullaryAnswerModule ((hostedModel hostedServices).imports art.artifact) ∧
        ∀ src, Spec.ExternalOracle.Admissible nullaryAnswerModule src → ∀ oracle,
          MeetsContract (hostedModel hostedServices) art src oracle :=
  ScalarProgram.compile_meetsContract_anyArity nullaryAnswerProgram_scalar nullaryAnswer_accepted
    ⟨by unfold Fir.Wasm.WasmSupported; cbv, by decide +kernel, fun e he => by
      simp only [List.mem_toArray, List.mem_singleton] at he
      subst he
      exact ⟨nullaryAnswerDecl, by simp [nullaryAnswerModule, nullaryAnswerProgram, Spec.Module.ofProgram], rfl, _, rfl⟩⟩
    (by simp) (decl := nullaryAnswerDecl) (t := .uint64) rfl rfl

-- Executable non-vacuity check: `answer` receives a cache slot in `cachedDeclarationNames`,
-- compiles under `hostedBackend` with `instanceSlots art = [`answer]`, and returns 42 on
-- both cold cache miss (populating slot `answer`) and warm cache hit.
#guard Fir.Wasm.cachedDeclarationNames nullaryAnswerProgram == #[`answer]
#guard match hostedBackend.compile nullaryAnswerProgram #[`answer] with
  | .error _ => false
  | .ok art =>
    instanceSlots art == [`answer] &&
    match hostedBackend.lookupExport art `answer, FirTalos.Concrete.resolveHosts art.symbolic with
    | some (sym, _), .ok hosts =>
      let initCold : TargetInit := ⟨#[], [], ⟨MemoryState.initial, []⟩, 0⟩
      let stCold := initializeInstance art initCold rejectExternalImpl
      let okCold := match Wasm.run 64 art.adapted.wasmModule sym.functionIndex stCold [] hosts.env with
        | .Success [.i64 42] f => readInstance art initCold f == [(`answer, .word64 42)]
        | _ => false
      let initWarm : TargetInit := ⟨#[], [], ⟨MemoryState.initial, [(`answer, .word64 42)]⟩, 0⟩
      let stWarm := initializeInstance art initWarm rejectExternalImpl
      let okWarm := match Wasm.run 64 art.adapted.wasmModule sym.functionIndex stWarm [] hosts.env with
        | .Success [.i64 42] f => readInstance art initWarm f == [(`answer, .word64 42)]
        | _ => false
      okCold && okWarm
    | _, _ => false

end NullaryWitness

end FirTalos.HostedSteps

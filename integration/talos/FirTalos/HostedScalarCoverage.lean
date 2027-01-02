module

public import Fir.Compiler.ScalarLowering
public import Fir.Compiler.RoutedCoverage
public import FirTalos.HostedScalarPhysical
public import FirTalos.HostedSimpleGround
public import FirTalos.HostedValidate.Artifact
public import FirTalos.Binary.LowerStorage
import all FirTalos.HostedValidate.Lower

/-!
# End-to-end coverage for inline scalar literal chains

All declarations may bind any number of inline scalar literals before
returning any in-scope variable, at any arity (regular or nullary).
Source admission supplies scope, literal, and type information. For
non-nullary modules `ScalarProgram.lowered` validates directly via the
physical scalar validator; for arbitrary-arity modules (including cached
nullary constants) `ScalarProgram.covers` composes `RoutedCoverage`,
`HostedValidate`, and `hostedBackend` stage resolution.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Coverage Fir.Wasm Fir.Wasm.Concrete.SpecHeap FirTalos.Correctness
open FirTalos.HostedValidate FirTalos.Binary.LowerStorage
open private strictFlow_empty_of_lower from FirTalos.HostedValidate.Lower

variable {mod : Spec.Module} {entry : Name} {entries : Array Name} {decl : Spec.Decl}

private theorem ScalarBody.toChain {code : Spec.Code} {count : Nat}
    (chain : ScalarBody code count) :
    ∃ lets x, code = scalarLiteralLetChainCode lets x ∧
      ∀ d ∈ lets, ∃ lit, d.value = .lit lit ∧ ¬∃ p, RuntimeLiteral lit p := by
  induction chain with
  | done x => exact ⟨[], x, rfl, by simp⟩
  | @bind d lit tail n value scalar rest ih =>
    obtain ⟨lets, x, eq, facts⟩ := ih
    subst tail
    refine ⟨d :: lets, x, rfl, ?_⟩
    intro b member
    rcases List.mem_cons.mp member with rfl | inTail
    · exact ⟨lit,value,scalar⟩
    · exact facts _ inTail

private def physicalChain (f : Wasm.Function) : Prop :=
  PhysicalScalar (f.params ++ f.locals) f.results f.body

private theorem ScalarProgram.row {p : ImpureProgram}
    (fragment : ScalarProgram p) (supported : WasmSupported p)
    (d : Spec.Decl) (member : d ∈ p.decls) :
    CompilesRow p physicalChain d := by
  obtain ⟨body, n, code, chain⟩ := fragment d member
  obtain ⟨lets, x, eq, shape⟩ := chain.toChain
  subst body
  obtain ⟨fn, actual, result, lowered, lookup, compatible, results, facts⟩ :=
    lowerDecl_supportedScalarLiteralLetChain_row
      (cachedDeclarations := #[]) (closureCandidates? := none) supported member code shape
  refine ⟨fn, lowered, ?_, ?_⟩
  · intro m
    exact validateFunction_loweredScalarLiteralLetChain_fromTables
      supported member code lowered lookup compatible results facts
  · intro m f adapted
    exact translatedScalar supported member code lowered lookup compatible results facts chain adapted

/-- The actual lowering, checked tail-call pass, adapter and Wasm validator
succeed with empty initializers and runtime operations on parameterized
scalar modules. -/
theorem ScalarProgram.lowered (fragment : ScalarProgram mod.program)
    (nonempty : ∀ d ∈ mod.program.decls, d.params.isEmpty = false)
    (supported : WasmSupported mod.program) (unique : mod.program.NamesUnique) :
    ∃ source, lower mod.program = .ok source ∧ lowerWithTailCalls mod.program = .ok source ∧
      source.initializers = #[] ∧ source.runtimeOperations = #[] ∧
      ∃ a, adapt source Fir.Wasm.Symbol.spelling = .ok a :=
  fragment.lowered_of_rows nonempty (GeneralCoverage.noApplyNameCollision_of_wasmSupported supported) unique
    (fragment.row supported) validateScalars

/-- Every runtime operation in a lowered `ScalarProgram` is a declared
`.cacheSet` operation (zero closure or allocation runtime operations). -/
theorem ScalarProgram.cacheOnly_runtimeOperations (fragment : ScalarProgram mod.program)
    (checked : Spec.checkModule .bits32 mod = true) {raw : Fir.Wasm.Module}
    (hRaw : lower mod.program = .ok raw) :
    ∀ op ∈ raw.runtimeOperations, ∃ name kind, op = .cacheSet name kind := by
  have hNoRt := fragment.no_runtime checked hRaw
  obtain ⟨declared, _, hOpsEq⟩ := (Coverage.lower_success_field_equations hRaw).2.2.1
  rw [hOpsEq, hNoRt]
  exact addDeclaredCacheOps_cacheSet _ _

/-- The hosted backend satisfies the coverage obligation on all
inline scalar-literal modules of arbitrary arity (regular, nullary, or
mixed) and every admitted export set. -/
theorem ScalarProgram.covers (fragment : ScalarProgram mod.program)
    (accepted : Accepted mod entry) (supported : FirTalos.hostedBackend.Supported mod.program entries)
    (member : entry ∈ entries) :
    Nonempty (CompiledArtifact FirTalos.hostedBackend mod.program entries entry) := by
  change SupportedEntries mod.program entries at supported
  obtain ⟨raw, lowered, routed, hRaw, hValRaw, hLow, hValLow, hRoute, hValRouted, _⟩ :=
    RoutedCoverage.routed_ok_of_accepted accepted supported
  have hStrictLow : ∀ fn ∈ lowered.functions.toList, StrictFlow lowered fn [] [] fn.body [] := by
    have hLowDef := hLow
    simp only [lowerWithTailCalls, hRaw, Except.mapError, Bind.bind, Except.bind] at hLowDef
    cases eq : Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls raw true with
    | error e => rw [eq] at hLowDef; cases hLowDef
    | ok result =>
      rw [eq] at hLowDef
      simp only [pure, Except.pure, Except.ok.injEq] at hLowDef
      rw [← hLowDef]
      exact strictFlow_of_tailCall hValRaw eq
        (strictFlow_empty_of_lower (accepted_start accepted).1 hRaw hValRaw)
        (functionBodyFallsThrough_false_of_lower hRaw)
  have hStrictRouted : ∀ fn ∈ routed.functions.toList, StrictBody routed fn :=
    strictBody_of_route hValLow hRoute hValRouted (fun fn m => ⟨[], hStrictLow fn m⟩)
  have hImg := (ExportRoutingRefinement.route_image hValLow hRoute).1
  have hNoMem : routed.memory = none := by
    rw [hImg.data]
    exact (lowerWithTailCalls_empty_storage hLow).2.2.1
  obtain ⟨target, hAdapt⟩ := adapt_ok_of_validateModule_noMemory hValRouted hNoMem
    (fun _ _ h => Fir.Wasm.Symbol.spelling_inj h) hStrictRouted
  have hClos : ClosuresResolve routed := by
    intro _ _ _ _ _ hUsed
    have hOpsRaw : routed.runtimeOperations = raw.runtimeOperations := by
      have hOpsLow := (Coverage.lowerWithTailCalls_preserves_module_tables hLow)
      obtain ⟨raw', hRaw', _, _, _, hOpsEq, _⟩ := hOpsLow
      cases Option.some.inj (by rw [← Except.ok.inj (hRaw'.symm.trans hRaw)] : some raw' = some raw)
      exact hImg.operations.trans hOpsEq
    rw [hOpsRaw] at hUsed
    obtain ⟨_, _, hEq⟩ := fragment.cacheOnly_runtimeOperations (accepted_start accepted).1 hRaw _ hUsed
    cases hEq
  exact hostedBackend_compiles_and_resolves_of_successful_stages supported member hLow hRoute hClos hAdapt

/-- Every `ScalarProgram` has zero external declarations, so `OracleRel`
holds trivially for every source and target oracle. -/
theorem ScalarProgram.oracleRel (fragment : ScalarProgram mod.program)
    (H : HeapRelation) (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) :
    OracleRel mod H src tgt := by
  intro _ _ _ _ _ _ wf _ _ _ _
  obtain ⟨_, d, found, ext, _⟩ := wf
  have mem : d ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨_, _, code, _⟩ := fragment d mem
  rw [code] at ext
  cases ext

/-- Every accepted regular entry returning a scalar in an arbitrary
compiled `ScalarProgram` (even when the module also contains cached nullary
constants) meets the hosted contract. -/
theorem ScalarProgram.meetsContract
    (fragment : ScalarProgram mod.program)
    (compiled : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod src)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (oracle : TargetOracle) :
    MeetsContract (hostedModel hostedServices) compiled src oracle :=
  compiled_meetsContract_of_protocol compiled src oracle accepted
    (closuresReady_of_compile compiled) admissible
    (fragment.oracleRel _ src oracle).paid (.inl regular)

/-- Starting at the admitted source program, obtain a *single* artifact
for the regular scalar entry. It satisfies the public import condition and
`MeetsContract` for every admissible source oracle and target oracle. -/
theorem ScalarProgram.compile_meetsContract {t : ScalarType}
    (fragment : ScalarProgram mod.program) (accepted : Accepted mod entry)
    (supported : FirTalos.hostedBackend.Supported mod.program entries) (member : entry ∈ entries)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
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
    exact fragment.meetsContract art accepted admissible found regular scalar oracle

end FirTalos.HostedSteps

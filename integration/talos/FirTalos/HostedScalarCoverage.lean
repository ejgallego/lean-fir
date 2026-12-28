import Fir.Compiler.ScalarLowering
import FirTalos.HostedScalarPhysical

/-!
# End-to-end coverage for inline scalar literal chains

All declarations may bind any number of inline scalar literals before
returning any in-scope variable. Source admission supplies scope, literal
and type information. The same row of declaration lowering supplies the
facts for the symbolic checker and the physical code shape for Talos.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Coverage Fir.Wasm Fir.Wasm.Concrete.SpecHeap FirTalos.Correctness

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
succeed using only admission, the source shape, and unique names. -/
theorem ScalarProgram.lowered (fragment : ScalarProgram mod.program)
    (supported : WasmSupported mod.program) (unique : mod.program.NamesUnique) :
    ∃ source, lower mod.program = .ok source ∧ lowerWithTailCalls mod.program = .ok source ∧
      source.initializers = #[] ∧ source.runtimeOperations = #[] ∧
      ∃ a, adapt source Fir.Wasm.Symbol.spelling = .ok a :=
  fragment.lowered_of_rows (GeneralCoverage.noApplyNameCollision_of_wasmSupported supported) unique
    (fragment.row supported) validateScalars

open private route_empty from FirTalos.HostedScalarModule

/-- The hosted backend satisfies the coverage obligation on all
inline scalar-literal modules and every admitted export set. -/
theorem ScalarProgram.covers (fragment : ScalarProgram mod.program)
    (accepted : WideAccepted mod entry) (supported : FirTalos.hostedBackend.Supported mod.program entries)
    (member : entry ∈ entries) :
    Nonempty (CompiledArtifact FirTalos.hostedBackend mod.program entries entry) := by
  change SupportedEntries mod.program entries at supported
  obtain ⟨source, _, compiled, empty, idle, a, ok⟩ :=
    fragment.lowered supported.1 (Spec.checkModule_sound (WideCheck.wide_start accepted.1).1).typed.names
  exact hostedBackend_compiles_and_resolves_of_successful_stages supported member compiled
    (route_empty empty entries) (fun _ _ _ _ _ used => by simp [idle] at used) ok

/-- Starting at the admitted source program, obtain a *single* artifact
for the regular scalar entry. It satisfies the public import condition and all
fixed-artifact duties for every choice of hosted services and oracles. -/
theorem ScalarProgram.compile_meetsContract {t : ScalarType}
    (fragment : ScalarProgram mod.program) (accepted : WideAccepted mod entry)
    (supported : FirTalos.hostedBackend.Supported mod.program entries) (member : entry ∈ entries)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t)) :
    ∃ art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry,
      ∀ services : HostServices, PublicImported mod ((hostedModel services).imports art.artifact) ∧
        ∀ src, Spec.ExternalOracle.Admissible mod src → ∀ oracle,
          MeetsContract (hostedModel services) art src oracle := by
  obtain ⟨art⟩ := fragment.covers accepted supported member
  refine ⟨art, fun services => ⟨?_, ?_⟩⟩
  · intro external present attr eq
    obtain ⟨_, _, ret, _⟩ := fragment _ present
    rw [ret] at eq
    contradiction
  · intro src admissible oracle
    exact fragment.meetsContract art accepted admissible found regular scalar services oracle

end FirTalos.HostedSteps

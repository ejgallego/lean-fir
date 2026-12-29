import FirTalos.Binary.JointTheorem
import FirTalos.Binary.ExternalWordSource

/-!
# From the joint contract to `Correct`

`Correct binaryModel callPrimitives` speaks of every accepted program and of every pair of related hosts.
`tableContract` speaks of the host `callHost` and has premises on the program. `Gaps` lists what is between the two:
each field is one open obligation, and `correct_of_gaps` proves that nothing else is missing.

The bytes run without the host, so the target host occurs only in the certificate of the clause on headroom. That
certificate names a source host of its own, and `Gaps.certificate` is about this. If it named the source host of the
contract, the field would follow from the table: `headroom_of_source`.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.HostedSteps
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge
open private lowerExternalImport lower_success_externalImports from FirTalos.HostedCacheABI
open private filterMapM_extern_mem from FirTalos.HostedGeneralExternalCall

/-- What `tableContract` asks of one compiled program and `Correct` does not give. -/
structure Gaps {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) : Prop where
  /-- Each import of the lowered module has a helper. Too strong: the module keeps an import for a declaration that no
  function calls, for example `panicCore`. -/
  imports : ImportsCovered (fun m t => All.entry.covers m t ∨ (ClosureEntry.pair callHost).covers t) m art.artifact.source
  /-- The pass that drops decrements changes nothing. -/
  unchanged : WarmUnchanged art.artifact entries
  /-- A certificate of enough memory for a related host is one for the host of the table. -/
  certificate : ∀ {src tgt}, Hosts m callPrimitives (binaryHostRel art.artifact) src tgt → ∀ {input init},
    LegalInput m entry (binarySlots art.artifact) src (binaryHeapRel art.artifact) HostedAbiMatches art.abi input →
    RelatedStart (binaryHeapRel art.artifact) art input init →
    binaryHeadroom art.artifact tgt m entry input init → binaryHeadroom art.artifact (callHost m) m entry input init

/-- The binary imports nothing, so `PublicImported` makes every external declaration except `panicCore` private. -/
theorem private_of_publicImported {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry)
    (visible : PublicImported m (binaryImports art.artifact)) : PrivatePrimitives m := by
  intro f d found attr ext quiet
  have name := Array.find?_some found
  change (d.name == f) = true at name
  rw [beq_iff_eq] at name
  subst name
  have imported := visible d (Array.mem_of_find?_eq_some found) attr ext quiet
  rw [(binaryArtifact_selfContained_invariants art).2.2.2.2.1] at imported
  exact Bool.eq_false_iff.mpr fun pub => by simpa using imported pub

/-- Lowering keeps one import for each external declaration, whether a function calls it or not. -/
theorem external_imported {mod : Spec.Module} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact mod.program entries = .ok art) {n : Name} {d : Spec.Decl} {attr : ExternAttrData}
    (found : mod.program.findDecl? n = some d) (ext : d.value = .extern attr) :
    ∃ imp ∈ art.source.imports, imp.key = .external n := by
  obtain ⟨raw, rawLower, importsEq, _⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables (compileBinaryArtifact_source compiled)
  obtain ⟨externals, rows, shape⟩ := lower_success_externalImports rawLower
  have name : d.name = n := by simpa [Program.findDecl?] using Array.find?_some found
  have list : mod.program.decls.toList.filterMapM lowerExternalImport = .ok externals.toList := by
    rw [← Array.toList_filterMapM, rows]; rfl
  obtain ⟨imp, mem, made⟩ := filterMapM_extern_mem list
    (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)) ext
  exact ⟨imp, by rw [importsEq, shape]; exact Array.mem_append.mpr (.inr (Array.mem_toList_iff.mp mem)),
    by rw [(Fir.Wasm.externalImport_names made).1, name]⟩

/-- So the premise on the imports already covers the external declarations. -/
theorem externals_of_imports {m : Spec.Module} {entries : Array Name} {art : BinaryArtifact}
    {E : HelperEntry callPrimitives callHost} {K : ClosureEntry callHost}
    (compiled : compileBinaryArtifact m.program entries = .ok art)
    (imports : ImportsCovered (fun m t => E.covers m t ∨ K.covers t) m art.source) :
    CoversExternals (fun m n => E.covers m (.declaration n)) m := by
  rintro n ⟨d, found, attr, ext⟩
  obtain ⟨imp, mem, key⟩ := external_imported compiled found ext
  have covered := imports imp mem
  simp only [targetOf, key] at covered
  rcases covered with ⟨_, no, _⟩ | covered | closure
  · cases no
  · exact covered
  · obtain ⟨_, no, _⟩ := K.runtime closure
    cases no

/-- **One program, any related hosts.** -/
theorem meetsContract_of_gaps {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) (accepted : Accepted m entry)
    (visible : PublicImported m (binaryImports art.artifact)) (gaps : Gaps art)
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (hosts : Hosts m callPrimitives (binaryHostRel art.artifact) src tgt) : MeetsContract binaryModel art src tgt := by
  have compiled := (CompilerImports.binaryBackend_compile_ok_decomp CompiledDecode.typedExportLookup art.compiled).1
  obtain ⟨refines, room, cut⟩ := tableContract art accepted (private_of_publicImported art visible) hosts.admissible
    hosts.interprets (externals_of_imports compiled gaps.imports) gaps.imports gaps.unchanged
  exact ⟨refines, fun input init legal start fits => room input init legal start (gaps.certificate hosts legal start fits), cut⟩

/-- **The bridge**: if no accepted program has a gap, the compiler is correct for the binary model. -/
theorem correct_of_gaps
    (closed : ∀ {m : Spec.Module} {entry : Name} {entries : Array Name}
      (art : CompiledArtifact typedBinaryBackend m.program entries entry), Accepted m entry → entry ∈ entries →
      PublicImported m (binaryImports art.artifact) → Gaps art) : Correct binaryModel callPrimitives :=
  fun _ _ _ accepted request art io _ _ hosts => meetsContract_of_gaps art accepted io (closed art accepted request io) hosts

/-- A small run of the source host of the contract is a certificate for the host of the table. -/
theorem headroom_of_source {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry) (accepted : Accepted m entry)
    (priv : PrivatePrimitives m) (externals : CoversExternals (fun m n => All.entry.covers m (.declaration n)) m)
    {src : Spec.ExternalOracle .bits32} (admissible : Spec.ExternalOracle.Admissible m src)
    (agrees : Interprets m callPrimitives src) {input : SourceInput} {init : TargetInit}
    (base : ∃ base : Nat, base + floorBytes < Fir.Wasm.Concrete.wordModulus ∧ init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (small : SmallRun m src entry input) : binaryHeadroom art.artifact (callHost m) m entry input init :=
  let ⟨hosts, frugal⟩ := All.entry.served.certificate All.entry.quiet externals ⟨accepted, priv⟩ admissible agrees
  ⟨base, callPrimitives, src, hosts, frugal, small⟩

end FirTalos.Linking.Joint

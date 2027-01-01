import FirTalos.Binary.Outside.ProbePlacement
import FirTalos.Binary.Outside.ScreenOperations

/-!
# Both linking simulations with panic returns screened

The auxiliary restriction concerns successful calls only. It will be
removed pointwise on the hosted run using the source trace invariant.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare)

variable {prims : Primitives} {host : TableHost}
  {mod : Spec.Module} {entry n : Name} {entries : Array Name}

open Wasm FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.ExecSteps
open FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryPureBridge FirTalos.Binary.Endless
open FirTalos.Resident.Reuse Headroom

/-- The same table witnesses observation and bounded execution. -/
def ScreenOperations (K : ClosureEntry host) (before : FwModule) (art : BinaryArtifact)
    (hosted : HostedArtifact) (c : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) (slots : List Name) (g : Nat)
    (cells : Option (Nat × Nat)) : Prop :=
  let n := translated art.linked rows
  let T := Linker.table before art.linked c ρ
  let start := linkedReportFinish art.linked
  let count := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length
  let count' := art.linked.cacheGlobalKinds.size + art.linked.globals.size
  OperationsAt K before art hosted c ρ rows g cells (screen hosts.env) tgt
      (Sized (HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
        (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))) count count')
      (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted ∧
    OperationsAt K before art hosted c ρ rows g cells (screen (boundedEnv hosts.env)) tgt
      (Sized (RoomStore n T start g init.world (closureDispatch hosted.symbolic)
        (closureDescriptors hosted.symbolic)) count count')
      (shows (observer n slots init)) (fun _ => False) (fun _ => False)

local notation "Pair" => (ClosureEntry.pair host)

open FirTalos.Routed (RoutedLink)
open private hostedCompile_lower_and_route from FirTalos.HostedBackend

theorem ProbeFlow.screened (E : HelperEntry prims host)
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (priv : PrivatePrimitives mod)
    (calls : InScope (E.scope mod) mod entry artifact.artifact.source)
    (shut : Declines (E.scope mod) (host (ClosureTables.ofModule h.artifact.symbolic).descriptors mod)) :
    let art := artifact.artifact
    ∃ R c ρ d, MixedParts artifact h R ∧ Linker.Layout R art.linked c ρ ∧
      FloorLinked (prepare art.source) art.linked d c ρ ∧
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ g, Linker.HeapStart art.linked g →
      ∃ cells, (cells.isSome = true ↔ ∃ row ∈ art.source.imports, ClosureCall (targetOf art.source row)) ∧
        AppCells Pair art.linked (FirTalos.Binary.CompiledTransport.translated art.linked rows) ρ
          art.source.cacheGlobalCount g cells ∧
        ∀ init, ScreenOperations Pair R art h.artifact c ρ rows hosts
          (typedTarget mod (ClosureTables.ofModule h.artifact.symbolic)
            (host (ClosureTables.ofModule h.artifact.symbolic).descriptors mod)) init (binarySlots art) g cells := by
  intro art
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  obtain ⟨R, link⟩ := RoutedLink.compiled (entry := entry) compiled h
  have warm := WarmImports.compiled compiled h.compiled link
  have external : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → ExternalDecl mod n := by
    intro i mem n key
    obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem key
    exact ⟨d, found, attr, ext⟩
  have hier := calls.names
  have fresh : ∀ n, ExternalDecl mod n → ∀ f ∈ art.source.functions,
      n ≠ Fir.Wasm.Emit.BinaryNames.reference art.source f.name := by
    rintro n ⟨d, found, attr, ext⟩
    exact external_fresh (mod := mod) compiled n d attr found ext
  have absent : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → ∀ f ∈ art.linked.functions, f.name ≠ n := by
    intro i mem n key
    obtain ⟨d, found, attr, ext⟩ := external i mem n key
    exact ExternalNames.hierarchical_absent (m := mod) compiled (ExternalNames.closed_steps _ _) found ext
      (hier n (Renaming.mem_externals.mpr ⟨i, mem, by simp [Fir.Wasm.Import.declaration?, key]⟩))
  have constants : ConstantsKept art h.artifact := by
    obtain ⟨source, lower, routed⟩ := hostedCompile_lower_and_route h.compiled
    cases Except.ok.inj ((compileBinaryArtifact_source compiled).symm.trans lower)
    exact .of_route routed (external_slots_defined compiled absent)
  obtain ⟨p, s, d, c, ρ, g₀, placed, table, starts, flow⟩ := ProbeFlow.placement (entries := entries) E Pair compiled
  obtain ⟨layout, clean⟩ := table_layout compiled external hier fresh link.routed (warmUnchanged _ _) placed
    (ProbeFlow.falls accepted compiled warm.base flow placed table)
  refine ⟨R, c, ρ, d, MixedParts.of_link artifact h link constants, layout, placed.floor, ?_⟩
  intro hosts resolved rows decoded dec g heap
  have site : Site mod entries entry art h.artifact R p s d c ρ g₀ g rows decoded hosts :=
    ⟨⟨accepted, priv⟩, compiled, warm, placed, dec, resolved, heap⟩
  have apart := fun row mem core => table_callers (E := E) (R := R) compiled external hier fresh link.routed (warmUnchanged _ _)
    (row := row) mem core
  have all (cells : Option (Nat × Nat))
      (used : cells.isSome = true ↔ ∃ row ∈ art.source.imports, ClosureCall (targetOf art.source row))
      (fit : AppCells Pair art.linked (CompiledTransport.translated art.linked rows) ρ art.source.cacheGlobalCount g cells)
      (init : TargetInit) :
      ScreenOperations Pair R art h.artifact c ρ rows hosts
        (typedTarget mod (ClosureTables.ofModule h.artifact.symbolic) (host (ClosureTables.ofModule h.artifact.symbolic).descriptors mod)) init (binarySlots art) g cells :=
    ⟨Retained.screened_operations site apart shut clean starts table absent used fit
        (runs_observing compiled dec heap (Linker.table R art.linked c ρ) rfl init (binarySlots art) hosts.env),
      Retained.screened_operations site apart shut clean starts table absent used fit
        (runs_bounded compiled dec heap (Linker.table R art.linked c ρ) rfl init (binarySlots art) hosts.env)⟩
  by_cases used : ∃ row ∈ art.source.imports, ClosureCall (targetOf art.source row)
  · obtain ⟨obj, rem, fit⟩ := (ClosureEntry.pair host).cells site used
    exact ⟨some (obj, rem), by simp [used], fit, all (some (obj, rem)) (by simp [used]) fit⟩
  · exact ⟨none, by simp [used], trivial, all none (by simp [used]) trivial⟩

end FirTalos.Linking.Joint

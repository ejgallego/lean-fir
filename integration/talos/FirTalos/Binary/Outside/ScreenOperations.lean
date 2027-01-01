import FirTalos.Binary.ClosureEntry
import FirTalos.Binary.Outside.ScreenRow
import FirTalos.Binary.ImportsCoveredProducer

/-!
# Linking operations without an external coverage condition

On the screened run, a row is accounted for by a resident implementation,
by refusal of an unselected ordinary call, or by the impossibility of a
successful panic. This classification needs only typing of the module.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.Retained

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.GenericTargetMachine FirTalos.ExecSteps
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.Endless
open FirTalos.Resident.Reuse Headroom
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Symbol (binaryName)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Binary.ExternalOracleBridge

variable {mod : Spec.Module} {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact}
  {before p s : FwModule} {d : ResidentPanicReport.Descriptor} {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat}
  {rows : List Wasm.Function} {decoded : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}

variable {V : Type} {env' : HostEnv Host} {Q : Store Host → Store Unit → Prop}
  {view : Store Unit → V} {full cut : Store Unit → Prop} {ends : Store Host → Prop}

variable {prims : Primitives} {host : TableHost} {E : HelperEntry prims host}
local notation "Clo" => (ClosureEntry.pair host)

variable {entry : Name}
variable (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (apart : ∀ row ∈ art.source.imports, ¬ CoreRow row → ∀ f ∈ before.functions,
      targetOf art.source row ∈ Linker.targets f.body → LocalsApart (E.scratch (targetOf art.source row)) f)

include site apart in
private theorem screened_row
    (shut : Declines (E.scope mod) (host (ClosureTables.ofModule hosted.symbolic).descriptors mod))
    (clean : Linker.GetTagCallersClean before) (starts : FloorStarts art.linked c)
    (table : TablePlaced (tableMake E Clo) (prepare art.source) (TableOwn E Clo) art.linked c ρ)
    (absent : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → ∀ f ∈ art.linked.functions, f.name ≠ n)
    (kit : Kit mod host art hosted ρ rows g hosts.env env' Q view full cut ends) {j l : Nat} {imp : Wasm.ImportDecl}
    {q : Wasm.Program} (hit : (Linker.table before art.linked c ρ).code j l q)
    (imported : hosted.adapted.wasmModule.imports[l]? = some imp) {row : Fir.Wasm.Import}
    (at_ : hosted.symbolic.imports[l]? = some row) (other : ¬ (ClosureEntry.pair host).covers (targetOf art.source row)) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) (screen env') Q view cut ends
      ((Linker.table before art.linked c ρ).shape j) l q := by
  have orig : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact at_
  have mem := Array.mem_of_getElem? orig
  obtain ⟨_, _, _, there, _⟩ :=
    resolved_refuses (hosted := hosted) (fun _ _ _ a => a) site.resolved site.resolved l imp imported
  obtain ⟨_, there', _⟩ := kit.mode.row there
  have regular := fun kind => screen_operation kit.store.reading.refusal imported there'
    (ordinary_row site clean starts table absent apart kit hit imported at_ other kind)
  cases key : row.key with
  | external n =>
    by_cases covered : E.scope mod n
    · exact regular (.inr ⟨by rintro ⟨_, eq, _⟩; rw [key] at eq; contradiction,
        by simp only [targetOf, key]; exact covered⟩)
    by_cases ordinary : OrdinaryExternal mod n
    · exact screen_operation kit.store.reading.refusal imported there'
        (declined_row site.program.accepted site.compiled site.resolved kit at_ imported mem key ordinary
          (declined_typed _ _ shut covered))
    · exact panic_row site.program.accepted site.compiled site.resolved kit at_ imported mem key ordinary
  | runtime op =>
    rcases runtimeImport_covered site.program.accepted site.compiled mem key with core | closure
    · exact regular (.inl ⟨op, key, core⟩)
    · exact (other closure).elim

include site apart in
/-- Both kinds of run use the same linked functions and closure cells. -/
theorem screened_operations
    (shut : Declines (E.scope mod) (host (ClosureTables.ofModule hosted.symbolic).descriptors mod))
    (clean : Linker.GetTagCallersClean before) (starts : FloorStarts art.linked c)
    (table : TablePlaced (tableMake E Clo) (prepare art.source) (TableOwn E Clo) art.linked c ρ)
    (absent : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → ∀ f ∈ art.linked.functions, f.name ≠ n)
    {cells : Option (Nat × Nat)}
    (used : cells.isSome = true ↔ ∃ row ∈ art.source.imports, (ClosureEntry.pair host).covers (targetOf art.source row))
    (fit : AppCells Clo art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g cells)
    {R : Store Host → Store Unit → Prop}
    (runs : Runs mod host art hosted ρ rows g (Linker.table before art.linked c ρ) hosts.env env'
      (Pinned (hostedServices.externals (typedTarget mod (ClosureTables.ofModule hosted.symbolic)
        (host (ClosureTables.ofModule hosted.symbolic).descriptors mod))) R)
      view full cut ends) :
    OperationsAt Clo before art hosted c ρ rows g cells (screen env')
      (typedTarget mod (ClosureTables.ofModule hosted.symbolic)
        (host (ClosureTables.ofModule hosted.symbolic).descriptors mod)) R view cut ends := by
  unfold OperationsAt
  intro T j l imp q hit imported
  obtain ⟨row, at_, _⟩ := import_of_adapted_at imported
  have orig : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact at_
  have mem := Array.mem_of_getElem? orig
  obtain _ | ⟨obj, rem⟩ := cells
  · have other : ¬ (ClosureEntry.pair host).covers (targetOf art.source row) := fun own => by cases used.mpr ⟨row, mem, own⟩
    have op := screened_row site apart shut
      clean starts table absent runs.toKit hit imported at_ other
    exact ⟨fun rel more run => (op.returns rel.1 more run).imp_left
      fun ⟨b, t, after, rest⟩ => ⟨b, t, ⟨after, trivial⟩, rest⟩, fun rel => op.traps rel.1⟩
  obtain ⟨places, _, _, _, _, cell, _⟩ := fit
  by_cases own : (ClosureEntry.pair host).covers (targetOf art.source row)
  · rcases table _ (.inl own) with same | ⟨fs, ⟨_, made⟩ | ⟨rest, _⟩, moved⟩
    · exact absurd same (not_kept site.compiled site.bytes site.imports.base absent orig hit)
    · exact (ClosureEntry.pair host).operates site at_ imported own made moved
        hit places runs.store
        (fun app left globals r cells len same => runs.application app left globals r cells len same)
        (((runs.mode.mono (·.1)).screened runs.store.reading.refusal).idle (Ordinary Clo art hosted) runs.store.reading.refusal)
    · exact absurd own rest.2.1
  · have other := own
    have op := screened_row site apart shut
      clean starts table absent (runs.idle (rem := rem) cell) hit imported at_ other
    obtain ⟨_, _, _, there, _⟩ :=
      resolved_refuses (hosted := hosted) (fun _ _ _ a => a) site.resolved site.resolved l imp imported
    obtain ⟨_, there', _⟩ := runs.mode.row there
    refine Operation.ofIdle (idleCalls runs.store.reading.refusal imported (screen_row there') ?_)
      (fun h => (ClosureEntry.pair host).busy h.2) op
    intro row' at'
    cases Option.some.inj (at_.symm.trans at')
    exact other

end FirTalos.Linking.Joint.Retained

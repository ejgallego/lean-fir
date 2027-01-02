module

public import FirTalos.Binary.RoutedFirst
public import FirTalos.Binary.RoutedFront
public import FirTalos.Binary.RoutedGuard
public import FirTalos.Binary.RoutedInstalled
public import FirTalos.Binary.RoutedUnprepare
public import FirTalos.Binary.CompiledEntry
import all FirTalos.Binary.GetTagPlacement

/-!
# Successful binary linking provides the source cache guards

A linked binary has already routed the prepared functions with the
allocator exports and report reset added to the requested names. A source
initializer that is itself requested must therefore have had a matching
cache setter. Neither the extra functions nor binary renaming can supply
a missing operation.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open FirTalos.Renaming FirTalos.Linker
open private compiled_plan from FirTalos.Binary.GetTagPlacement

variable {p : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}

/-- Every internal initializer requested in a successful binary compilation
has its singleton result and corresponding operation in the source table. -/
theorem cacheGuard_of_binary (ok : compileBinaryArtifact p entries = .ok art) :
    CachedExport.RouteNamesHaveCacheGuard art.source art.source.initializers entries.toList := by
  obtain ⟨I, sep, low⟩ := Routed.compiled_inv ok
  obtain ⟨m, d, s, _, install, front, _⟩ := compiled_plan ok
  obtain ⟨out, routed, _⟩ := front.routed_general
  change CachedExport.route m ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
    ResidentPanicReport.resetName) = .ok out at routed
  obtain ⟨inits, ⟨extra, rows⟩, original⟩ :=
    installed_shape ((prepare_valid_iff low.valid).mpr sep) install
  rintro name requested init f member rfl
  have decl : f.name ∈ defined art.source :=
    List.mem_map.mpr ⟨f, by simpa using member, rfl⟩
  obtain ⟨i, g, first, row, same⟩ := first_prepared low.valid rows member
  have exported : binaryName f.name ∈ (entries.map binaryName ++
      ResidentLinker.allocatorExports).push ResidentPanicReport.resetName :=
    Array.mem_push.mpr (.inl (Array.mem_append.mpr (.inl
      (Array.mem_map.mpr ⟨f.name, Array.mem_toList_iff.mp requested, rfl⟩))))
  obtain ⟨k, result, setter⟩ := guard_of_route routed exported
    (inits.symm ▸ prepared_init decl init) first row
  exact ⟨k, same.symm.trans result, unprepare_cacheSet I decl (original _ _ setter)⟩

/-- Binary compilation also supplies all the code declarations needed by
hosted lookup. There is no support or ownership assumption here. -/
theorem code_of_binary (ok : compileBinaryArtifact p entries = .ok art) :
    EntriesHaveCode p entries :=
  fun _ member => Binary.CompiledEntry.entry_defined
    (compileBinary_eq_ok_iff.mpr ⟨art, ok, rfl⟩) member

end FirTalos.RoutedOps

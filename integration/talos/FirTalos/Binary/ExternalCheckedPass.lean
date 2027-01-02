module

public import FirTalos.Binary.ExternalCheckedSites
public import FirTalos.Binary.ExternalCheckedImports
public import FirTalos.Binary.DecrementLinker
import all Fir.Wasm.Emit.CachedExport

/-!
# From source imports to decrement specialization

The proofs work with arbitrary call-site refinements. Therefore neither
the panic installation nor the chosen names of cached evaluators have
to be re-executed to check the specialization premise.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker FirTalos.Linking FirTalos.DecrementPass

variable {p : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}

private theorem unchanged_refined {f : Function} (clear : NoCheckedDec f.body)
    (sites : Array ResidentCallSite.Rewrite) :
    let g := ResidentCallSite.refineFunctionLocals sites f
    ResidentRelease.specializeCheckedDecrementFunction g = g := by
  apply specializeCheckedDecrementFunction_of_noCheckedDec
  rw [(refined_locals sites f).body]
  exact clear

theorem NoCheckedImports.prepared (absent : NoCheckedImports art.source)
    (compiled : compileBinaryArtifact p entries = .ok art) :
    ∀ f ∈ (BinaryNames.prepare art.source).functions, NoCheckedDec f.body := by
  have empty : CachedExport.route (BinaryNames.prepare art.source) #[] =
      .ok (BinaryNames.prepare art.source) := by simp [CachedExport.route, pure, Except.pure]
  exact noCheckedDec_of_table (absent_routed compiled absent empty)

theorem NoCheckedImports.cold (absent : NoCheckedImports art.source)
    (compiled : compileBinaryArtifact p entries = .ok art) : Unchanged art entries := by
  intro installed desc ok f mem
  exact unchanged_refined (absent.prepared compiled f mem) _

theorem NoCheckedImports.warm (absent : NoCheckedImports art.source)
    (compiled : compileBinaryArtifact p entries = .ok art) : WarmUnchanged art entries := by
  intro routed route installed desc ok before routedOf f mem
  exact unchanged_refined (noCheckedDec_of_table (absent_routed compiled absent route) f mem) _

end FirTalos.Binary.ExternalSlots

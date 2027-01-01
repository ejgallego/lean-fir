module

public import FirTalos.Binary.BinaryNamesPass

/-!
# Source names of full-width word externals

Successful binary compilation validates the renamed source module. Its name
separation keeps every source external apart from every renamed definition.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords

open Lean (Name)
open Fir.LeanIR Fir.Compiler.Contract Fir.Wasm.Emit

/-- A declared external cannot collide with a renamed compiled function. -/
theorem external_fresh {mod : Spec.Module} {entries : Array Name}
    {art : BinaryArtifact}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (n : Name) (d : Spec.Decl) (attr : Lean.ExternAttrData)
    (found : mod.program.findDecl? n = some d) (ext : d.value = .extern attr) :
    ∀ g ∈ art.source.functions,
      n ≠ Fir.Wasm.Emit.BinaryNames.reference art.source g.name := by
  obtain ⟨source, low, _valid, separate⟩ := FirTalos.Renaming.compiled_separate compiled
  have sourceEq : source = art.source :=
    Except.ok.inj (low.symm.trans (compileBinaryArtifact_source compiled))
  subst source
  have lowered : FirTalos.Renaming.Lowered mod.program art.source :=
    FirTalos.Renaming.lowered (compileBinaryArtifact_source compiled)
  have externalMem : n ∈ FirTalos.Renaming.externals art.source := by
    rw [lowered.extern_iff]
    refine ⟨d, Array.mem_of_find?_eq_some found, ?_, attr, ext⟩
    simpa [Program.findDecl?] using Array.find?_some found
  intro g member
  have definedMem : g.name ∈ FirTalos.Renaming.defined art.source := by
    unfold FirTalos.Renaming.defined
    exact List.mem_map.mpr ⟨g, by simpa using member, rfl⟩
  have renamedMem : Fir.Wasm.Emit.BinaryNames.reference art.source g.name ∈
      (FirTalos.Renaming.defined art.source).map
        (Fir.Wasm.Emit.BinaryNames.reference art.source) :=
    List.mem_map_of_mem definedMem
  exact (List.nodup_append.mp separate.toApart.names).2.2 n externalMem
    (Fir.Wasm.Emit.BinaryNames.reference art.source g.name) renamedMem

end FirTalos.Binary.ExternalWords

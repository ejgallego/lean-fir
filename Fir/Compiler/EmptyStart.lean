import Fir.Compiler.Contract
import Fir.Wasm.Concrete.SpecHeap

/-! A concrete empty caller and its initial hosted heap represent any
nullary declaration's input roots. -/

namespace Fir.Compiler

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.Contract

variable {m : Spec.Module} {entry : Name} {decl : Spec.Decl}

private theorem emptyOwnership :
    Spec.Ownership m ({} : Spec.Runtime .bits32) ({} : Spec.Roots) Spec.noSlots := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l present
    simp at present
  · intro l present
    simp at present
  · intro p present l points
    simp at present
  · intro l cell present live
    simp at present
  · intro l j opened
    simp [Spec.noSlots] at opened
  · refine ⟨fun _ => 0, ?_⟩
    intro l cell j value child present live field closed points
    simp at present

/-- The empty caller runtime gives a legal source input to any nullary
declaration, provided the ABI matches and the chosen heap relation represents
the empty source heap. -/
theorem emptyInput_legal
    {Abi : Type} {M : Abi → Spec.Module → Name → Prop} {abi : Abi}
    {src : Spec.ExternalOracle .bits32} {slots : List Name} {H : HeapRelation}
    (abiMatches : M abi m entry)
    (found : m.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (represented : ∃ mem addrMap, H #[] mem addrMap) :
    LegalInput m entry slots src H M abi ⟨#[], [], ({} : Spec.Runtime .bits32)⟩ := by
  have entryArgs : Spec.EntryArgs m entry (#[] : Array (Spec.Value .bits32)) [] := by
    refine ⟨⟨decl, found, ?_⟩, ?_⟩
    · simpa [nullary] using (Spec.RC.Inputs.nil : Spec.RC.Inputs [] [])
    · intro l borrowed
      simp [Spec.Roots.arguments, found, nullary] at borrowed
  have initOwned : Spec.Owned m
      (Spec.start m entry (#[] : Array (Spec.Value .bits32)) ({} : Spec.Runtime .bits32))
      [] Spec.noSlots [] := by
    refine ⟨?_, ?_⟩
    · simp [Spec.Aligned, Spec.bindings, Spec.start]
    · have roots : Spec.State.roots
          (Spec.start m entry (#[] : Array (Spec.Value .bits32)) ({} : Spec.Runtime .bits32)) m
          (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) []) = ({} : Spec.Roots) := by
        simp [Spec.State.roots, Spec.savedRoots, Spec.locals, Spec.start,
          Spec.Roots.arguments, found, nullary]
      rw [roots]
      exact emptyOwnership
  refine ⟨abiMatches, rfl, entryArgs, initOwned, ?_, ?_, represented⟩
  · intro global present
    simp at present
  · exact Or.inl rfl

/-- The selected concrete host state for an empty source heap is
`MemoryState.initial`, with no cached values or caller addresses. -/
theorem emptyInput_relatedStart
    {backend : TargetBackend .bits32} {program : ImpureProgram}
    {entries : Array Name} {artEntry : Name}
    (art : CompiledArtifact backend program entries artEntry)
    (tables : ClosureTables) :
    RelatedStart (HeapRel tables) art ⟨#[], [], ({} : Spec.Runtime .bits32)⟩
      ⟨#[], [], ⟨MemoryState.initial, []⟩, 0⟩ := by
  refine ⟨rfl, AddrMap.empty, ?_, ?_⟩
  · refine ⟨HeapRel.initial, ?_, ?_⟩
    · simp [CachesRel, ListRel]
    · simp [ListRel]
  · simp [TraceRel]

/-- A nullary entry has an inhabited legal input and a related start at the
chosen initial memory, for every closure table. -/
theorem emptyInput_legal_and_relatedStart
    {backend : TargetBackend .bits32} {Abi : Type}
    {M : Abi → Spec.Module → Name → Prop} {abi : Abi}
    {src : Spec.ExternalOracle .bits32} {slots : List Name}
    {entries : Array Name} {artEntry : Name}
    (art : CompiledArtifact backend m.program entries artEntry)
    (abiMatches : M abi m entry)
    (found : m.program.findDecl? entry = some decl)
    (nullary : decl.params = #[]) (tables : ClosureTables) :
    LegalInput m entry slots src (HeapRel tables) M abi
        ⟨#[], [], ({} : Spec.Runtime .bits32)⟩ ∧
      RelatedStart (HeapRel tables) art ⟨#[], [], ({} : Spec.Runtime .bits32)⟩
        ⟨#[], [], ⟨MemoryState.initial, []⟩, 0⟩ := by
  exact ⟨emptyInput_legal abiMatches found nullary ⟨MemoryState.initial, AddrMap.empty,
    HeapRel.initial⟩, emptyInput_relatedStart art tables⟩

end Fir.Compiler

import FirBlueprint.Targets.PairNumericCheck
import FirBlueprint.Targets.CoreFragmentAcceptance
import Batteries.Tactic.OpenPrivate

/-! Physical reference admissibility (`PhysicalRef`) for the numeric count tape
and program concatenation (`allInstrs` composition). -/

set_option autoImplicit false

open private PhysicalRef PhysicalRef.get PhysicalRef.call numericTape
  from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Concatenation of two Wasm programs preserves `PhysicalRef` across all
recursively collected instructions. -/
theorem physical_refs_append {m : _root_.Wasm.Module} {n : Nat}
    {p₁ p₂ : _root_.Wasm.Program}
    (h₁ : ∀ x ∈ _root_.Wasm.Program.allInstrs p₁, PhysicalRef m n x)
    (h₂ : ∀ x ∈ _root_.Wasm.Program.allInstrs p₂, PhysicalRef m n x) :
    ∀ x ∈ _root_.Wasm.Program.allInstrs (p₁ ++ p₂), PhysicalRef m n x := by
  rw [numericTape, List.flatMap_append, ← numericTape (body := p₁), ← numericTape (body := p₂)]
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact h₁ x h
  · exact h₂ x h

/-- Every instruction collected from the numeric count tape
`ids.flatMap fun j => [.localGet 2, .call j]` satisfies `PhysicalRef m 4`
whenever every target index `j ∈ ids` has a declared signature in `m`. -/
theorem physical_count_refs {m : _root_.Wasm.Module} {ids : List Nat}
    (hids : ∀ j ∈ ids, ∃ s, m.funcSig? j = some s) :
    ∀ x ∈ _root_.Wasm.Program.allInstrs
        (ids.flatMap fun j => [_root_.Wasm.Instruction.localGet 2, .call j]),
      PhysicalRef m 4 x := by
  rw [numericTape]
  intro x hx
  obtain ⟨y, hy, hmem⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, hj, hyj⟩ := List.mem_flatMap.mp hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hyj
  rcases hyj with rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact PhysicalRef.get (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    obtain ⟨s, hs⟩ := hids j hj
    exact PhysicalRef.call hs

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

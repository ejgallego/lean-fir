module

public import FirTalos.Binary.ReleaseInstalled
public import FirTalos.Binary.ClosureRegion
import all Fir.Wasm.Emit.ResidentAllocator

/-! The recycler used by closure application is the compiled allocator's
recycler, including when a program never calls the ordinary decrement helper. -/

@[expose] public section
set_option autoImplicit false
namespace FirTalos.Linking
open Lean Wasm Fir.Compiler.Contract
open Fir.Wasm.Emit.ResidentAllocator (recycleName recycleFunction setFrontierName setFrontierFunction)
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Linker (defined_target find_name HeapStart)

theorem compiled_closure_recycler {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Function} {decoded : Wasm.Module} {k : Nat}
    (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) (start : HeapStart art.linked k) :
    ClosureRecycler art.linked (translated art.linked rows) k := by
  intro i two
  have r := decoded_rows d
  have closed := d.closed
  obtain ⟨g, df, made, kept⟩ := FirTalos.Binary.HelperStays.compiled_ships success
  have there : ∀ {n : Name} {i : Nat}, FirTalos.callIndex? art.linked (.declaration n) = some i → ∃ f ∈ art.linked.functions, f.name = n := by
    intro n i index
    obtain ⟨j, lt, eq, _⟩ := defined_target index (by simp [closed])
    injection eq with eq
    exact ⟨_, Array.getElem_mem lt, eq.symm⟩
  -- the frontier
  have exported : setFrontierName ∈ art.linked.exports := by
    rw [(FirTalos.Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ success).2.2.1]
    simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]
  have setter := start.setFrontier exported
  obtain ⟨s, memS, sameS⟩ := kept (setFrontierFunction g) (by simp) ⟨_, setter, rfl⟩
  have same : g = k := by
    obtain ⟨_, _, _, one⟩ := find_name r.valid memS
    obtain ⟨_, _, _, two⟩ := find_name r.valid setter
    have names : s.name = (setFrontierFunction k).name := sameS.name
    rw [names, two] at one
    have body := sameS.body
    rw [← Option.some.inj one] at body
    simp only [setFrontierFunction, List.cons_append] at body
    injection body with head _
    injection head with head
    exact head.symm
  subst same
  obtain ⟨c, memC, sameC⟩ := kept (recycleFunction g) (by simp) (there two)
  obtain ⟨_, cf, index, foundC, codeC⟩ := found_by_name r closed memC
  rw [sameC.name, show (recycleFunction g).name = recycleName from rfl, two] at index
  cases index
  rw [function_same sameC (by simp only [recycleFunction, List.getLast?_append]; rfl)] at codeC
  exact ⟨cf, codeC, foundC⟩

end FirTalos.Linking

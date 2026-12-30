import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointNatAddSub
import FirTalos.Binary.JointTable
import FirTalos.Binary.LinkerArrayWriteFull
import FirTalos.Binary.ReleaseInstalled

/-! Allocator decoding and required helper names for the array constructors and writes. -/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayAlloc

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.CompiledAbi (mapError_ok)
open FirTalos.Binary.HelperStays FirTalos.Binary.HelperExports FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Linking.Joint.NatAddSub (compiled_oomTrap_ships)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction allocateName oomTrapFunction oomTrapName)

open private applyStep from Fir.Wasm.Emit.ResidentLinker
open private internalizeSelected trustedCalls from Fir.Wasm.Emit.ResidentArray

/-- The trusted array step itself checks the dependency names before installation. -/
private theorem array_step_requires_core_names {m out : FwModule}
    (ok : applyStep false .arraysTrustedAvailable m = .ok out) :
    (∃ g ∈ out.functions, g.name = ResidentAllocator.allocateName) ∧
    (∃ g ∈ out.functions, g.name = ResidentAllocator.oomTrapName) ∧
    (∃ g ∈ out.functions, g.name = ResidentAllocator.recycleName) ∧
    (∃ g ∈ out.functions, g.name = ResidentReferenceCount.incrementOnceName) ∧
    (∃ g ∈ out.functions, g.name = ResidentRelease.decrementOnceName) := by
  have tr := step_track (W := fun _ => False) rfl (fun _ x => x.elim) m out ok
  have hasOfAny : ∀ nm : Name, m.functions.any (·.name == nm) = true →
      ∃ g ∈ out.functions, g.name = nm := by
    intro nm hAny
    obtain ⟨i, hL, hE⟩ := Array.any_eq_true.mp hAny
    obtain ⟨g, hG, nEq⟩ := tr.names _ (Array.getElem_mem hL)
    exact ⟨g, hG, nEq.trans (beq_iff_eq.mp hE)⟩
  unfold applyStep at ok; dsimp only at ok
  have ok' := mapError_ok ok
  unfold ResidentArray.internalizeAvailableTrusted at ok'
  have hP : Post (fun _ =>
      m.functions.any (·.name == ResidentAllocator.allocateName) = true ∧
      m.functions.any (·.name == ResidentAllocator.oomTrapName) = true ∧
      m.functions.any (·.name == ResidentAllocator.recycleName) = true ∧
      m.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true ∧
      m.functions.any (·.name == ResidentRelease.decrementOnceName) = true)
      (internalizeSelected m (ResidentArray.availableExternalDeclarations.filter fun d =>
        m.imports.any (·.declaration? == some d)) trustedCalls false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    cases hCheck : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
        m.functions.any (·.name == ResidentAllocator.recycleName) &&
        m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
    | false => exact Post.throwBind
    | true =>
      simp only [Bool.and_eq_true] at hCheck
      cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
      | false =>
        simp only [↓reduceIte]
        exact Post.throwBind
      | true =>
        simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
        intro o hOk
        simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
          Bind.bind, Except.bind, Pure.pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at hOk
        cases hN1 : m.functions.any (·.name == ResidentNumeric.validateNaturalName)
        · simp [hN1] at hOk
        simp only [hN1, ↓reduceIte] at hOk
        cases hN2 : m.functions.any (·.name == ResidentNumeric.naturalLowName)
        · simp [hN2] at hOk
        simp only [hN2, ↓reduceIte] at hOk
        cases hN3 : m.functions.any (·.name == ResidentNumeric.naturalHighName)
        · simp [hN3] at hOk
        simp only [hN3, ↓reduceIte] at hOk
        cases hInc : m.functions.any (·.name == ResidentReferenceCount.incrementOnceName)
        · simp [hInc] at hOk
        simp only [hInc, ↓reduceIte] at hOk
        cases hDec : m.functions.any (·.name == ResidentRelease.decrementOnceName)
        · simp [hDec] at hOk
        exact ⟨hCheck.1.1, hCheck.2, hCheck.1.2, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP out ok'
  exact ⟨hasOfAny _ h1, hasOfAny _ h2, hasOfAny _ h3, hasOfAny _ h4, hasOfAny _ h5⟩

theorem site_allocator_and_oom_decoded {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hClosed : art.linked.imports = #[])
    {allocIdx oomIdx : Nat}
    (hAllocCall : FirTalos.callIndex? art.linked (.declaration allocateName) = some allocIdx)
    (hOomCall : FirTalos.callIndex? art.linked (.declaration oomTrapName) = some oomIdx) :
    ∃ gAlloc gOom,
      FirTalos.function art.linked (allocateFunction g) = .ok gAlloc ∧
      (translated art.linked rows).funcs[allocIdx]? = some gAlloc ∧
      FirTalos.function art.linked (oomTrapFunction g) = .ok gOom ∧
      (translated art.linked rows).funcs[oomIdx]? = some gOom := by
  have hR := decoded_rows site.bytes
  have hThere : ∀ {nm : Name} {i : Nat},
      FirTalos.callIndex? art.linked (.declaration nm) = some i →
      ∃ f ∈ art.linked.functions, f.name = nm := by
    intro nm i index
    obtain ⟨j, lt, eq, _⟩ := Linker.defined_target index (by simp [hClosed])
    injection eq with eq
    exact ⟨_, Array.getElem_mem lt, eq.symm⟩
  obtain ⟨iA, gAlloc, hIdxA, hAtA, hCodeA⟩ := found_by_name hR hClosed site.frontier.allocator
  rw [show (allocateFunction g).name = allocateName from rfl, hAllocCall] at hIdxA
  cases hIdxA
  have hKeptOom := compiled_oomTrap_ships site.compiled site.bytes.valid site.frontier
  obtain ⟨fO, hMemO, hSameO⟩ := hKeptOom (oomTrapFunction g) (by simp) (hThere hOomCall)
  obtain ⟨iO, gOom, hIdxO, hAtO, hCodeO⟩ := found_by_name hR hClosed hMemO
  rw [hSameO.name, show (oomTrapFunction g).name = oomTrapName from rfl, hOomCall] at hIdxO
  cases hIdxO
  have hLocEq : fO.locals = (oomTrapFunction g).locals := by
    have h := hSameO.locals
    simp only [oomTrapFunction, Linker.slots] at h ⊢
    exact Array.eq_empty_of_size_eq_zero (by simpa using congrArg List.length h)
  have hEqFO : fO = oomTrapFunction g := by
    rcases fO with ⟨fn, fp, fr, fl, fb⟩
    have hName := hSameO.name
    have hBody := hSameO.body
    have hParams := hSameO.params
    have hResults := hSameO.results
    simp only [oomTrapFunction] at hName hBody hParams hResults hLocEq ⊢
    subst hName; subst hBody; subst hLocEq; subst hParams; subst hResults; rfl
  rw [hEqFO] at hCodeO
  exact ⟨gAlloc, gOom, hCodeA, hAtA, hCodeO, hAtO⟩

end FirTalos.Linking.Joint.ArrayAlloc

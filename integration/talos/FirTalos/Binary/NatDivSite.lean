import FirTalos.Binary.NatDivPlace

/-! # Public division calls under the two remaining loop obligations -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivGeneric

open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Linking FirTalos.Linking.NatDecision FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open private divSingleLimbBody divMultiLimbBody from Fir.Wasm.Emit.ResidentNatArithmetic

open FirTalos.Binary.LinkerNatAddSubAlloc FirTalos.Binary.HelperStays
open FirTalos.Correctness FirTalos.Linking.Joint.NatDiv
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport

/-- Remaining instruction obligations for the two original worker arms. -/
structure Narrow (q : Bool) : Prop where
  single : ∀ {sm : Fir.Wasm.Module} {n : Wasm.Module} {g start : Nat}
      {host : Store Host} {st : Store Unit} {t : MemoryState} {a b : Word32} {x y : Nat},
    ∀ H : Makers sm n g, StoreView start g host st →
    heapBase ≤ host.host.runtime.heap.heapCursor →
    ResidentMemoryRel t st.mem → NaturalRep t a x → NaturalRep t b y →
    ∀ body P, 0 < y → y < x → y < 2^64 →
      instructions sm (worker q) [none] (divSingleLimbBody q) = .ok body →
      Outcome H.toAllocators host st a b x y (result q x y) P →
      wp n body P st (beginLoop q a b x y) {}
  short : ∀ {sm : Fir.Wasm.Module} {n : Wasm.Module} {g start : Nat}
      {host : Store Host} {st : Store Unit} {t : MemoryState} {a b : Word32} {x y : Nat},
    ∀ H : Makers sm n g, StoreView start g host st →
    heapBase ≤ host.host.runtime.heap.heapCursor →
    ResidentMemoryRel t st.mem → NaturalRep t a x → NaturalRep t b y →
    ∀ body P, 2^64 ≤ y → y < x → x.log2-y.log2 < 32 →
      instructions sm (worker q) [none] (divMultiLimbBody q) = .ok body →
      Outcome H.toAllocators host st a b x y (result q x y) P →
      wp n body P st (beginLoop q a b x y) {}

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {g start : Nat} {q : Bool}
  {host : Store Host} {st : Store Unit} {t : MemoryState} {a b : Word32} {x y : Nat}
variable {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop} {id : Nat} {fn : Wasm.Function}

theorem call {actual : Fir.Wasm.Function} {tail : List Value}
    (H : Installed sm n g q) (alloc : Allocating n R view full ends start g) (rel : R host st)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (liveL : LiveNaturalBlock host.host.runtime.heap a x)
    (liveR : LiveNaturalBlock host.host.runtime.heap b y)
    (separate : WideFrame t a b x y)
    (same : Same (publicFn q) actual)
    (ad : FirTalos.function sm actual = .ok fn)
    (localFn : n.imports[id]? = none) (found : n.funcs[id-n.imports.length]? = some fn)
    (narrow : Narrow q) :
    NatOpOutcome n R view full g host st (result q x y)
      (Runs n id st (pair a b tail)) (Traps n g id st (pair a b tail)) :=
  public_runs H alloc rel mem left right liveL liveR separate same ad localFn found
    (narrow.single H.toMakers (alloc.store rel) (alloc.startBase.trans (alloc.startLe rel)) mem left right)
    (narrow.short H.toMakers (alloc.store rel) (alloc.startBase.trans (alloc.startLe rel)) mem left right)

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.Joint.StringPosRaw (HasNonPanicExtImport)
open FirTalos.Linking.NatMulDiv

theorem at_site {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l : Nat} {row : Fir.Wasm.Import} {i : Nat}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external (decl q))
    (hTwo : TwoObjects mod (decl q))
    (moved : ∀ u ∈ [publicFn q], (∃ h ∈ art.linked.functions, h.name = u.name) →
          ∃ h ∈ art.linked.functions, Moved ρ u h)
    (idx : callIndex? art.linked (.declaration (publicFn q).name) = some i) :
    ∃ actual fn, Same (publicFn q) actual ∧ FirTalos.function art.linked actual = .ok fn ∧
      (translated art.linked rows).funcs[i]? = some fn ∧
      Nonempty (Installed art.linked (translated art.linked rows) g q) := by
  obtain ⟨k, fn, atIndex, mem, named, adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨actual, there, move⟩ := moved (publicFn q) (by simp) ⟨k, mem, named⟩
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move (natMulDivHelpers_still _ (public_mem q))) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  have hNotPan : ResidentPanicReport.isPanicImport row = false := by
    obtain ⟨dDecl, attr, found, ext, emitted⟩ :=
      sourceExternal_of_key site.program.accepted site.compiled (Array.mem_of_getElem? srcAt) key
    obtain ⟨d', attr', found', ext', hNP, _⟩ := hTwo
    cases found.symm.trans found'
    cases ext.symm.trans ext'
    have hName : dDecl.name = (decl q) := by
      simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
    exact isPanicImport_false_of_externalImport ext emitted (hName ▸ hNP)
  have hImpSrc : HasNonPanicExtImport art.source (decl q) :=
    Array.any_eq_true'.mpr ⟨row, Array.mem_of_getElem? srcAt, by
      simp [Fir.Wasm.Import.declaration?, key, hNotPan]⟩
  exact ⟨k,fn,same,adapt,func,installed site.compiled site.bytes site.frontier
    (compiled_worker_ships site.compiled hImpSrc) mem same⟩

end FirTalos.Binary.NatDivGeneric

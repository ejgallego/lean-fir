import Fir.Compiler.LiveBoundary
import Fir.Compiler.HeapReuse
import Fir.Wasm.Concrete.SpecHeapReleased

/-!
# The heap relation of hosts that reuse released blocks

With reuse, a related memory state also lists its released blocks correctly: no
block overlaps a live object. A start and the answer of an external host must
satisfy this too, because the next allocation uses the list.
-/

set_option autoImplicit false
namespace Fir.Compiler.Primitives
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

/-- `LiveMappedHeapRel`, and with reuse also a correct list of released blocks. -/
def hostHeapRel : Bool → ClosureTables → HeapRelation
  | false, tables => LiveMappedHeapRel tables
  | true, tables => fun h mem m => LiveMappedHeapRel tables h mem m ∧ Blocks mem.released h mem m

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {mem : MemoryState} {am : AddrMap}
  {m : Spec.Module} {entry : Name} {slots : List Name} {oracle : Spec.ExternalOracle .bits32}

theorem hostHeapRel.live {reuse : Bool} (rel : hostHeapRel reuse tables h mem am) : LiveMappedHeapRel tables h mem am := by
  cases reuse
  · exact rel
  · exact rel.1

/-- A related state stays related when its list is made empty. -/
theorem hostHeapRel.emptied (reuse : Bool) (rel : LiveMappedHeapRel tables h mem am) :
    hostHeapRel reuse tables h { mem with released := [] } am := by
  have live : LiveMappedHeapRel tables h { mem with released := [] } am := ⟨rel.1.withReleased [], rel.2⟩
  cases reuse
  · exact live
  · exact ⟨live, .none⟩

theorem legal_of_hostHeapRel {reuse : Bool} {Abi : Type} {M : Abi → Spec.Module → Name → Prop} {abi : Abi} {input : SourceInput}
    (ok : LegalInput m entry slots oracle (hostHeapRel reuse tables) M abi input) :
    LegalInput m entry slots oracle (LiveMappedHeapRel tables) M abi input := by
  obtain ⟨mem, addr, rel⟩ := ok.representable
  exact { ok with representable := ⟨mem, addr, rel.live⟩ }

/-- A small run has a start with room, also with reuse. The start has no released blocks. -/
theorem hostHeapRel.roomy {reuse : Bool} {backend : TargetBackend .bits32} {entries : Array Name}
    {M : backend.EntryAbi → Spec.Module → Name → Prop}
    (art : CompiledArtifact backend m.program entries entry) {input : SourceInput}
    (ok : LegalInput m entry slots oracle (hostHeapRel reuse tables) M art.abi input)
    (small : SmallRun m oracle entry input) :
    ∃ init, RelatedStart (hostHeapRel reuse tables) art input init ∧ WithinCharge init.state.mem input.rt.heap := by
  obtain ⟨init, ⟨world, map, rel, args⟩, room, _⟩ := live_roomy_start art (legal_of_hostHeapRel ok) small
  exact ⟨{ init with state := { init.state with mem := { init.state.mem with released := [] } } },
    ⟨world, map, ⟨hostHeapRel.emptied reuse rel.heap, rel.caches, rel.host⟩, args⟩, room⟩

end Fir.Compiler.Primitives

module

public import Fir.Compiler.LiveBoundary
public import Fir.Compiler.HeapReuse
public import Fir.Wasm.Concrete.SpecHeapReleased

/-!
# The heap relation of hosts that reuse released blocks

With reuse, a related memory state also lists its released blocks correctly: no
block overlaps a live object. A start and the answer of an external host must
satisfy this too, because the next allocation uses the list.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Compiler.Primitives
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

/-- `HeapRel`, and with reuse also a correct list of released blocks, canonical headers and
canonical numbers.
The emitted helpers rely on both. -/
def MemRel : Bool → ClosureTables → HeapRelation
  | false, tables => HeapRel tables
  | true, tables => fun h mem m => HeapRel tables h mem m ∧ Free mem.released h mem m

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {mem : MemoryState} {am : AddrMap}
  {m : Spec.Module} {entry : Name} {slots : List Name} {oracle : Spec.ExternalOracle .bits32}

theorem MemRel.heap {reuse : Bool} (rel : MemRel reuse tables h mem am) : HeapRel tables h mem am := by
  cases reuse
  · exact rel
  · exact rel.1

/-- A related state stays related when its list is made empty. -/
theorem MemRel.emptied (reuse : Bool) (rel : HeapRel tables h mem am) (canonical : CanonicalHeaders h mem am)
    (numbers : Numbers h mem am) :
    MemRel reuse tables h { mem with released := [] } am := by
  cases reuse
  · exact rel.withReleased []
  · exact ⟨rel.withReleased [], .none, canonical.weaken.withReleased [], numbers⟩

theorem legal_of_memRel {reuse : Bool} {Abi : Type} {M : Abi → Spec.Module → Name → Prop} {abi : Abi} {input : SourceInput}
    (ok : LegalInput m entry slots oracle (MemRel reuse tables) M abi input) :
    LegalInput m entry slots oracle (HeapRel tables) M abi input := by
  obtain ⟨mem, addr, rel⟩ := ok.representable
  exact { ok with representable := ⟨mem, addr, rel.heap⟩ }

/-- A small run has a start with room, also with reuse. The start has no released blocks. -/
theorem MemRel.roomy {reuse : Bool} {backend : TargetBackend .bits32} {entries : Array Name}
    {M : backend.EntryAbi → Spec.Module → Name → Prop}
    (art : CompiledArtifact backend m.program entries entry) {input : SourceInput}
    (ok : LegalInput m entry slots oracle (MemRel reuse tables) M art.abi input)
    (small : SmallRun m oracle entry input) :
    ∃ init, RelatedStart (MemRel reuse tables) art input init ∧ WithinCharge init.state.mem input.rt.heap := by
  obtain ⟨init, ⟨world, map, rel, args⟩, room, _⟩ := HeapRel.roomy_start_canonical art (legal_of_memRel ok) small
  exact ⟨{ init with state := { init.state with mem := { init.state.mem with released := [] } } },
    ⟨world, map, ⟨MemRel.emptied reuse rel.heap.1 rel.heap.2.1 rel.heap.2.2, rel.caches, rel.host⟩, args⟩, room⟩


end Fir.Compiler.Primitives

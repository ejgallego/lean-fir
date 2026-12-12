import FirBlueprint.Targets.NatFragmentSound
import FirBlueprint.Targets.NatFragmentMonotone
import FirBlueprint.Targets.NatFragment
import FirBlueprint.Targets.NatAddExecutable

/-! The concrete relation inspects lookups. A hidden duplicate in the
source association list preserves every lookup but violates key uniqueness.
The source invariant applies to this actual related invocation too. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Source.Shadow

def input := 2 ^ 63

def single : RuntimeState := { heap := [(0, { object := .natural input })], nextLocation := 1 }

def duplicate (hidden : HeapCell) : RuntimeState :=
  { single with heap := single.heap ++ [(0, hidden)] }

def x : Value := .object (.heap 0)
def y : Value := .object (.tagged 0)

theorem same (hidden : HeapCell) (l : Location) :
    findCell? (duplicate hidden).heap l = findCell? single.heap l := by
  by_cases eq : 0 = l <;> simp [duplicate, single, findCell?, eq]

theorem notFresh (hidden : HeapCell) : ¬ SourceHeapFresh (duplicate hidden) := by
  intro fresh
  simpa [duplicate, single] using fresh.keysNodup

theorem transport {st : ConcreteRuntimeState} {w}
    (rel : ConcreteRuntimeRel st w single)
    (room : 2 * headerBytes ≤ st.heap.heapCursor) (hidden : HeapCell) :
    ConcreteRuntimeRel st w (duplicate hidden) := by
  refine ⟨?_, rel.globals, rel.world, rel.trace⟩
  have heap := rel.heap
  refine ⟨heap.frontier, heap.frontierBase, heap.witnessWellFormed, ?_, room, heap.descriptorsOwned,
    heap.descriptorRegion, heap.descriptorDisjoint, ?_, ?_, heap.promoted⟩
  · intro l c found
    rw [same] at found
    exact heap.locationsBeforeNext _ _ found
  · intro l c found
    rw [same] at found
    exact heap.semanticToConcrete _ _ found
  · intro l address mapped
    obtain ⟨cell, read, repr⟩ := heap.concreteToSemantic l address mapped
    exact ⟨cell, (same hidden l).trans read, repr⟩

theorem invocation :
    ∃ sym target hosts, ∃ st : Wasm.Store Host, ∃ w, ∃ l r : Word32,
      lowerSupported natAddProgram = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ValueRel w .tobject (.word32 l) x ∧ ValueRel w .tobject (.word32 r) y ∧
      ∀ hidden,
        let rt := duplicate hidden
        ¬ SourceHeapFresh rt ∧ ConcreteRuntimeRel st.host.runtime w rt ∧
        (∃ q : Shape natAddProgram ``sourceNatAdd, Sound q rt x y input 0 validationExternals) ∧
        ConcreteExportTerminatesWith hosts.env target.wasmModule natAddDeclaration.name.toString
          st [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]
          (NatAddRun.sumPost st rt x y input 0) := by
  obtain ⟨_, sym, target, hosts, _, _, lower, valid, adapt, resolve, _⟩ := NatAddRun.packageExists
  have price : naturalAllocationBytes input = 40 := by
    have le := (width_bound (a := input) (width := 1) (by decide)).mpr (by decide)
    have pos := width_pos input
    rw [price_eq, ite_eq_right (by decide : ¬ input ≤ maxImmediatePayload)]
    omega
  obtain ⟨_, heap, l, r, w, _, _, cursor, rel, first, second, _, _⟩ :=
    NatAddRun.prepare sym target.wasmModule input 0 (by rw [price]; decide)
  let st := replaceHeap (initialStore sym target.wasmModule natAddProvider) heap
  have eq : st.host.runtime.heap.heapCursor = 1064 := by rw [price] at cursor; exact cursor
  have room : 2 * headerBytes ≤ st.host.runtime.heap.heapCursor := by rw [eq]; decide
  have paid : st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (input + 0)) := by
    constructor <;> rw [eq]
    · decide
    · rw [Nat.add_zero, price]; decide
  obtain ⟨q⟩ := shape natAddSourceProgram
  refine ⟨_, _, _, st, w, l, r, lower, valid, adapt, resolve, first, second, ?_⟩
  intro hidden
  have related := transport (st := st.host.runtime) rel room hidden
  have left : NatArgument (duplicate hidden) x input := .heap 0 { object := .natural input } _ rfl rfl
  have right : NatArgument (duplicate hidden) y 0 := .tagged 0
  have targetRun := NatAddRun.boundary (st := st) (u := x) (v := y)
    lower adapt resolve related rfl first second left right (paid.weaken (Nat.zero_le _))
  exact ⟨notFresh hidden, related, ⟨q, q.sound provides related.heap.locationsBeforeNext left right⟩,
    targetRun.1.mp paid⟩

end Source.Shadow

end FirBlueprint.Targets.NatFragment

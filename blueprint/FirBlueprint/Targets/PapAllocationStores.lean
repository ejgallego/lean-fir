import FirBlueprint.Targets.ClosureResources
import FirBlueprint.Targets.ClosureTableIds
import FirBlueprint.Targets.PapReceiverStores

/-!
# Constructing the named call's store from a physical partial application

Run the partial-application host helper and the optional reference increment.
The caller supplies the physical capture lanes, both table entries and
enough space for the closure and the requested reserve.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}

/-- Only a retain on the freshly allocated closure needs an increment budget. -/
def RetainRoom (a : Capture s fn d ks caps) : Prop :=
  ∀ n check k, a.bound.control = .code (.inc a.decl.fvarId n check false k) →
    1 + n < UInt32.size

/-- The actual host operations between allocation and the named call. -/
inductive PhysicalPass (a : Capture s fn d ks caps) (initial : Wasm.Store Host)
    (addr : Word32) : MachineState → Wasm.Store Host → Prop where
  /-- Pass the allocated closure directly. -/
  | direct : PhysicalPass a initial addr a.bound initial
  /-- The same increment in the source and the host. -/
  | retain {n : Nat} {check : Bool} {k : LCNF.Code .impure} {rt : RuntimeState}
      {st : Wasm.Store Host}
      (control : a.bound.control = .code (.inc a.decl.fvarId n check false k))
      (inc : incLocation a.bound.runtime s.runtime.nextLocation n = .ok rt)
      (step : incrementStep n check initial [.i32 (UInt32.ofNat addr.value)] = .Return [] st) :
      PhysicalPass a initial addr (a.bound.continueWith rt a.bound.env k) st

private theorem Pass.realize {before : MachineState} {st : Wasm.Store Host}
    {w : RefinementWitness} {addr : Word32} (pass : Pass a before)
    (room : RetainRoom a) (rel : ConcreteRuntimeRel st.host.runtime w a.bound.runtime)
    (mapped : w.locations.lookup? s.runtime.nextLocation = some addr) :
    ∃ post, PhysicalPass a st addr before post ∧
      ConcreteRuntimeRel post.host.runtime w before.runtime := by
  cases pass with
  | direct => exact ⟨st, .direct, rel⟩
  | @retain n check k rt control inc =>
    have related : ValueRel w .tobject (.word32 addr)
        (.object (.heap s.runtime.nextLocation)) := .tobject (.heap (.mapped mapped))
    obtain ⟨heap, step, after⟩ := incrementStep_of_refines (initial := st)
      (amount := n) (check := check) (nextRuntime := rt) rel related inc (by
        intro l c eq hit
        cases eq
        simp [Capture.bound, MachineState.continueWith, alloc, findCell?] at hit
        cases hit
        exact room n check k control)
    exact ⟨_, .retain control inc step, after⟩

/-- Allocate the actual decoded lanes at the cursor and preserve the
reserved bytes. Return the host call and the pre-box relation through any
retain. Neither the post-heap nor the pointer is an input. -/
theorem NamedHop.allocate_store (h : NamedHop a) (room : RetainRoom a)
    {initial : Wasm.Store Host} {w : RefinementWitness}
    {fields : Array AbiKind} {args : List Wasm.Value}
    {reserve : Nat}
    (rel : ConcreteRuntimeRel initial.host.runtime w s.runtime)
    (row : ConstructorArgumentsRelated w fields.toList args caps.toList)
    (dispatch : w.closureDispatch = initial.host.closureDispatch)
    (descriptors : w.closureDescriptors = initial.host.closureDescriptors)
    (resources : ClosureResources initial.host.runtime.heap initial.host.closureDispatch
      initial.host.closureDescriptors fn d.params.size fields reserve) :
    let addr := closureAddress initial.host.runtime.heap
    ∃ heap post next,
      (∃ lanes, decodePhysicalLanes 0 fields.toList args = .ok lanes ∧
        allocateClosure initial.host.runtime.heap initial.host.closureDispatch
          initial.host.closureDescriptors fn d.params.size fields lanes.toArray = .ok (heap, addr)) ∧
      heap.AddressSpaceBudget reserve ∧
      (∀ result, partialApplyStep fn d.params.size caps.size fields result initial args =
        .Return [.i32 (UInt32.ofNat addr.value)] (replaceHeap initial heap)) ∧
      PhysicalPass a (replaceHeap initial heap) addr h.before post ∧
      w.Extends next ∧ next.locations.lookup? s.runtime.nextLocation = some addr ∧
      ConcreteRuntimeRel post.host.runtime next h.before.runtime := by
  intro addr
  obtain ⟨lanes, decoded, n, m, vals⟩ := row.decodePhysicalLanes 0
  have length : args.length = caps.size := by simpa using row.physicalLength.trans m.symm
  have count : fields.size = lanes.toArray.size := by simp [n]
  have semantic : caps.size = lanes.toArray.size := by simpa using m.trans n.symm
  have values : ∀ (i : Nat) k v x, fields[i]? = some k → lanes.toArray[i]? = some v →
      caps[i]? = some x → ValueRel w k v x := by simpa using vals
  have typed : ∀ (i : Nat) (k : AbiKind) (v : LaneValue), fields[i]? = some k →
      lanes.toArray[i]? = some v → v.valueType = k.valueType := by
    intro i k v kindAt laneAt
    have hi : i < caps.size := by
      rw [semantic]
      exact (Array.getElem?_eq_some_iff.mp laneAt).choose
    exact (values i k v caps[i] kindAt laneAt (Array.getElem?_eq_getElem hi)).physical_type
  have short : lanes.toArray.size < d.params.size := by
    rw [← semantic, evalArgs_size_of_ok a.read]
    exact a.short
  obtain ⟨heap, alloc, budget⟩ := resources.allocate rel.heap.frontier count short typed
  obtain ⟨_, _, target, descriptor⟩ := resources.ids
  have arity := resources.width
  -- Use the heap representation for allocation. The host operation ignores
  -- its result annotation. Its output is a pointer even for a tagged PAP,
  -- which cannot provide a semantic tagged-value relation.
  obtain ⟨ext, call, after, _, _⟩ := partialApplyStep_of_refines (resultKind := .object)
    rel (.inl rfl) length decoded
    count semantic short target (targetLookupOfId target) descriptor (descriptorLookupOfId descriptor)
    dispatch descriptors arity (short.trans arity) typed values alloc
  have mapped := w.lookup_bindClosure_location s.runtime.nextLocation addr fn d.params.size fields
  obtain ⟨post, pass, related⟩ := h.pass.realize (st := replaceHeap initial heap) room after mapped
  exact ⟨heap, post, _, ⟨lanes, decoded, alloc⟩, budget, fun _ => call, pass, ext, mapped, related⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

import Fir.Compiler.HeapRepresents
import Fir.Wasm.RuntimeOpLaws

/-!
# Closure shapes of an actual symbolic module

Dispatch and descriptor indices are allocated independently. Use the pairs
from the module's partial applications, and the exact checked identifiers
that the allocator puts in the header. A successful allocation witnesses
both lookups, even for tables larger than the addressable index space.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Fir.LeanIR Fir.Compiler

/-- The function and descriptor of each partial application, as they occur in it. -/
def packedShapes (ops : Array RuntimeOp) : List (Name × Array AbiKind) :=
  ops.toList.filterMap fun
    | .partialApply f _ _ fields _ => some (f, fields)
    | _ => none

theorem mem_packedShapes {ops : Array RuntimeOp} {f : Name} {ks : Array AbiKind} :
    (f, ks) ∈ packedShapes ops ↔ ∃ arity fixed result, RuntimeOp.partialApply f arity fixed ks result ∈ ops := by
  rw [packedShapes, List.mem_filterMap]
  constructor
  · rintro ⟨op, mem, eq⟩
    cases op <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨_, _, _, by simpa using mem⟩
  · rintro ⟨arity, fixed, result, mem⟩
    exact ⟨_, by simpa using mem, rfl⟩

def ClosureTables.ofModule (m : Fir.Wasm.Module) : ClosureTables :=
  ⟨m.closureDispatch, m.closureDescriptors, packedShapes m.runtimeOperations⟩

private theorem checkedIndex {field : String} {n : Nat} {id : UInt32}
    (ok : uint32Field field n = .ok id) : id.toNat = n := by
  unfold uint32Field at ok
  split at ok
  · rename_i small
    cases ok
    simp only [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt small
  · contradiction

private theorem find_checked {α : Type} [BEq α] [LawfulBEq α]
    {table : Array α} {x : α} {i : Nat} {id : UInt32}
    (found : table.findIdx? (· == x) = some i) (same : id.toNat = i) :
    table[id.toNat]? = some x := by
  obtain ⟨lt, eq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  rw [same, Array.getElem?_eq_getElem lt, beq_iff_eq.mp eq]

theorem dispatch_lookup {t : ClosureDispatchTable} {f : Name} {id : UInt32}
    (ok : closureTargetId t f = .ok id) : t.lookup? id = some f := by
  unfold closureTargetId at ok
  cases found : t.resolve? f with
  | none => simp [found] at ok
  | some i =>
    simp only [found] at ok
    exact find_checked found (checkedIndex ok)

theorem descriptor_lookup {t : ClosureDescriptorTable} {ks : Array AbiKind} {id : UInt32}
    (ok : closureDescriptorId t ks = .ok id) : t.lookup? id = some ks := by
  unfold closureDescriptorId at ok
  cases found : t.resolve? ks with
  | none => simp [found] at ok
  | some i =>
    simp only [found] at ok
    exact find_checked found (checkedIndex ok)

/-- The actual two checks preceding header allocation, for a pair that the module packs. -/
def ClosureTables.resolves (t : ClosureTables) (f : Name) (ks : Array AbiKind) : Bool :=
  (closureTargetId t.dispatch f).isOk && (closureDescriptorId t.descriptors ks).isOk && t.shapes.contains (f, ks)

private def firstUses {α : Type} [BEq α] (ops : Array RuntimeOp)
    (key : RuntimeOp → Option α) : Array α :=
  ops.foldl (init := #[]) fun keys op =>
    match key op with
    | none => keys
    | some x => if keys.contains x then keys else keys.push x

/-- The first-use table contains each extracted key. Its size is bounded
by the number of source operations, regardless of duplicate keys. -/
private theorem collected {α : Type} [BEq α] [LawfulBEq α]
    (ops : Array RuntimeOp) (key : RuntimeOp → Option α) :
    let table := firstUses ops key
    table.size ≤ ops.size ∧ ∀ op ∈ ops, ∀ x, key op = some x → x ∈ table := by
  let add := fun (keys : Array α) (op : RuntimeOp) =>
    match key op with
    | none => keys
    | some x => if keys.contains x then keys else keys.push x
  have done := Array.foldl_induction (as := ops) (init := #[]) (f := add)
    (fun n table => table.size ≤ n ∧
      ∀ i : Fin ops.size, i.val < n → ∀ x, key ops[i] = some x → x ∈ table)
    (by simp) (by
      intro i table ih
      refine ⟨?_, ?_⟩
      · unfold add
        cases key ops[i] with
        | none => exact Nat.le.step ih.1
        | some x =>
          dsimp only
          split
          · exact Nat.le.step ih.1
          · rw [Array.size_push]; exact Nat.succ_le_succ ih.1
      · intro j lt x get
        unfold add
        by_cases eq : j = i
        · subst j
          rw [get]
          dsimp only
          split
          next contains => simpa using contains
          next => simp
        · have old := ih.2 j (by omega) x get
          cases key ops[i] with
          | none => exact old
          | some y =>
            dsimp only
            split
            · exact old
            · exact Array.mem_push.mpr (.inl old))
  refine ⟨done.1, ?_⟩
  intro op mem x get
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
  exact done.2 ⟨i, lt⟩ lt x get

private theorem checked_lookup {α : Type} [BEq α] [LawfulBEq α]
    {table : Array α} {x : α} (mem : x ∈ table) (small : table.size ≤ UInt32.size) :
    ∃ i, table.findIdx? (· == x) = some i ∧ i < UInt32.size := by
  have found : table.findIdx? (· == x) = some (table.findIdx (· == x)) :=
    Array.findIdx?_eq_some_of_exists ⟨x, mem, by simp⟩
  exact ⟨_, found, Nat.lt_of_lt_of_le (Array.findIdx?_eq_some_iff_getElem.mp found).1 small⟩

/-- Every emitted partial application survives checked lookup when both
first-use tables were built from the given operation array. The bound
concerns module indexing, independently of the run's heap budget. -/
theorem ClosureTables.collected_resolves {ops : Array RuntimeOp}
    {f : Name} {ks : Array AbiKind} {arity fixed result}
    (member : RuntimeOp.partialApply f arity fixed ks result ∈ ops)
    (small : ops.size ≤ UInt32.size) :
    (ClosureTables.mk (collectClosureDispatch ops) (collectClosureDescriptors ops) (packedShapes ops)).resolves
      f ks = true := by
  obtain ⟨nd, dispatch⟩ := collected ops RuntimeOp.closureTarget?
  obtain ⟨nk, descriptors⟩ := collected ops RuntimeOp.closureDescriptor?
  obtain ⟨i, left, ilt⟩ := checked_lookup (dispatch _ member f rfl) (Nat.le_trans nd small)
  obtain ⟨j, right, jlt⟩ := checked_lookup (descriptors _ member ks rfl) (Nat.le_trans nk small)
  have dispatchEq : firstUses ops RuntimeOp.closureTarget? = collectClosureDispatch ops := by
    unfold firstUses collectClosureDispatch
    congr 1
    funext keys op
    cases op <;> rfl
  have descriptorsEq : firstUses ops RuntimeOp.closureDescriptor? = collectClosureDescriptors ops := by
    unfold firstUses collectClosureDescriptors
    congr 1
    funext keys op
    cases op <;> rfl
  rw [dispatchEq] at left
  rw [descriptorsEq] at right
  simp [ClosureTables.resolves, closureTargetId, closureDescriptorId,
    ClosureDispatchTable.resolve?, ClosureDescriptorTable.resolve?, left, right,
    uint32Field, ilt, jlt, Except.isOk, Except.toBool, mem_packedShapes.mpr ⟨_, _, _, member⟩]

private def shape? (t : ClosureTables) : RuntimeOp → Option (Name × Array AbiKind)
  | .partialApply f _ _ fields _ => if t.resolves f fields then some (f, fields) else none
  | _ => none

/-- Keep the target and capture descriptor paired as in the original
operation. Pairing unrelated entries could invent unused shapes. -/
def moduleClosures (m : Fir.Wasm.Module) : List (Name × Array AbiKind) :=
  m.runtimeOperations.toList.filterMap (shape? (.ofModule m))

theorem mem_moduleClosures {m : Fir.Wasm.Module} {f : Name} {ks : Array AbiKind} :
    (f, ks) ∈ moduleClosures m ↔
      (∃ arity fixed result, RuntimeOp.partialApply f arity fixed ks result ∈ m.runtimeOperations) ∧
      (ClosureTables.ofModule m).resolves f ks = true := by
  rw [moduleClosures, List.mem_filterMap]
  constructor
  · rintro ⟨op, mem, eq⟩
    cases op <;> simp only [shape?, reduceCtorEq] at eq
    rename_i g arity fixed fields result
    split at eq <;> cases eq
    exact ⟨⟨arity, fixed, result, by simpa using mem⟩, ‹_›⟩
  · rintro ⟨⟨arity, fixed, result, mem⟩, known⟩
    exact ⟨.partialApply f arity fixed ks result, by simpa using mem, by simp [shape?, known]⟩

theorem ClosureTables.ofModule_cover (m : Fir.Wasm.Module) :
    (ClosureTables.ofModule m).Cover (moduleClosures m) := by
  intro f ks mem
  have resolves := (mem_moduleClosures.mp mem).2
  unfold ClosureTables.resolves at resolves
  cases left : closureTargetId (ofModule m).dispatch f <;>
    cases right : closureDescriptorId (ofModule m).descriptors ks <;>
      simp [left, right, Except.isOk, Except.toBool] at resolves
  exact ⟨_, _, dispatch_lookup left, descriptor_lookup right, mem_packedShapes.mpr (mem_moduleClosures.mp mem).1⟩

/-- No closure packed by a successful concrete partial application can
be absent from the shapes advertised by its source module. -/
theorem packed_mem_moduleClosures {m : Fir.Wasm.Module} {f : Name}
    {arity fixed result} {ks : Array AbiKind} {captures : Array LaneValue}
    {state next : MemoryState} {address : Word32}
    (member : RuntimeOp.partialApply f arity fixed ks result ∈ m.runtimeOperations)
    (packed : allocateClosure state m.closureDispatch m.closureDescriptors
      f arity ks captures = .ok (next, address)) :
    (f, ks) ∈ moduleClosures m := by
  refine mem_moduleClosures.mpr ⟨⟨_, _, _, member⟩, ?_⟩
  have shape := mem_packedShapes.mpr ⟨_, _, _, member⟩
  unfold allocateClosure at packed
  by_cases count : ks.size = captures.size
  · by_cases partialApp : captures.size < arity
    · cases target : closureTargetId m.closureDispatch f <;>
        cases layout : closureDescriptorId m.closureDescriptors ks <;>
          simp [count, partialApp, target, layout, Bind.bind, Except.bind,
            Pure.pure, Except.pure, ClosureTables.resolves, ClosureTables.ofModule,
            Except.isOk, Except.toBool, shape] at packed ⊢
    · simp [count, partialApp, Bind.bind, Except.bind, Pure.pure, Except.pure] at packed
  · simp [count, Bind.bind, Except.bind] at packed

/-- The representation law for the actual module, without a side condition
on the number of operations, target indices or capture descriptors. -/
theorem represents_module {source : Fir.Wasm.Module} {m} {rt : Spec.Runtime .bits32} {roots}
    (own : Spec.Ownership m rt roots Spec.noSlots)
    (small : Contract.heapBytes rt.heap ≤ Contract.floorBytes)
    (known : ∀ (l : Spec.Location) c, rt.heap[l]? = some c → c.live = true →
      Contract.Known (moduleClosures source) c.object) :
    ∃ mem addrMap, HeapRel (ClosureTables.ofModule source) rt.heap mem addrMap :=
  HeapRel.represents (ClosureTables.ofModule_cover source) own small known

end Fir.Wasm.Concrete.SpecHeap

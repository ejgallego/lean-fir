import Fir.Compiler.HeapRepresents

/-!
# Closure shapes of an actual symbolic module

Dispatch and descriptor indices are allocated independently. Use the pairs
from the module's partial applications, and the exact checked identifiers
that the allocator puts in the header. A successful allocation witnesses
both lookups, even for tables larger than the addressable index space.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Fir.LeanIR Fir.Compiler

def ClosureTables.ofModule (m : Fir.Wasm.Module) : ClosureTables :=
  ⟨m.closureDispatch, m.closureDescriptors⟩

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

private local instance : LawfulBEq AbiKind where
  rfl := by intro k; cases k <;> rfl
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | cases h

theorem descriptor_lookup {t : ClosureDescriptorTable} {ks : Array AbiKind} {id : UInt32}
    (ok : closureDescriptorId t ks = .ok id) : t.lookup? id = some ks := by
  unfold closureDescriptorId at ok
  cases found : t.resolve? ks with
  | none => simp [found] at ok
  | some i =>
    simp only [found] at ok
    exact find_checked found (checkedIndex ok)

/-- These are the actual two checks preceding header allocation. -/
def ClosureTables.resolves (t : ClosureTables) (f : Name) (ks : Array AbiKind) : Bool :=
  (closureTargetId t.dispatch f).isOk && (closureDescriptorId t.descriptors ks).isOk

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
  exact ⟨_, _, dispatch_lookup left, descriptor_lookup right⟩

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
  unfold allocateClosure at packed
  by_cases count : ks.size = captures.size
  · by_cases partialApp : captures.size < arity
    · cases target : closureTargetId m.closureDispatch f <;>
        cases layout : closureDescriptorId m.closureDescriptors ks <;>
          simp [count, partialApp, target, layout, Bind.bind, Except.bind,
            Pure.pure, Except.pure, ClosureTables.resolves, ClosureTables.ofModule,
            Except.isOk, Except.toBool] at packed ⊢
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

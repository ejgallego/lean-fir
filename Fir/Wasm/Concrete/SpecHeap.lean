import Fir.Wasm.Concrete.SpecBridge
import Fir.Wasm.Concrete.ClosureRuntime
import Fir.Wasm.Emit.ResidentContainerLayout

/-!
# Heap relation for all object kinds

`SpecHeapRel` covers constructors. `HeapRel` covers every kind that has a
layout: closures, boxed scalars, strings, naturals, integers, byte arrays and
arrays as well. A closure refers to its module's tables, hence `ClosureTables`.

Every source object is one counted block. There is no promoted tag: a natural
above `2^31 - 1`, or a boxed `UInt32`, is an ordinary object.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Lean.Compiler
open Fir.LeanIR
open Fir.Compiler

/-- Module tables that give closure headers their meaning. A header holds one
index into each of the first two tables. `shapes` lists the pairs of function and
descriptor that the module packs, so it says which two indices belong together. -/
structure ClosureTables where
  dispatch : ClosureDispatchTable
  descriptors : ClosureDescriptorTable
  shapes : List (Lean.Name × Array AbiKind)

def scalarKind : ScalarType → BoxedScalarKind
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .usize
  | .float32 => .float32
  | .float => .float

def boxKind (s : Spec.ScalarValue .bits32) : BoxedScalarKind := scalarKind s.type

/-- Words `xs` start at `base`, `stride` bytes apart. -/
def WordsRel (state : MemoryState) (addrMap : AddrMap) (base stride : Nat)
    (xs : Array (Spec.Value .bits32)) : Prop :=
  ∀ (i : Nat) (v : Spec.Value .bits32), xs[i]? = some v →
    ∃ w, state.memory.readWord32 (base + stride * i) = .ok w ∧ SpecObjectRel addrMap w v

def BytesRel (state : MemoryState) (base : Nat) (bytes : List UInt8) : Prop :=
  ∀ (i : Nat) (b : UInt8), bytes[i]? = some b → state.memory.readByte (base + i) = .ok b

/-- The word of a capture slot. It represents the captured value. A slot of kind erased
is never read, so it can also hold 0 for any value that is not a reference. -/
def CaptureRel (addrMap : AddrMap) (k : AbiKind) (w : Word32) (v : Spec.Value .bits32) : Prop :=
  SpecObjectRel addrMap w v ∨ (k = .erased ∧ w = .zero ∧ v.loc? = none)

/-- Header words and payload of each kind. The size of a string and the capacity
of a byte array are immediate numbers. The descriptor of a closure is one that
the module packs for its function. -/
def ObjectRel (tables : ClosureTables) (state : MemoryState) (addrMap : AddrMap)
    (addr : Word32) (hdr : Header) (cell : Spec.HeapCell .bits32) : Prop :=
  match cell.object with
  | .ctor c => SpecCtorCellRel state addrMap addr cell c
  | .closure f arity xs =>
      hdr.kind = .closure ∧ tables.dispatch.lookup? hdr.aux0 = some f ∧
      hdr.aux1.toNat = arity ∧ hdr.aux2.toNat = xs.size ∧
      headerBytes + 8 * xs.size ≤ hdr.allocationBytes.toNat ∧
      ∃ kinds, tables.descriptors.lookup? hdr.aux3 = some kinds ∧ (f, kinds) ∈ tables.shapes ∧
        kinds.size = xs.size ∧
        ∀ (i : Nat) k v, kinds[i]? = some k → xs[i]? = some v →
          k.isObjectField = true ∧
          ∃ w, state.memory.readClosureCapture (closureCaptureAddress addr.value i) k = .ok (.word32 w) ∧
            CaptureRel addrMap k w v
  | .boxed s =>
      hdr.kind = .boxed ∧ hdr.aux0 = (boxKind s).code ∧
      hdr.aux1 = UInt32.ofNat (boxKind s).payloadBytes ∧ hdr.aux2 = 0 ∧ hdr.aux3 = 0 ∧
      hdr.allocationBytes.toNat = align8 (headerBytes + boxedPayloadBytes) ∧
      ∃ p, state.memory.readUInt64 (addr.value + headerBytes) = .ok p ∧ p.toNat = s.bits
  | .string s =>
      hdr.kind = .string ∧ hdr.aux0 = stringUtf8Marker ∧
      hdr.aux1.toNat = (stringUtf8Bytes s).length ∧
      (stringUtf8Bytes s).length ≤ maxImmediatePayload ∧ hdr.aux2 = 0 ∧ hdr.aux3 = 0 ∧
      headerBytes + (stringUtf8Bytes s).length ≤ hdr.allocationBytes.toNat ∧
      BytesRel state (addr.value + headerBytes) (stringUtf8Bytes s)
  | .natural n =>
      hdr.kind = .natural ∧ hdr.aux0 = bigNaturalMarker ∧
      headerBytes + naturalLimbBytes * hdr.aux1.toNat ≤ hdr.allocationBytes.toNat ∧
      readNaturalLimbs state.memory addr.value 0 hdr.aux1.toNat = .ok n
  | .integer i =>
      hdr.kind = .integer ∧ hdr.aux0 = integerSignMagnitudeMarker ∧
      hdr.aux2 = integerSign i ∧ hdr.aux3 = 0 ∧
      0 < hdr.aux1.toNat ∧
      hdr.allocationBytes.toNat = align8 (headerBytes + naturalLimbBytes * hdr.aux1.toNat) ∧
      readNaturalLimbs state.memory addr.value 0 hdr.aux1.toNat = .ok (integerMagnitude i)
  | .byteArray b =>
      hdr.kind = .byteArray ∧ hdr.aux0 = Emit.ResidentContainerLayout.byteArrayMarker ∧
      hdr.aux1.toNat = b.size ∧ b.size ≤ hdr.aux2.toNat ∧
      hdr.aux2.toNat ≤ maxImmediatePayload ∧ hdr.aux3 = 0 ∧
      headerBytes + hdr.aux2.toNat ≤ hdr.allocationBytes.toNat ∧
      BytesRel state (addr.value + headerBytes) b.data.toList
  | .array xs =>
      hdr.kind = .opaque ∧ hdr.aux0 = residentArrayMarker ∧
      hdr.aux1.toNat = xs.size ∧ xs.size ≤ hdr.aux2.toNat ∧ hdr.aux3 = 0 ∧
      hdr.allocationBytes.toNat = residentArrayAllocationBytes hdr.aux2.toNat ∧
      WordsRel state addrMap (addr.value + headerBytes) target.semanticSlotBytes xs
  | .opaque _ => False

/-- One live source cell at `addr`, inside the allocated part of memory. -/
def CellRel (tables : ClosureTables) (state : MemoryState) (addrMap : AddrMap)
    (addr : Word32) (cell : Spec.HeapCell .bits32) : Prop :=
  ∃ hdr, state.readLiveHeader addr = .ok hdr ∧
    addr.value + hdr.allocationBytes.toNat ≤ state.heapCursor ∧ SpecRcRel hdr cell ∧
    ObjectRel tables state addrMap addr hdr cell

/-- `SpecHeapRel` with every object kind. -/
structure HeapRel (tables : ClosureTables) (h : Spec.Heap .bits32) (state : MemoryState)
    (addrMap : AddrMap) : Prop where
  frontier : state.FrontierInvariant
  cursorPos : 0 < state.heapCursor
  domainBound : ∀ l addr, addrMap l = some addr → l < h.size
  live : ∀ (l : Spec.Location) cell, h[l]? = some cell → cell.live = true →
    ∃ addr, addrMap l = some addr ∧ addr.classify = .heap ∧ CellRel tables state addrMap addr cell
  disjoint : ∀ l₁ l₂ c₁ c₂ a₁ a₂ h₁ h₂,
    l₁ ≠ l₂ →
    h[l₁]? = some c₁ → c₁.live = true →
    h[l₂]? = some c₂ → c₂.live = true →
    addrMap l₁ = some a₁ → addrMap l₂ = some a₂ →
    state.readLiveHeader a₁ = .ok h₁ → state.readLiveHeader a₂ = .ok h₂ →
    a₁.value + h₁.allocationBytes.toNat ≤ a₂.value ∨
      a₂.value + h₂.allocationBytes.toNat ≤ a₁.value

theorem CaptureRel.kept {m : AddrMap} {k : AbiKind} {w : Word32} {v : Spec.Value .bits32} (rel : CaptureRel m k w v)
    (kept : k ≠ .erased) : SpecObjectRel m w v :=
  rel.resolve_right fun no => kept no.1

theorem CaptureRel.imp {m n : AddrMap} {k : AbiKind} {w : Word32} {v : Spec.Value .bits32} (rel : CaptureRel m k w v)
    (into : SpecObjectRel m w v → SpecObjectRel n w v) : CaptureRel n k w v :=
  rel.elim (fun word => .inl (into word)) .inr

theorem CaptureRel.mono {m n : AddrMap} {k : AbiKind} {w : Word32} {v : Spec.Value .bits32} (ext : m.Extends n)
    (rel : CaptureRel m k w v) : CaptureRel n k w v :=
  rel.imp (·.mono ext)

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}

/-- The law `TargetModel.mapped`. -/
theorem HeapRel.mapped (rel : HeapRel tables h state addrMap) {l : Spec.Location}
    (live : Spec.LiveAt h l) : ∃ addr, addrMap l = some addr ∧ addr.classify = .heap := by
  obtain ⟨cell,at_,alive⟩ := live
  obtain ⟨addr,map,heap,_⟩ := rel.live l cell at_ alive
  exact ⟨addr,map,heap⟩

theorem HeapRel.initial : HeapRel tables #[] MemoryState.initial AddrMap.empty where
  frontier := MemoryState.initial_frontierInvariant
  cursorPos := by decide
  domainBound := fun _ _ h => by simp [AddrMap.empty] at h
  live := fun _ _ h => by simp at h
  disjoint := fun _ _ _ _ _ _ _ _ _ h => by simp at h

/-- The existing constructor proofs carry over. -/
theorem HeapRel.ofConstructors (rel : SpecHeapRel h state addrMap) : HeapRel tables h state addrMap where
  frontier := rel.frontier
  cursorPos := rel.cursorPos
  domainBound := rel.domainBound
  live := by
    intro l cell at_ alive
    obtain ⟨addr,map,heap,obj⟩ := rel.liveMapped l cell at_ alive
    refine ⟨addr,map,heap,?_⟩
    cases e : cell.object <;> rw [e] at obj <;> try exact obj.elim
    obtain ⟨hdr,read,_,_,extent,_,_,_,_,rc⟩ := obj.header
    exact ⟨hdr,read,extent,rc,by simpa only [ObjectRel,e] using obj⟩
  disjoint := rel.disjoint

/-- The two relations agree on heaps of constructors. -/
theorem HeapRel.toConstructors (rel : HeapRel tables h state addrMap)
    (only : ∀ (l : Spec.Location) cell, h[l]? = some cell → cell.live = true → ∃ c, cell.object = .ctor c) :
    SpecHeapRel h state addrMap where
  frontier := rel.frontier
  cursorPos := rel.cursorPos
  domainBound := rel.domainBound
  liveMapped := by
    intro l cell at_ alive
    obtain ⟨addr,map,heap,hdr,_,_,_,obj⟩ := rel.live l cell at_ alive
    obtain ⟨c,e⟩ := only l cell at_ alive
    refine ⟨addr,map,heap,?_⟩
    rw [e]; simpa only [ObjectRel,e] using obj
  disjoint := rel.disjoint

end Fir.Wasm.Concrete.SpecHeap

import Fir.Wasm.Concrete.SpecHeapCanonical
import Fir.Wasm.Concrete.SpecHeapNumbers
import Fir.Compiler.Contract
import Fir.Wasm.Concrete.SpecHeap

/-!
# Small heaps are representable

Proof of the law `TargetModel.represents` for `HeapRel`. The memory image is
written down as a list of bytes: a reserved prefix, then one block for every
live cell. Dead cells take no space.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Lean.Compiler
open Fir.LeanIR
open Fir.Compiler

/-! ## Reading a stored byte list -/

/-- The bytes `bs` are stored from address `a`. -/
def Stored (M : LinearMemory) (a : Nat) (bs : List UInt8) : Prop :=
  ∀ (i : Nat) (b : UInt8), bs[i]? = some b → M[a + i]? = some b

theorem Stored.left {M a xs ys} (h : Stored M a (xs ++ ys)) : Stored M a xs := by
  intro i b e
  refine h i b ?_
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e

theorem Stored.right {M a xs ys} (h : Stored M a (xs ++ ys)) : Stored M (a + xs.length) ys := by
  intro i b e
  rw [Nat.add_assoc]
  refine h _ b ?_
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact e

/-- Entries of equal width can be found by index. -/
theorem Stored.entry {α} {enc : α → List UInt8} {k : Nat} {xs : List α} {M : LinearMemory} {a : Nat}
    (width : ∀ x ∈ xs, (enc x).length = k) (h : Stored M a (xs.flatMap enc)) {i : Nat} {x : α}
    (at_ : xs[i]? = some x) : Stored M (a + k * i) (enc x) := by
  induction xs generalizing a i with
  | nil => simp at at_
  | cons y ys ih =>
    rw [List.flatMap_cons] at h
    cases i with
    | zero => simp at at_; subst at_; simpa using h.left
    | succ i =>
      have r := ih (fun x hx => width x (by simp [hx])) h.right (by simpa using at_)
      rw [width y (by simp)] at r
      rwa [show a + k * (i + 1) = a + k + k * i by rw [Nat.mul_succ]; omega]

theorem Stored.byte {M a bs} (h : Stored M a bs) {i : Nat} {b : UInt8} (e : bs[i]? = some b) :
    M.readByte (a + i) = .ok b := by
  simp [LinearMemory.readByte, h i b e]

theorem Stored.bytes {state : MemoryState} {a bs} (h : Stored state.memory a bs) : BytesRel state a bs :=
  fun _ _ e => h.byte e

def le32 (v : UInt32) : List UInt8 :=
  [LinearMemory.byte32 v 0, LinearMemory.byte32 v 8, LinearMemory.byte32 v 16, LinearMemory.byte32 v 24]

def le64 (v : UInt64) : List UInt8 := le32 v.toUInt32 ++ le32 (v >>> (32 : UInt64)).toUInt32

@[simp] theorem le32_length (v) : (le32 v).length = 4 := rfl
@[simp] theorem le64_length (v) : (le64 v).length = 8 := rfl

theorem le32_sum (v : UInt32) :
    (LinearMemory.byte32 v 0).toUInt32 + (LinearMemory.byte32 v 8).toUInt32 * 256 +
      (LinearMemory.byte32 v 16).toUInt32 * 65536 + (LinearMemory.byte32 v 24).toUInt32 * 16777216 = v := by
  apply UInt32.toNat_inj.mp
  have bound := v.toNat_lt
  simp [LinearMemory.byte32, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

theorem le64_sum (v : UInt64) :
    v.toUInt32.toUInt64 + (v >>> (32 : UInt64)).toUInt32.toUInt64 * 4294967296 = v := by
  apply UInt64.toNat_inj.mp
  have bound := v.toNat_lt
  simp [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem Stored.u32 {M a v} (h : Stored M a (le32 v)) : M.readUInt32 a = .ok v := by
  have b0 := h.byte (i := 0) rfl
  have b1 := h.byte (i := 1) rfl
  have b2 := h.byte (i := 2) rfl
  have b3 := h.byte (i := 3) rfl
  unfold LinearMemory.readUInt32
  rw [Nat.add_zero] at b0
  rw [b0,b1,b2,b3]
  exact congrArg Except.ok (le32_sum v)

theorem Stored.u64 {M a v} (h : Stored M a (le64 v)) : M.readUInt64 a = .ok v := by
  unfold LinearMemory.readUInt64
  rw [h.left.u32, show M.readUInt32 (a + 4) = _ from h.right.u32]
  exact congrArg Except.ok (le64_sum v)

theorem Stored.word {M a} {w : Word32} (h : Stored M a (le32 (UInt32.ofNat w.value))) :
    M.readWord32 a = .ok w := by
  unfold LinearMemory.readWord32
  rw [h.u32]
  have small : (UInt32.ofNat w.value).toNat = w.value := by
    have := w.isLt; simp [wordModulus] at this ⊢; omega
  simp only [bind, Except.bind, small, Word32.ofNat?, w.isLt, dite_true]
  rfl

theorem Stored.limbs {M : LinearMemory} {base : Nat} {ls : List UInt64} {k : Nat}
    (h : Stored M (base + headerBytes + naturalLimbBytes * k) (ls.flatMap le64)) :
    readNaturalLimbs M base k ls.length = .ok (naturalLimbsValue ls) := by
  induction ls generalizing k with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons] at h
    have rest := ih (k := k + 1) (by
      have r := h.right
      rwa [le64_length, Nat.add_assoc, show naturalLimbBytes * k + 8 = naturalLimbBytes * (k + 1) by
        simp [naturalLimbBytes]; omega] at r)
    simp only [List.length_cons, readNaturalLimbs, h.left.u64, rest]
    rfl

def headerImage (hdr : Header) : List UInt8 := hdr.words.flatMap le32

@[simp] theorem headerImage_length (hdr) : (headerImage hdr).length = headerBytes := rfl

theorem Stored.exactWords {M : LinearMemory} {addr : Word32} {hdr : Header}
    (h : Stored M addr.value (headerImage hdr)) : hdr.ExactWords M addr :=
  ⟨fun _ _ e => (h.entry (fun x _ => le32_length x) e).u32⟩

theorem Stored.header {M : LinearMemory} {addr : Word32} {hdr : Header}
    (h : Stored M addr.value (headerImage hdr)) : Header.read M addr = .ok hdr := by
  have word : ∀ (i : Nat) (w : UInt32), hdr.words[i]? = some w → M.readUInt32 (addr.value + 4 * i) = .ok w :=
    fun i w e => (h.entry (fun x _ => le32_length x) e).u32
  have w0 := word 0 _ rfl
  have w1 := word 1 _ rfl
  have w2 := word 2 _ rfl
  have w3 := word 3 _ rfl
  have w4 := word 4 _ rfl
  have w5 := word 5 _ rfl
  have w6 := word 6 _ rfl
  have w7 := word 7 _ rfl
  unfold Header.read
  simp only [headerKindOffset, headerFlagsOffset, headerRefCountOffset, headerAllocationBytesOffset,
    headerAux0Offset, headerAux1Offset, headerAux2Offset, headerAux3Offset]
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at w0 w1 w2 w3 w4 w5 w6 w7
  simp only [w0,w1,w2,w3,w4,w5,w6,w7, bind, Except.bind, ObjectKind.ofCode_code]
  obtain ⟨kind,p,l,rc,n,a0,a1,a2,a3⟩ := hdr
  cases p <;> cases l <;> simp [Header.flags, pure, Except.pure]

/-! ## One object -/

def wordOf (am : AddrMap) : Spec.Value .bits32 → Word32
  | .object (.tagged p b) => Word32.encodeImmediate p b
  | .object (.heap l) => (am l).getD Word32.zero
  | _ => Word32.zero

/-- The references of `v` have heap addresses. -/
def Mapped (am : AddrMap) (v : Spec.Value .bits32) : Prop :=
  ∀ l, v.loc? = some l → ∃ a, am l = some a ∧ a.classify = .heap

theorem wordOf_rel {am v} (mapped : Mapped am v) (boxed : ∀ s, v ≠ .scalar s) :
    SpecObjectRel am (wordOf am v) v := by
  match v with
  | .object (.tagged p b) => exact .tagged p b
  | .object (.heap l) =>
    obtain ⟨a,e,heap⟩ := mapped l rfl
    simp only [wordOf,e,Option.getD_some]; exact .heap l a e heap
  | .scalar s => exact absurd rfl (boxed s)
  | .erased => exact .erased

theorem not_scalar {v : Spec.Value .bits32} (h : v.matchesType .tobject = true) (s) : v ≠ .scalar s := by
  rintro rfl; cases s <;> exact absurd h (by simp [Spec.Value.matchesType,Spec.ScalarValue.type]; decide)

def wordImage (am : AddrMap) (v : Spec.Value .bits32) : List UInt8 := le32 (UInt32.ofNat (wordOf am v).value)

theorem wordsRel_of_stored {state : MemoryState} {am a} {xs : Array (Spec.Value .bits32)}
    (h : Stored state.memory a (xs.toList.flatMap (wordImage am)))
    (mapped : ∀ v ∈ xs, Mapped am v) (boxed : ∀ v ∈ xs, ∀ s, v ≠ .scalar s) :
    WordsRel state am a 4 xs := by
  intro i v e
  have mem := Array.mem_of_getElem? e
  exact ⟨wordOf am v,(h.entry (k := 4) (fun _ _ => rfl) (by simpa using e)).word,wordOf_rel (mapped v mem) (boxed v mem)⟩

theorem flatMap_width {α} (enc : α → List UInt8) (k : Nat) (xs : List α) (width : ∀ x, (enc x).length = k) :
    (xs.flatMap enc).length = k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,width,Nat.mul_succ,Nat.add_comm]

/-- Payload of an object, before rounding. A string or byte array above the size
limit asks for more than the address space. -/
def payloadBytes : Spec.HeapObject .bits32 → Nat
  | .ctor c => 4 * (c.objectFields.size + c.usizeFields.size) + c.scalarBytes.size
  | .closure _ _ xs => 8 * xs.size
  | .boxed _ => 8
  | .string s => containerExtent (stringUtf8Bytes s).length
  | .natural n => 8 * (naturalLimbs n).length
  | .integer i => 8 * (naturalLimbs (integerMagnitude i)).length
  | .byteArray b => containerExtent b.size
  | .array xs => 4 * xs.size
  | .opaque _ => 0

def cellBytes (obj : Spec.HeapObject .bits32) : Nat := align8 (headerBytes + payloadBytes obj)

/-- The part of a block that depends on the object. -/
structure Shape where
  kind : ObjectKind
  aux0 : UInt32 := 0
  aux1 : UInt32 := 0
  aux2 : UInt32 := 0
  aux3 : UInt32 := 0
  payload : List UInt8

def rcWord (cell : Spec.HeapCell .bits32) : UInt32 :=
  if cell.persistent then 0 else UInt32.ofNat cell.rc

def Shape.header (s : Shape) (cell : Spec.HeapCell .bits32) : Header where
  kind := s.kind
  persistent := cell.persistent
  live := true
  refCount := rcWord cell
  allocationBytes := UInt32.ofNat (cellBytes cell.object)
  aux0 := s.aux0
  aux1 := s.aux1
  aux2 := s.aux2
  aux3 := s.aux3

/-- The tables of a module contain every closure shape in `closures`. -/
def ClosureTables.Cover (tables : ClosureTables) (closures : List (Lean.Name × Array Fir.Wasm.AbiKind)) : Prop :=
  ∀ f kinds, (f,kinds) ∈ closures → ∃ i j,
    tables.dispatch.lookup? i = some f ∧ tables.descriptors.lookup? j = some kinds ∧ (f,kinds) ∈ tables.shapes

/-- Tables that list every shape in order. -/
def ClosureTables.ofShapes (closures : List (Lean.Name × Array Fir.Wasm.AbiKind)) : ClosureTables :=
  ⟨(closures.map (·.1)).toArray,(closures.map (·.2)).toArray,closures⟩

theorem ClosureTables.ofShapes_cover {closures} (small : closures.length < 2 ^ 32) :
    (ClosureTables.ofShapes closures).Cover closures := by
  intro f kinds mem
  obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have same : (UInt32.ofNat i).toNat = i := by
    simp only [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨UInt32.ofNat i,UInt32.ofNat i,
    by simp [ofShapes,ClosureDispatchTable.lookup?,same,at_],
    by simp [ofShapes,ClosureDescriptorTable.lookup?,same,at_],mem⟩

/-- Data needed to lay out a source object. A fresh input uses the artifact's
paired shapes. Repacking an existing representation can retain the two
indices it already uses, without assuming any extra source-side shape law. -/
def LayoutAvailable (tables : ClosureTables) : Spec.HeapObject .bits32 → Prop
  | .closure f arity xs =>
    arity < UInt32.size ∧ ∃ i j kinds,
      tables.dispatch.lookup? i = some f ∧ tables.descriptors.lookup? j = some kinds ∧ (f,kinds) ∈ tables.shapes ∧
      kinds.size = xs.size ∧ ∀ (n : Nat) k v, kinds[n]? = some k → xs[n]? = some v →
        k.isObjectField = true ∧ ((∀ s, v ≠ .scalar s) ∨ (k = .erased ∧ v.loc? = none))
  | .opaque _ => False
  | _ => True

theorem LayoutAvailable.of_known {tables : ClosureTables} {closures}
    (cover : tables.Cover closures) {obj} (known : Contract.Known closures obj) :
    LayoutAvailable tables obj := by
  cases obj <;> try exact True.intro
  case «opaque» => exact known.elim
  case closure f arity xs =>
    obtain ⟨arityFits,kinds,mem,count,each⟩ := known
    obtain ⟨i,j,hi,hj,shape⟩ := cover f kinds mem
    refine ⟨arityFits,i,j,kinds,hi,hj,shape,count,?_⟩
    intro n k v hk hv
    have compatible := each n k v hk hv
    unfold Contract.captureFits at compatible
    split at compatible <;> first | exact ⟨rfl,.inl (by rintro s ⟨⟩)⟩ | contradiction

theorem ObjectRel.layout {tables : ClosureTables} {mem am addr hdr c}
    (rel : ObjectRel tables mem am addr hdr c) : LayoutAvailable tables c.object := by
  cases eq : c.object <;> simp only [ObjectRel, eq] at rel <;> try exact True.intro
  case closure =>
    obtain ⟨_,dispatch,arity,_,_,kinds,desc,shape,len,fields⟩ := rel
    refine ⟨by rw [← arity]; exact hdr.aux1.toNat_lt, _, _, kinds, dispatch, desc, shape, len, ?_⟩
    intro i k v hk hv
    obtain ⟨field, _, _, value⟩ := fields i k v hk hv
    exact ⟨field, value.elim (fun word => .inl (by cases word <;> rintro _ ⟨⟩)) fun free => .inr ⟨free.1, free.2.2⟩⟩

/-- Captures are padded to eight bytes. -/
def captureImage (am : AddrMap) (v : Spec.Value .bits32) : List UInt8 := wordImage am v ++ le32 0

theorem Stored.capture {M a am k v} (h : Stored M a (captureImage am v)) (width : Fir.Wasm.AbiKind.valueType k = .i32) :
    M.readClosureCapture a k = .ok (.word32 (wordOf am v)) := by
  unfold LinearMemory.readClosureCapture
  rw [width]
  simp only [h.left.word, show M.readUInt32 (a + 4) = _ from h.right.u32]
  rfl

theorem constructorHeader_of_live {state : MemoryState} {addr hdr} (read : state.readLiveHeader addr = .ok hdr)
    (heap : addr.classify = .heap) (kind : hdr.kind = .constructor) :
    readConstructorHeader state addr = .ok hdr := by
  have same : (hdr.kind == .constructor) = true := by rw [kind]; rfl
  simp [readConstructorHeader,heap,read,liftMemory,same,bind,Except.bind,pure,Except.pure]

theorem object_image {tables : ClosureTables} {m am}
    {cell : Spec.HeapCell .bits32} (wf : Spec.ObjectWF m cell.object) (known : LayoutAvailable tables cell.object)
    (small : cellBytes cell.object < 2 ^ 32) (mapped : ∀ v ∈ cell.object.fields, Mapped am v) :
    ∃ s : Shape, s.payload.length = payloadBytes cell.object ∧ ∀ (state : MemoryState) (addr : Word32),
      state.readLiveHeader addr = .ok (s.header cell) → addr.classify = .heap →
      addr.value + cellBytes cell.object ≤ state.heapCursor → SpecRcRel (s.header cell) cell →
      Stored state.memory (addr.value + headerBytes) s.payload →
      ObjectRel tables state am addr (s.header cell) cell ∧ NumberShape cell.object (s.header cell) := by
  have room : headerBytes + payloadBytes cell.object ≤ cellBytes cell.object := align8_ge _
  have extent : ∀ s : Shape, (s.header cell).allocationBytes.toNat = cellBytes cell.object := by
    intro s; simp only [Shape.header, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt small
  have fits : ∀ n, n ≤ payloadBytes cell.object → (UInt32.ofNat n).toNat = n := by
    intro n le; simp only [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold ObjectRel
  cases e : cell.object with
  | ctor c =>
    rw [e] at wf room extent fits mapped small
    simp only [payloadBytes] at room fits
    obtain ⟨tag,_,_,_,typed⟩ := wf
    let objs := c.objectFields.toList.flatMap (wordImage am)
    let sizes := c.usizeFields.toList.flatMap fun u => le32 (UInt32.ofBitVec (u.getD 0))
    have objsLen : objs.length = 4 * c.objectFields.size := by
      exact flatMap_width (wordImage am) 4 c.objectFields.toList fun _ => rfl
    have sizesLen : sizes.length = 4 * c.usizeFields.size := by
      exact flatMap_width _ 4 c.usizeFields.toList fun _ => rfl
    refine ⟨⟨.constructor,UInt32.ofNat c.tag,UInt32.ofNat c.objectFields.size,UInt32.ofNat c.usizeFields.size,
      UInt32.ofNat c.scalarBytes.size,objs ++ (sizes ++ c.scalarBytes.toList.map (·.getD 0))⟩,?_,?_⟩
    · simp [objsLen,sizesLen,payloadBytes]; omega
    intro state addr read heap inside rc stored
    refine ⟨?_,trivial⟩
    have tagFits : (UInt32.ofNat c.tag).toNat = c.tag := by
      simp only [UInt32.toNat_ofNat']; refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt tag (by decide))
    have ctorRead := constructorHeader_of_live read heap rfl
    refine ⟨⟨_,read,rfl,?_,?_,tagFits,fits _ (by omega),fits _ (by omega),fits _ (by omega),rc⟩,?_,?_,?_⟩
    · rw [extent]; simp only [cellBytes,payloadBytes,specCtorAllocationBytes,target]; exact Nat.le_of_eq (by congr 1; omega)
    · rw [extent]; exact inside
    · intro i v at_
      obtain ⟨w,readW,rel⟩ := wordsRel_of_stored stored.left mapped (fun v hv => not_scalar (typed v hv)) i v at_
      refine ⟨w,?_,rel⟩
      have lt := (Array.getElem?_eq_some_iff.mp at_).1
      unfold readObjectField
      simp only [ctorRead,bind,Except.bind,Shape.header,fits c.objectFields.size (by omega),lt]
      simpa [liftMemory,target] using congrArg liftMemory readW
    · intro i u at_
      have lt := (Array.getElem?_eq_some_iff.mp at_).1
      have readU := (stored.right.left.entry (k := 4) (fun _ _ => rfl) (by simpa using at_)).u32
      unfold readUSizeField
      simp only [ctorRead,bind,Except.bind,Shape.header,fits c.objectFields.size (by omega),fits c.usizeFields.size (by omega),lt]
      rw [objsLen] at readU
      have pos : addr.value + headerBytes + target.semanticSlotBytes * (c.objectFields.size + i) =
        addr.value + headerBytes + 4 * c.objectFields.size + 4 * i := by simp only [target]; omega
      rw [pos]
      simpa [liftMemory] using congrArg liftMemory readU
    · intro off b at_
      have readB := stored.right.right.byte (i := off) (b := b) (by simp [at_])
      rw [objsLen,sizesLen] at readB
      rw [← readB]; congr 1; simp only [target]; omega
  | closure f arity xs =>
    rw [e] at known room extent fits mapped small
    simp only [payloadBytes] at room fits
    obtain ⟨arityFits,i,j,kinds,hi,hj,shape,count,each⟩ := known
    refine ⟨⟨.closure,i,UInt32.ofNat arity,UInt32.ofNat xs.size,j,xs.toList.flatMap (captureImage am)⟩,?_,?_⟩
    · exact flatMap_width (captureImage am) 8 xs.toList fun _ => rfl
    intro state addr read heap inside rc stored
    refine ⟨?_,trivial⟩
    refine ⟨rfl,hi,?_,fits _ (by omega),?_,kinds,hj,shape,count,?_⟩
    · simp only [Shape.header,UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt arityFits
    · rw [extent]; exact room
    · intro n k v hk hv
      obtain ⟨field,boxed⟩ := each n k v hk hv
      have width : k.valueType = .i32 := by cases k <;> first | rfl | cases field
      have cap := (stored.entry (k := 8) (fun _ _ => rfl) (by simpa using hv)).capture width
      refine ⟨field,wordOf am v,cap,?_⟩
      cases v with
      | scalar s =>
        rcases boxed with boxed | ⟨rfl,_⟩
        · exact absurd rfl (boxed s)
        · exact .inr ⟨rfl,rfl,rfl⟩
      | _ => exact .inl (wordOf_rel (mapped _ (Array.mem_of_getElem? hv)) (by rintro s ⟨⟩))
  | boxed s =>
    rw [e] at room extent small
    have bits : s.bits < 2 ^ 64 := by
      cases s with
      | uint8 v => have := v.toNat_lt; simp only [Spec.ScalarValue.bits]; omega
      | uint16 v => have := v.toNat_lt; simp only [Spec.ScalarValue.bits]; omega
      | uint32 v => have := v.toNat_lt; simp only [Spec.ScalarValue.bits]; omega
      | uint64 v => exact v.toNat_lt
      | usize v => have : v.toNat < 2 ^ 32 := v.isLt; simp only [Spec.ScalarValue.bits]; omega
      | float32 v => have := v.toNat_lt; simp only [Spec.ScalarValue.bits]; omega
      | float v => exact v.toNat_lt
    refine ⟨⟨.boxed,(boxKind s).code,UInt32.ofNat (boxKind s).payloadBytes,0,0,le64 (UInt64.ofNat s.bits)⟩,rfl,?_⟩
    intro state addr read heap inside rc stored
    refine ⟨?_,trivial⟩
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,_,stored.u64,?_⟩
    · exact extent _
    · simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt bits
  | string s =>
    rw [e] at room extent fits small
    simp only [payloadBytes] at room fits
    have short : (stringUtf8Bytes s).length ≤ maxImmediatePayload :=
      containerExtent_small (by unfold wordModulus; omega)
    rw [containerExtent_eq short] at room fits
    refine ⟨⟨.string,stringUtf8Marker,UInt32.ofNat (stringUtf8Bytes s).length,0,0,stringUtf8Bytes s⟩,
      (containerExtent_eq short).symm,?_⟩
    intro state addr read heap inside rc stored
    refine ⟨?_,trivial⟩
    refine ⟨rfl,rfl,fits _ (Nat.le_refl _),short,rfl,rfl,?_,stored.bytes⟩
    rw [extent]; exact room
  | natural n =>
    rw [e] at wf room extent fits
    simp only [payloadBytes] at room fits
    have count := fits (naturalLimbs n).length (by omega)
    refine ⟨⟨.natural,bigNaturalMarker,UInt32.ofNat (naturalLimbs n).length,0,0,(naturalLimbs n).flatMap le64⟩,?_,?_⟩
    · exact flatMap_width le64 8 _ fun _ => rfl
    intro state addr read heap inside rc stored
    refine ⟨?_,wf,count,rfl,rfl,(extent _).trans (align8_limbs _)⟩
    refine ⟨rfl,rfl,?_,?_⟩
    · rw [extent]; simp only [Shape.header,count]; exact room
    · simp only [Shape.header,count]
      simpa [naturalLimbs_value] using stored.limbs (k := 0)
  | integer n =>
    rw [e] at wf room extent fits
    simp only [payloadBytes] at room fits
    have count := fits (naturalLimbs (integerMagnitude n)).length (by omega)
    refine ⟨⟨.integer,integerSignMagnitudeMarker,UInt32.ofNat (naturalLimbs (integerMagnitude n)).length,integerSign n,0,
      (naturalLimbs (integerMagnitude n)).flatMap le64⟩,?_,?_⟩
    · exact flatMap_width le64 8 _ fun _ => rfl
    intro state addr read heap inside rc stored
    refine ⟨?_,wf,count⟩
    refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_⟩
    · simp only [Shape.header,count]
      exact List.length_pos_iff.mpr (naturalLimbs_ne_nil _)
    · rw [extent]; simp only [Shape.header,count]; rfl
    · simp only [Shape.header,count]
      simpa [naturalLimbs_value] using stored.limbs (k := 0)
  | byteArray b =>
    rw [e] at room extent fits small
    simp only [payloadBytes] at room fits
    have short : b.size ≤ maxImmediatePayload := containerExtent_small (by unfold wordModulus; omega)
    rw [containerExtent_eq short] at room fits
    have count := fits b.size (Nat.le_refl _)
    refine ⟨⟨.byteArray,Emit.ResidentContainerLayout.byteArrayMarker,UInt32.ofNat b.size,UInt32.ofNat b.size,0,b.data.toList⟩,?_,?_⟩
    · exact (containerExtent_eq short).symm
    intro state addr read heap inside rc stored
    refine ⟨?_,trivial⟩
    refine ⟨rfl,rfl,count,Nat.le_of_eq count.symm,Nat.le_trans (Nat.le_of_eq count) short,rfl,?_,stored.bytes⟩
    rw [extent]; simp only [Shape.header,count]; exact room
  | array xs =>
    rw [e] at wf room extent fits mapped
    simp only [payloadBytes] at room fits
    have count := fits xs.size (by omega)
    refine ⟨⟨.opaque,residentArrayMarker,UInt32.ofNat xs.size,UInt32.ofNat xs.size,0,xs.toList.flatMap (wordImage am)⟩,?_,?_⟩
    · exact flatMap_width (wordImage am) 4 xs.toList fun _ => rfl
    intro state addr read heap inside rc stored
    refine ⟨?_,trivial⟩
    refine ⟨rfl,rfl,count,Nat.le_of_eq count.symm,rfl,?_,?_⟩
    · rw [extent]
      simp only [Shape.header,count]
      rfl
    · exact wordsRel_of_stored stored mapped (fun v hv => not_scalar (wf v hv))
  | «opaque» n => rw [e] at known; exact known.elim

/-! ## Sizes -/

theorem limbs_bytes (n : Nat) : 8 * (naturalLimbs n).length ≤ Nat.log2 n / 8 + 8 := by
  by_cases zero : n = 0
  · subst zero; rw [naturalLimbs]; simp [UInt64.size]
  have low := (naturalLimbs_pow_bounds n (by omega)).1
  have size : UInt64.size = 2 ^ 64 := rfl
  rw [size,← Nat.pow_mul] at low
  have := (Nat.le_log2 zero).mpr low
  omega

/-- The contract's charge already covers the padding of each block. -/
theorem cellBytes_le (obj : Spec.HeapObject .bits32) : cellBytes obj ≤ Contract.objectBytes obj := by
  have up : ∀ n, align8 n ≤ n + 7 := by intro n; unfold align8; omega
  by_cases closure : ∃ f arity xs, obj = .closure f arity xs
  · obtain ⟨f,arity,xs,rfl⟩ := closure
    have same : Contract.objectBytes (.closure f arity xs) = cellBytes (.closure f arity xs) := rfl
    omega
  refine Nat.le_trans (up _) ?_
  cases obj with
  | closure f arity xs => exact absurd ⟨f,arity,xs,rfl⟩ closure
  | string s =>
    have : (stringUtf8Bytes s).length = s.utf8ByteSize := rfl
    have := containerExtent_le_double (stringUtf8Bytes s).length
    simp only [payloadBytes,Contract.objectBytes,headerBytes]; omega
  | natural n => have := limbs_bytes n; simp only [payloadBytes,Contract.objectBytes,headerBytes]; omega
  | integer i =>
    have := limbs_bytes (integerMagnitude i)
    have same : integerMagnitude i = i.natAbs := by cases i <;> rfl
    simp only [payloadBytes,Contract.objectBytes,headerBytes]; rw [same] at this ⊢; omega
  | byteArray b =>
    have := containerExtent_le_double b.size
    simp only [payloadBytes,Contract.objectBytes,headerBytes]; omega
  | _ => simp only [payloadBytes,Contract.objectBytes,headerBytes]; omega

/-- Bytes used for location `l`. -/
def spanAt (h : Spec.Heap .bits32) (l : Nat) : Nat :=
  match h[l]? with
  | some c => if c.live then cellBytes c.object else 0
  | none => 0

/-- Bytes used before location `l`. -/
def offset (h : Spec.Heap .bits32) : Nat → Nat
  | 0 => 0
  | l + 1 => offset h l + spanAt h l

theorem offset_next (h) {i j : Nat} (lt : i < j) : offset h i + spanAt h i ≤ offset h j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge i j with k | k
    · exact Nat.le_trans (ih k) (Nat.le_add_right ..)
    · obtain rfl : i = j := by omega
      exact Nat.le_refl _

theorem spanAt_mod (h l) : spanAt h l % 8 = 0 := by
  unfold spanAt; split
  · split
    · exact align8_mod _
    · rfl
  · rfl

theorem offset_mod (h l) : offset h l % 8 = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => have := spanAt_mod h l; simp only [offset]; omega

theorem foldl_bytes (xs : List (Spec.HeapCell .bits32)) (n : Nat) :
    xs.foldl (fun n c => n + Contract.objectBytes c.object) n =
      n + (xs.map fun c => Contract.objectBytes c.object).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem offset_le (h : Spec.Heap .bits32) : offset h h.size ≤ Contract.heapBytes h := by
  have part : ∀ n ≤ h.size,
      offset h n ≤ ((h.toList.take n).map fun c => Contract.objectBytes c.object).sum := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro le
      have at_ : h.toList[n]? = some h[n] := by simp [Array.getElem?_eq_getElem (show n < h.size by omega)]
      have here : spanAt h n ≤ Contract.objectBytes h[n].object := by
        simp only [spanAt,Array.getElem?_eq_getElem (show n < h.size by omega)]
        split
        · exact cellBytes_le _
        · exact Nat.zero_le _
      have before := ih (by omega)
      rw [List.take_add_one,at_]
      simp only [offset,Option.toList,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
  have all := part h.size (Nat.le_refl _)
  rw [show h.size = h.toList.length from rfl,List.take_length] at all
  unfold Contract.heapBytes
  rw [← Array.foldl_toList,foldl_bytes,Nat.zero_add]
  exact all

/-! ## The whole heap -/

theorem Stored.piece {g : Nat → List UInt8} {off : Nat → Nat} {M : LinearMemory} {a n : Nat}
    (zero : off 0 = 0) (next : ∀ i, off (i + 1) = off i + (g i).length)
    (h : Stored M a ((List.range n).flatMap g)) {i : Nat} (lt : i < n) : Stored M (a + off i) (g i) := by
  have width : ∀ n, ((List.range n).flatMap g).length = off n := by
    intro n
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih,next]; simp
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append] at h
    rcases Nat.lt_or_ge i n with k | k
    · exact ih h.left k
    · obtain rfl : i = n := by omega
      have r := h.right
      rw [width] at r
      simpa using r

/-- Where the image puts location `l`. -/
def imageAt (h : Spec.Heap .bits32) : AddrMap := fun l =>
  match h[l]? with
  | some c => if c.live then Word32.ofNat? (heapBase + offset h l) else none
  | none => none

theorem rcRel {s : Shape} {cell : Spec.HeapCell .bits32} {n} (ok : Spec.ValidRC cell n) :
    SpecRcRel (s.header cell) cell := by
  have top : Spec.maxExactRC = 2147483647 := rfl
  have lim : stickyRefCountThreshold = 2147483647 := rfl
  rcases ok with ⟨p,f,z⟩ | ⟨p,f,z⟩ | ⟨p,f,pos,le,_⟩
  · refine ⟨rfl,?_,.inl ⟨p,f,z⟩⟩
    rw [f]; simp [Header.isFrozen,Shape.header,rcWord,p]
  · refine ⟨rfl,?_,.inr (.inl ⟨p,f⟩)⟩
    rw [f]; simp [Header.isFrozen,Shape.header,rcWord,p,z]
  · have exact_ : (UInt32.ofNat cell.rc).toNat = cell.rc := by
      simp only [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨rfl,?_,.inr (.inr ⟨p,f,pos,by omega,?_⟩)⟩
    · rw [f]; simp only [Header.isFrozen,Shape.header,rcWord,p]; simp; omega
    · simp only [Shape.header,rcWord,p]; exact exact_

theorem header_persistent {s : Shape} {cell : Spec.HeapCell .bits32} {n} (ok : Spec.ValidRC cell n)
    (persistent : (s.header cell).persistent = true) : (s.header cell).refCount = 0 := by
  rcases ok with ⟨p,_,z⟩ | ⟨p,_,_⟩ | ⟨p,_,_,_,_⟩
  · simp [Shape.header,rcWord,p,z]
  · simp [Shape.header,p] at persistent
  · simp [Shape.header,p] at persistent

/-- The constructed image occupies at most the contract charge, in addition
to the reserved prefix. -/
theorem HeapRel.pack {tables : ClosureTables} {m} {rt : Spec.Runtime .bits32} {roots}
    (own : Spec.Ownership m rt roots Spec.noSlots)
    (small : Contract.heapBytes rt.heap ≤ Contract.floorBytes)
    (known : ∀ (l : Spec.Location) c, rt.heap[l]? = some c → c.live = true → LayoutAvailable tables c.object) :
    ∃ mem addrMap, HeapRel tables rt.heap mem addrMap ∧ mem.heapCursor ≤ heapBase + Contract.heapBytes rt.heap ∧
      CanonicalHeaders rt.heap mem addrMap ∧ Numbers rt.heap mem addrMap := by
  generalize eh : rt.heap = h at small known
  have total : offset h h.size ≤ 2 ^ 20 := by
    have := offset_le h; simp only [Contract.floorBytes] at small; omega
  have base : heapBase = 1024 := rfl
  have lt_size : ∀ {l : Nat} {c : Spec.HeapCell .bits32}, h[l]? = some c → l < h.size :=
    fun e => (Array.getElem?_eq_some_iff.mp e).1
  have span : ∀ {l : Nat} {c : Spec.HeapCell .bits32}, h[l]? = some c → c.live = true → spanAt h l = cellBytes c.object := by
    intro l c e a; simp [spanAt,e,a]
  have placed : ∀ {l : Nat} {c : Spec.HeapCell .bits32}, h[l]? = some c → c.live = true →
      ∃ addr, imageAt h l = some addr ∧ addr.value = heapBase + offset h l ∧ addr.classify = .heap := by
    intro l c e a
    have next := offset_next h (lt_size e)
    have mod := offset_mod h l
    have fits : heapBase + offset h l < wordModulus := by simp only [wordModulus]; omega
    refine ⟨⟨heapBase + offset h l,fits⟩,by simp [imageAt,e,a,Word32.ofNat?,fits],rfl,?_⟩
    have nonzero : ¬ heapBase + offset h l = 0 := by omega
    have even : ¬ (heapBase + offset h l) % 2 = 1 := by omega
    have aligned : (heapBase + offset h l) % target.heapAlignment = 0 := by simp only [target]; omega
    unfold Word32.classify
    exact (ite_eq_right nonzero).trans ((ite_eq_right even).trans (ite_eq_left aligned))
  have image : ∀ l : Nat, ∃ bs : List UInt8, bs.length = spanAt h l ∧
      ∀ c, h[l]? = some c → c.live = true → ∃ s : Shape, ∀ (state : MemoryState) (addr : Word32),
        addr.classify = .heap → state.heapCursor ≤ state.memory.size →
        addr.value + cellBytes c.object ≤ state.heapCursor → Stored state.memory addr.value bs →
        state.readLiveHeader addr = .ok (s.header c) ∧ (s.header c).allocationBytes.toNat = cellBytes c.object ∧
          CellRel tables state (imageAt h) addr c ∧ (s.header c).ExactWords state.memory addr ∧
          ((s.header c).persistent = true → (s.header c).refCount = 0) ∧ NumberShape c.object (s.header c) := by
    intro l
    cases e : h[l]? with
    | none => exact ⟨[],by simp [spanAt,e],by simp⟩
    | some c =>
      cases a : c.live with
      | false => exact ⟨[],by simp [spanAt,e,a],by simp [a]⟩
      | true =>
        have coh := own.coherent l c (by rw [eh]; exact e) a
        have bound : cellBytes c.object < 2 ^ 32 := by
          have := offset_next h (lt_size e); rw [span e a] at this; omega
        obtain ⟨s,len,made⟩ := object_image (am := imageAt h) coh.1 (known l c e a) bound (by
          intro v hv child hc
          obtain ⟨j,hj⟩ := Array.getElem?_of_mem hv
          obtain ⟨rank,edge⟩ := own.graph
          obtain ⟨d,hd,live,_⟩ := edge l c j v child (by rw [eh]; exact e) a hj rfl hc
          obtain ⟨x,hx,_,heap⟩ := placed (by rw [← eh]; exact hd) live
          exact ⟨x,hx,heap⟩)
        have room : headerBytes + payloadBytes c.object ≤ cellBytes c.object := align8_ge _
        refine ⟨headerImage (s.header c) ++ (s.payload ++ List.replicate (cellBytes c.object - (headerBytes + payloadBytes c.object)) 0),?_,?_⟩
        · rw [span e a]; simp only [List.length_append,headerImage_length,List.length_replicate,len]; omega
        rintro _ ⟨⟩ _
        refine ⟨s,?_⟩
        intro state addr heap within inside stored
        have alloc : (s.header c).allocationBytes.toNat = cellBytes c.object := by
          simp only [Shape.header,UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt bound
        have read : state.readLiveHeader addr = .ok (s.header c) := by
          have aligned : cellBytes c.object % 8 = 0 := align8_mod _
          have top : headerBytes ≤ cellBytes c.object := by omega
          have fit : addr.value + cellBytes c.object ≤ state.memory.size := by omega
          have alive : (s.header c).live = true := rfl
          simp [MemoryState.readLiveHeader,heap,stored.left.header,alive,alloc,target,aligned,top,fit,
            bind,Except.bind,pure,Except.pure]
        have rc := rcRel (s := s) coh.2
        have ⟨rel,shape⟩ := made state addr read heap inside rc stored.right.left
        exact ⟨read,alloc,⟨_,read,by rw [alloc]; exact inside,rc,rel⟩,
          stored.left.exactWords,header_persistent coh.2,shape⟩
  have pick := Classical.axiomOfChoice image
  obtain ⟨g,hg⟩ := pick
  let bytes := List.replicate heapBase (0 : UInt8) ++ (List.range h.size).flatMap g
  have width : ∀ n, ((List.range n).flatMap g).length = offset h n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih]; simp [offset,(hg n).1]
  let state : MemoryState := ⟨bytes.toArray,heapBase + offset h h.size,[]⟩
  have size : state.memory.size = state.heapCursor := by simp [state,bytes,width]
  have stored : ∀ {l : Nat}, l < h.size → Stored state.memory (heapBase + offset h l) (g l) := by
    intro l lt
    have all : Stored state.memory 0 bytes := by intro i b e; simpa [state] using e
    have cells := all.right
    rw [List.length_replicate,Nat.zero_add] at cells
    exact cells.piece rfl (fun i => by simp [offset,(hg i).1]) lt
  have cell : ∀ {l : Nat} {c : Spec.HeapCell .bits32} {addr : Word32}, h[l]? = some c → c.live = true →
      imageAt h l = some addr → addr.value = heapBase + offset h l ∧ ∃ hdr, state.readLiveHeader addr = .ok hdr ∧
        hdr.allocationBytes.toNat = spanAt h l ∧ addr.classify = .heap ∧ CellRel tables state (imageAt h) addr c ∧
        hdr.ExactWords state.memory addr ∧ (hdr.persistent = true → hdr.refCount = 0) ∧ NumberShape c.object hdr := by
    intro l c addr e a at_
    obtain ⟨x,hx,val,heap⟩ := placed e a
    obtain rfl : x = addr := Option.some.inj (hx.symm.trans at_)
    obtain ⟨s,ok⟩ := (hg l).2 c e a
    have next := offset_next h (lt_size e)
    rw [span e a] at next
    obtain ⟨read,alloc,rel⟩ := ok state x heap (by omega) (by simp only [state]; omega) (by rw [val]; exact stored (lt_size e))
    exact ⟨val,_,read,by rw [alloc,span e a],heap,rel⟩
  refine ⟨state,imageAt h,?_,Nat.add_le_add_left (offset_le h) heapBase,⟨by simp only [state]; omega,?_⟩,?_⟩
  rotate_left
  · intro l c a hdr e v at_ get
    obtain ⟨val,_,read,_,_,_,words,count,_⟩ := cell e v at_
    cases read.symm.trans get
    exact ⟨by omega,words,count⟩
  · intro l c a hdr e v at_ get
    obtain ⟨_,_,read,_,_,_,_,_,shape⟩ := cell e v at_
    cases read.symm.trans get
    exact shape
  refine ⟨⟨?_,by omega,fun a lo hi => by omega⟩,by simp only [state]; omega,?_,?_,?_⟩
  · have := offset_mod h h.size; simp only [state,target]; omega
  · intro l addr e
    unfold imageAt at e
    split at e
    · next c at_ => exact lt_size at_
    · cases e
  · intro l c e a
    obtain ⟨addr,at_,_⟩ := placed e a
    obtain ⟨_,_,_,_,heap,rel,_⟩ := cell e a at_
    exact ⟨addr,at_,heap,rel⟩
  · intro l₁ l₂ c₁ c₂ a₁ a₂ h₁ h₂ ne e₁ v₁ e₂ v₂ p₁ p₂ r₁ r₂
    obtain ⟨x₁,k₁,s₁,n₁,_⟩ := cell e₁ v₁ p₁
    obtain ⟨x₂,k₂,s₂,n₂,_⟩ := cell e₂ v₂ p₂
    obtain rfl := Except.ok.inj (s₁.symm.trans r₁)
    obtain rfl := Except.ok.inj (s₂.symm.trans r₂)
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have := offset_next h lt; left; omega
    · have := offset_next h lt; right; omega

/-- The law `TargetModel.represents`. -/
theorem HeapRel.represents_canonical {tables : ClosureTables} {closures m} {rt : Spec.Runtime .bits32} {roots}
    (cover : tables.Cover closures) (own : Spec.Ownership m rt roots Spec.noSlots)
    (small : Contract.heapBytes rt.heap ≤ Contract.floorBytes)
    (known : ∀ (l : Spec.Location) c, rt.heap[l]? = some c → c.live = true → Contract.Known closures c.object) :
    ∃ mem addrMap, HeapRel tables rt.heap mem addrMap ∧ CanonicalHeaders rt.heap mem addrMap ∧ Numbers rt.heap mem addrMap := by
  obtain ⟨mem,am,rel,_,canonical⟩ := HeapRel.pack (tables := tables) own small
    (fun l c e live => .of_known cover (known l c e live))
  exact ⟨mem,am,rel,canonical⟩

theorem HeapRel.represents {tables : ClosureTables} {closures m} {rt : Spec.Runtime .bits32} {roots}
    (cover : tables.Cover closures) (own : Spec.Ownership m rt roots Spec.noSlots)
    (small : Contract.heapBytes rt.heap ≤ Contract.floorBytes)
    (known : ∀ (l : Spec.Location) c, rt.heap[l]? = some c → c.live = true → Contract.Known closures c.object) :
    ∃ mem addrMap, HeapRel tables rt.heap mem addrMap := by
  obtain ⟨mem,am,rel,_⟩ := HeapRel.represents_canonical cover own small known
  exact ⟨mem,am,rel⟩

/-- Rebuild the initial image from any legal representation. This is an
existence result before entry. No live machine addresses are relocated. -/
theorem HeapRel.repack {tables : ClosureTables} {m} {rt : Spec.Runtime .bits32} {roots}
    (own : Spec.Ownership m rt roots Spec.noSlots)
    (small : Contract.heapBytes rt.heap ≤ Contract.floorBytes)
    {s am} (old : HeapRel tables rt.heap s am) :
    ∃ mem addrMap, HeapRel tables rt.heap mem addrMap ∧ mem.heapCursor ≤ heapBase + Contract.heapBytes rt.heap ∧
      CanonicalHeaders rt.heap mem addrMap ∧ Numbers rt.heap mem addrMap := by
  apply HeapRel.pack own small
  intro l c e live
  obtain ⟨_,_,_,_,_,_,_,obj⟩ := old.live l c e live
  exact obj.layout

end Fir.Wasm.Concrete.SpecHeap

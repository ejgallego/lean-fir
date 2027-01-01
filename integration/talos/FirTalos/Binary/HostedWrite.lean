module

public import FirTalos.Binary.HostedView
public import FirTalos.Binary.LinkerMutation
public import FirTalos.Binary.HeapMask
public import FirTalos.HostedUpdateSteps
import all Fir.Wasm.Concrete.Memory

/-!
# Writes into live objects as operations of the linked module

An operation that changes one live object writes only bytes of that object. The
same writes on the linked memory give a memory that still mirrors the hosted
one, and they do not touch the free lists or the panic report.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Lean Wasm FirTalos.HostedSteps FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps Fir.Compiler.Primitives FirTalos.Resident.Reuse
open FirTalos.ResidentIncrement (SameTail)

variable {start g : Nat} {tables : ClosureTables} {h h' : Spec.Heap .bits32} {am : AddrMap}

/-- The bytes of the hosted memory that the linked memory has too. The linked memory can be larger. -/
def Mine (start : Nat) (s : MemoryState) (x : Nat) : Prop := Own start s.released x ∧ x < s.memory.size

/-- `s'` is `s` except for bytes of one live object. The step may also change nothing. -/
structure InObject (h : Spec.Heap .bits32) (am : AddrMap) (s s' : MemoryState) : Prop where
  size : s'.memory.size = s.memory.size
  cursor : s'.heapCursor = s.heapCursor
  released : s'.released = s.released
  bytes : s'.memory = s.memory ∨ ∃ (l : Spec.Location) (c : Spec.HeapCell .bits32) (a : Word32) (hdr : Header),
    h[l]? = some c ∧ c.live = true ∧ am l = some a ∧ s.readLiveHeader a = .ok hdr ∧
    ∀ x, x < a.value ∨ a.value + hdr.allocationBytes.toNat ≤ x → s'.memory[x]? = s.memory[x]?

/-- A changed byte belongs to the program, and it is not in the header or the link of a released block. -/
theorem InObject.away {s s' t : MemoryState} (view : Mirrors start s t) (free : Blocks s.released h s am)
    (inside : InObject h am s s') {x : Nat}
    (out : x < start ∨ ∃ b ∈ s.released, b.address.value ≤ x ∧ x < b.address.value + b.bytes) : s'.memory[x]? = s.memory[x]? := by
  rcases inside.bytes with same | ⟨l, c, a, hdr, cell, live, map, read, frame⟩
  · rw [same]
  · refine frame x ?_
    rcases out with low | ⟨b, mem, lo, hi⟩
    · have := view.above read; omega
    · rcases free.live b mem l c a hdr cell live map read with apart | apart <;> dsimp only at apart <;> omega

/-- The same for a write into the linked memory. -/
theorem InObject.other {s u u' : MemoryState} (inside' : InObject h am u u') (mirrors : Mirrors start s u) (rel : HeapRel tables h s am)
    (free : Blocks s.released h s am) : ∀ x, (x < start ∨ ∃ r ∈ s.released, r.address.value ≤ x ∧ x < r.address.value + r.bytes) →
      u'.memory[x]? = u.memory[x]? := by
  intro x out
  rcases inside'.bytes with same | ⟨l, c, w, hdr, cell, live, map, read, frame⟩
  · rw [same]
  · obtain ⟨w', map', _, old, readOld, _⟩ := rel.live l c cell live
    cases map.symm.trans map'
    have extent : hdr = old := by
      have own := fun x lo hi => mirrors.own free cell live map readOld (x := x) lo hi
      have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ w old readOld
      have again := readLiveHeader_of_bytes_eq (s₂ := u) mirrors.size readOld fun off lo hi =>
        readByte_of_get (mirrors.bytes off (own off lo (by omega)) (by omega)) (by omega)
      exact Except.ok.inj (read.symm.trans again)
    subst extent
    refine frame x ?_
    rcases out with low | ⟨r, mem, lo, hi⟩
    · have := mirrors.above readOld; omega
    · rcases free.live r mem l c w hdr cell live map readOld with apart | apart <;> dsimp only at apart <;> omega

/-- `s'` is `s` except for bytes that are neither below `start` nor in one of the blocks. -/
structure Spares (start : Nat) (blocks : ReleasedBlockIndex) (s s' : MemoryState) : Prop where
  size : s'.memory.size = s.memory.size
  cursor : s'.heapCursor = s.heapCursor
  released : s'.released = s.released
  away : ∀ x, (x < start ∨ ∃ r ∈ blocks, r.address.value ≤ x ∧ x < r.address.value + r.bytes) → s'.memory[x]? = s.memory[x]?

theorem InObject.spares {s s' u : MemoryState} (inside : InObject h am s s') (mirrors : Mirrors start s u) (free : Blocks s.released h s am) :
    Spares start s.released s s' := ⟨inside.size, inside.cursor, inside.released, fun _ out => inside.away mirrors free out⟩

theorem InObject.spares_other {s u u' : MemoryState} (inside' : InObject h am u u') (mirrors : Mirrors start s u) (rel : HeapRel tables h s am)
    (free : Blocks s.released h s am) : Spares start s.released u u' :=
  ⟨inside'.size, inside'.cursor, inside'.released, inside'.other mirrors rel free⟩

/-- What a step of the linked module leaves alone: the pages, the bytes of the blocks in `held`, the private range below
`start` except for the free lists, and the bytes behind the pages. The blocks are dead objects whose children are being released. -/
structure Keeps (start : Nat) (held : ReleasedBlockIndex) (mem mem' : Mem) : Prop where
  pages : mem'.pages = mem.pages
  bytes : ∀ r ∈ held, ∀ x, r.address.value ≤ x → x < r.address.value + r.bytes → mem'.bytes x = mem.bytes x
  other : ∀ x, heapBase ≤ x → x < start ∨ mem.pages * wasmPageBytes ≤ x → mem'.bytes x = mem.bytes x

/-- What an operation that allocates nothing does to the two memories, besides keeping `StoreView`. -/
structure NoAlloc (start : Nat) (s s' : MemoryState) (mem mem' : Mem) : Prop where
  size : s'.memory.size = s.memory.size
  cursor : s'.heapCursor = s.heapCursor
  released : ∀ r ∈ s'.released, r ∈ s.released ∨ start ≤ r.address.value
  keeps : Keeps start [] mem mem'

/-- The bytes between the end of the heap and the end of the memory stay zero. -/
theorem NoAlloc.frontier {s s' t : MemoryState} {mem mem' : Mem} (quiet : NoAlloc start s s' mem mem') (valid : s.FrontierInvariant)
    (mirrors : Mirrors start s' t) (low : start ≤ s.heapCursor) (inside : ∀ r ∈ s'.released, r.address.value + r.bytes ≤ s'.heapCursor) :
    s'.FrontierInvariant where
  cursorAligned := by rw [quiet.cursor]; exact valid.cursorAligned
  cursorInBounds := by rw [quiet.cursor, quiet.size]; exact valid.cursorInBounds
  unusedZero := fun x lo lt => by
    rw [← mirrors.bytes x ⟨by rw [quiet.cursor] at lo; omega, fun r mem => by have := inside r mem; have := mirrors.least r mem; omega⟩ lt]
    exact mirrors.frontier.unusedZero x (by rw [mirrors.cursor]; exact lo) (Nat.lt_of_lt_of_le lt mirrors.size)

theorem Spares.quiet {s s' u u' : MemoryState} {mem mem' : Mem} (inside : Spares start s.released s s') (inside' : Spares start s.released u u')
    (memory : ResidentMemoryRel u mem) (memory' : ResidentMemoryRel u' mem') (tail : SameTail mem mem') : NoAlloc start s s' mem mem' where
  size := inside.size
  cursor := inside.cursor
  released := fun r mem => .inl (inside.released ▸ mem)
  keeps := by
    refine ⟨tail.pages, fun _ no => absurd no (List.not_mem_nil), fun x _ out => ?_⟩
    by_cases lt : x < u.memory.size
    · have lt' : x < u'.memory.size := by rw [inside'.size]; exact lt
      have low : x < start := by have := memory.size_eq; omega
      have := inside'.away x (.inl low)
      rw [Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem lt'] at this
      rw [memory'.byte_eq x lt', memory.byte_eq x lt]
      exact Option.some.inj this
    · exact tail.bytes x (by have := memory.size_eq; omega)

/-- A write into a live object is such an operation. -/
theorem InObject.quiet {s s' u u' : MemoryState} {mem mem' : Mem} (inside : InObject h am s s') (inside' : InObject h am u u')
    (mirrors : Mirrors start s u) (rel : HeapRel tables h s am) (free : Blocks s.released h s am) (memory : ResidentMemoryRel u mem)
    (memory' : ResidentMemoryRel u' mem') (tail : SameTail mem mem') : NoAlloc start s s' mem mem' :=
  (inside.spares mirrors free).quiet (inside'.spares_other mirrors rel free) memory memory' tail

/-- The hosted memory and the linked memory after the same write. -/
theorem StoreView.spared {a : Store Host} {b : Store Unit} {s' u u' : MemoryState} {mem' : Mem}
    (view : StoreView start g a b) (memory : ResidentMemoryRel u b.mem) (mirrors : Mirrors start a.host.runtime.heap u)
    (pos : 0 < a.host.runtime.heap.heapCursor)
    (inside : Spares start a.host.runtime.heap.released a.host.runtime.heap s') (inside' : Spares start a.host.runtime.heap.released u u')
    (shares : Shares (Mine start a.host.runtime.heap) s'.memory u'.memory)
    (memory' : ResidentMemoryRel u' mem') (valid : u'.FrontierInvariant) (base : heapBase ≤ start) :
    StoreView start g (replaceHeap a s') { b with mem := mem' } := by
  have free' := inside'.away
  have bytes : ∀ x, (x < start ∨ ∃ r ∈ a.host.runtime.heap.released, r.address.value ≤ x ∧ x < r.address.value + r.bytes) →
      x < u.memory.size → mem'.bytes x = b.mem.bytes x := by
    intro x out lt
    have lt' : x < u'.memory.size := by rw [inside'.size]; exact lt
    rw [memory'.byte_eq x lt', memory.byte_eq x lt]
    have := free' x out
    rw [Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem lt'] at this
    exact Option.some.inj this
  refine ⟨⟨u', memory', ?_⟩, ?_, ?_⟩
  · exact {
      bytes := fun x own lt => shares x ⟨by simpa only [replaceHeap, inside.released] using own, by simpa only [replaceHeap, inside.size] using lt⟩
      size := by
        have := mirrors.size
        simp only [replaceHeap, inside.size, inside'.size]; exact this
      cursor := by simp only [replaceHeap, inside.cursor, inside'.cursor]; exact mirrors.cursor
      frontier := valid
      low := fun x lt v got => mirrors.low x lt v (by rwa [← inside.away x (.inl lt)])
      aligned := mirrors.aligned
      least := fun r mem => mirrors.least r (by simpa only [replaceHeap, inside.released] using mem) }
  · have top : 65536 ≤ u.memory.size := by
      have := mirrors.frontier.cursorInBounds
      rw [mirrors.cursor] at this
      have pages := memory.size_eq
      simp only [wasmPageBytes] at pages
      omega
    have small := view.lists.fits
    simp only [replaceHeap, inside.cursor, inside.released]
    have word {n : Nat} (lt : n < UInt32.size) (out : ∀ k, n ≤ k → k < n + 4 → (k < start ∨
        ∃ r ∈ a.host.runtime.heap.released, r.address.value ≤ k ∧ k < r.address.value + r.bytes) ∧ k < u.memory.size) :
        mem'.read32 (UInt32.ofNat n) = b.mem.read32 (UInt32.ofNat n) :=
      read32_congr lt fun k lo hi => bytes k (out k lo hi).1 (out k lo hi).2
    have within : ∀ r ∈ a.host.runtime.heap.released, r.address.value + r.bytes ≤ u.memory.size ∧
        r.address.value + r.bytes < UInt32.size ∧ 32 ≤ r.bytes := fun r mem => by
      have low := (view.lists.dead r mem).limit
      have := mirrors.frontier.cursorInBounds
      rw [mirrors.cursor] at this
      have : 32 ≤ r.bytes := view.lists.least r mem
      omega
    refine ⟨small, fun r mem => (view.lists.dead r mem).congr (Nat.le_refl _) fun i lt => ?_, view.lists.least, view.lists.apart,
      fun i lt => ?_⟩
    · have := within r mem
      exact word (by omega) fun k lo hi => ⟨.inr ⟨r, mem, by omega, by omega⟩, by omega⟩
    · have table : mem'.read32 (entryAt i) = b.mem.read32 (entryAt i) := by
        have : heapBase = 1024 := rfl
        have : UInt32.size = 4294967296 := rfl
        exact word (by omega) fun k lo hi => ⟨.inl (by omega), by omega⟩
      rw [table]
      refine (view.lists.chain i lt).congr fun r mem => ?_
      have mem := (List.mem_filter.mp mem).1
      have := within r mem
      have : headerAux3Offset = 28 := rfl
      exact word (by omega) fun k lo hi => ⟨.inr ⟨r, mem, by omega, by omega⟩, by omega⟩
  · simpa only [replaceHeap, inside.cursor] using view.frontier

/-- The same for a write into one live object. -/
theorem StoreView.write {a : Store Host} {b : Store Unit} {s' u u' : MemoryState} {mem' : Mem}
    (view : StoreView start g a b) (memory : ResidentMemoryRel u b.mem) (mirrors : Mirrors start a.host.runtime.heap u)
    (rel : HeapRel tables h a.host.runtime.heap am) (free : Blocks a.host.runtime.heap.released h a.host.runtime.heap am)
    (inside : InObject h am a.host.runtime.heap s') (inside' : InObject h am u u')
    (shares : Shares (Mine start a.host.runtime.heap) s'.memory u'.memory)
    (memory' : ResidentMemoryRel u' mem') (valid : u'.FrontierInvariant) (base : heapBase ≤ start) :
    StoreView start g (replaceHeap a s') { b with mem := mem' } :=
  view.spared memory mirrors rel.cursorPos (inside.spares mirrors free) (inside'.spares_other mirrors rel free) shares memory' valid base

/-! ## One write in both memories -/

/-- A write that only depends on, and only changes, the bytes from `lo` to `hi`. -/
def Writes (lo hi : Nat) (write : LinearMemory → Except MemoryError LinearMemory) : Prop :=
  ∀ {P : Nat → Prop}, (∀ x, lo ≤ x → x < hi → P x) → Carries P write

variable {s u : MemoryState}

theorem Mirrors.sameHeader (mirrors : Mirrors start s u) (free : Blocks s.released h s am) {l : Spec.Location}
    {c : Spec.HeapCell .bits32} {a : Word32} {hdr : Header} (cell : h[l]? = some c) (live : c.live = true)
    (map : am l = some a) (read : s.readLiveHeader a = .ok hdr) : u.readLiveHeader a = .ok hdr := by
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr read
  exact readLiveHeader_of_bytes_eq mirrors.size read fun off lo hi =>
    readByte_of_get (mirrors.bytes off (mirrors.own free cell live map read lo (by omega)) (by omega)) (by omega)

/-- A write into a live object also succeeds in the linked memory, with the same effect. -/
theorem Mirrors.write (mirrors : Mirrors start s u) (rel : HeapRel tables h s am) (free : Blocks s.released h s am) {l : Spec.Location}
    {c : Spec.HeapCell .bits32} {a : Word32} {hdr : Header} (cell : h[l]? = some c) (live : c.live = true)
    (map : am l = some a) (read : s.readLiveHeader a = .ok hdr) {write : LinearMemory → Except MemoryError LinearMemory}
    (writes : Writes a.value (a.value + hdr.allocationBytes.toNat) write) {r : LinearMemory} (ran : write s.memory = .ok r) :
    ∃ r', write u.memory = .ok r' ∧ InObject h am s { s with memory := r } ∧ InObject h am u { u with memory := r' } ∧
      Shares (Mine start s) r r' ∧ MemoryState.FrontierInvariant { u with memory := r' } := by
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr read
  obtain ⟨_, read', limit, _⟩ := rel.at_live cell live map
  cases read.symm.trans read'
  have mine : ∀ x, a.value ≤ x → x < a.value + hdr.allocationBytes.toNat → Mine start s x := fun x lo hi =>
    ⟨mirrors.own free cell live map read lo hi, by omega⟩
  obtain ⟨r', ran', shares, _⟩ := writes mine (fun x own => mirrors.bytes x own.1 own.2) ran
  obtain ⟨_, again, _, keeps⟩ := writes (P := fun x => a.value ≤ x ∧ x < a.value + hdr.allocationBytes.toNat)
    (fun x lo hi => ⟨lo, hi⟩) (fun _ _ => rfl) ran
  cases ran.symm.trans again
  obtain ⟨_, again', _, keeps'⟩ := writes (P := fun x => a.value ≤ x ∧ x < a.value + hdr.allocationBytes.toNat)
    (fun x lo hi => ⟨lo, hi⟩) (fun _ _ => rfl) ran'
  cases ran'.symm.trans again'
  have frame {m m' : LinearMemory} (keeps : KeepsPrivate (fun x => a.value ≤ x ∧ x < a.value + hdr.allocationBytes.toNat) m m')
      (x : Nat) (out : x < a.value ∨ a.value + hdr.allocationBytes.toNat ≤ x) : m'[x]? = m[x]? :=
    keeps.same x (by omega)
  refine ⟨r', ran', ⟨keeps.size, rfl, rfl, .inr ⟨l, c, a, hdr, cell, live, map, read, frame keeps⟩⟩,
    ⟨keeps'.size, rfl, rfl, .inr ⟨l, c, a, hdr, cell, live, map, mirrors.sameHeader free cell live map read, frame keeps'⟩⟩,
    shares, ?_⟩
  have old := mirrors.frontier
  have size := keeps'.size
  exact ⟨old.cursorAligned, by simp only [size]; exact old.cursorInBounds, fun x lo hi => by
    simp only [size] at hi
    exact (frame keeps' x (.inr (by have := mirrors.cursor; simp only at lo; omega))).trans (old.unusedZero x lo hi)⟩

/-! ## Operations that write -/

/-- On a justified call, `f` writes into one live object, with the same effect in both memories. -/
def Mutates (start : Nat) (op : Fir.Wasm.RuntimeOp) (f : HostFn Host) : Prop :=
  ∀ {tables h am} {a : Store Host} {u : MemoryState} {args : List Value},
    HeapRel tables h a.host.runtime.heap am → HeapRel tables h u am →
    Blocks a.host.runtime.heap.released h a.host.runtime.heap am → Mirrors start a.host.runtime.heap u →
    Fine tables h am a args op →
    ∃ vs s' u', f.invoke a args = .Return vs (replaceHeap a s') ∧
      f.invoke (replaceHeap a u) args = .Return vs (replaceHeap a u') ∧
      InObject h am a.host.runtime.heap s' ∧ InObject h am u u' ∧
      Shares (Mine start a.host.runtime.heap) s'.memory u'.memory ∧ u'.FrontierInvariant

/-- What a write needs of the relation between the two stores. -/
structure Writing (R : Store Host → Store Unit → Prop) (ends : Store Host → Prop) (start g : Nat) : Prop
    extends Reading R ends start g where
  base : heapBase ≤ start
  /-- The rest of the relation does not depend on the contents of the objects. It can depend on all that `NoAlloc` keeps. -/
  replace : ∀ {a b s' mem}, R a b → NoAlloc start a.host.runtime.heap s' b.mem mem → StoreView start g (replaceHeap a s') { b with mem := mem } →
    R (replaceHeap a s') { b with mem := mem }

/-- The two memories are equal, and the rest of the linked store is that of `b`. -/
def SameAs (b : Store Unit) (x : Store Host) (y : Store Unit) : Prop :=
  ResidentMemoryRel x.host.runtime.heap y.mem ∧ ∃ mem, y = { b with mem := mem } ∧ SameTail b.mem mem

variable {V : Type} {m n : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {k : Nat} {imp : ImportDecl} {op : Fir.Wasm.RuntimeOp}
  {f : HostFn Host} {code : Program}

/-- A helper that is right for equal memories is right for the relation of the linked module. -/
theorem operation_write (mutates : Mutates start op f) (writing : Writing R ends start g)
    (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some (CallGuard.strict.wrap op f))
    (helper : ∀ b₀, Operation m n (withHost env k f) (SameAs b₀) view full (fun _ => False) z k code) :
    Operation m n env R view full ends z k code where
  returns {a a' b s s' t fuel} rel more done := by
    obtain ⟨vs, invoked, rfl⟩ := execOne_host imported host done
    obtain ⟨⟨tables, h, am, mem, fine⟩, raw⟩ := strict_return invoked
    have store := writing.store rel
    obtain ⟨u, same, mirrors⟩ := store.memory
    obtain ⟨_, s', u', first, again, inside, inside', shares, valid⟩ :=
      mutates mem.1 (mirrors.heapRel mem.1 mem.2.blocks) mem.2.blocks mirrors fine
    cases first.symm.trans raw
    refine ((helper b).returns (a := replaceHeap a u) (b := b) ⟨same, b.mem, rfl, .refl _⟩ more
      (execOne_host_eq imported (withHost_at host) again)).imp ?_ id
    rintro ⟨_, t', ⟨same', mem', rfl, tail⟩, more', walk⟩
    exact ⟨_, t', writing.replace rel (inside.quiet inside' mirrors mem.1 mem.2.blocks same same' tail) (store.write same mirrors mem.1 mem.2.blocks inside inside' shares same' valid writing.base),
      more', walk⟩
  traps _ _ done ended := by
    rcases strict_trap (execOne_host_trap imported host done) with rfl | ⟨⟨tables, h, am, mem, fine⟩, raw⟩
    · exact absurd ended (writing.refusal _)
    · rename_i rel _
      obtain ⟨u, same, mirrors⟩ := (writing.store rel).memory
      obtain ⟨_, _, _, first, _⟩ := mutates mem.1 (mirrors.heapRel mem.1 mem.2.blocks) mem.2.blocks mirrors fine
      cases first.symm.trans raw

/-! ## Writes into constructors -/

theorem writes_byte {lo hi p : Nat} {v : UInt8} (low : lo ≤ p) (high : p + 1 ≤ hi) : Writes lo hi (·.writeByte p v) :=
  fun inside => carries_byte v (inside p low (by omega))

theorem writes_word {lo hi p : Nat} {v : UInt32} (low : lo ≤ p) (high : p + 4 ≤ hi) : Writes lo hi (·.writeUInt32 p v) :=
  fun inside => carries_word v fun i lt => inside (p + i) (by omega) (by omega)

theorem writes_half {lo hi p : Nat} {v : UInt16} (low : lo ≤ p) (high : p + 2 ≤ hi) : Writes lo hi (·.writeUInt16 p v) :=
  fun inside => Carries.bind (carries_byte _ (inside p low (by omega))) (carries_byte _ (inside (p + 1) (by omega) (by omega)))

theorem writes_long {lo hi p : Nat} {v : UInt64} (low : lo ≤ p) (high : p + 8 ≤ hi) : Writes lo hi (·.writeUInt64 p v) :=
  fun inside => Carries.bind (carries_word _ fun i lt => inside (p + i) (by omega) (by omega))
    (carries_word _ fun i lt => inside (p + 4 + i) (by omega) (by omega))

theorem writes_words {lo hi p : Nat} {vs : List UInt32} (low : lo ≤ p) (high : p + 4 * vs.length ≤ hi) :
    Writes lo hi (·.writeUInt32s p vs) :=
  fun inside => carries_words vs fun i lt => inside (p + i) (by omega) (by omega)

/-- `run` finds the header of a constructor and writes inside of this object. -/
def WritesCtor (a : Word32) (run : MemoryState → Except ConcreteError MemoryState) : Prop :=
  ∀ hdr : Header, headerBytes + target.semanticSlotBytes * (hdr.aux1.toNat + hdr.aux2.toNat) + hdr.aux3.toNat ≤
      hdr.allocationBytes.toNat →
    ∃ write, ∀ {s t}, readConstructorHeader s a = .ok hdr → run s = .ok t →
      Writes a.value (a.value + hdr.allocationBytes.toNat) write ∧ ∃ r, write s.memory = .ok r ∧ t = { s with memory := r }

theorem Mirrors.writeCtor (mirrors : Mirrors start s u) (rel : HeapRel tables h s am) (rel' : HeapRel tables h u am)
    (free : Blocks s.released h s am) {a : Word32} {v : Spec.Value .bits32}
    {f : Spec.Constructor .bits32 → Spec.Exec (Spec.Constructor .bits32)} (val : SpecValueRel am (.word32 a) v)
    (step : Spec.modifyCtor h v f = .ok h') {run : MemoryState → Except ConcreteError MemoryState} (writes : WritesCtor a run)
    {s' u' : MemoryState} (ran : run s = .ok s') (ran' : run u = .ok u') :
    InObject h am s s' ∧ InObject h am u u' ∧ Shares (Mine start s) s'.memory u'.memory ∧ u'.FrontierInvariant := by
  obtain ⟨l, c, k, k', rfl, cell, live, _, obj, _, rfl⟩ := spec_modifyCtor_decompose step
  cases val with
  | heap _ _ map _ =>
    obtain ⟨hdr, read, _⟩ := rel.at_live cell live map
    have ext := rel.ctor_extent cell live map obj read
    have ext' := rel'.ctor_extent cell live map obj (mirrors.sameHeader free cell live map read)
    obtain ⟨write, spec⟩ := writes hdr ext.fields
    obtain ⟨inside, r, wrote, rfl⟩ := spec ext.read ran
    obtain ⟨_, r', wrote', rfl⟩ := spec ext'.read ran'
    obtain ⟨_, again, one, two, shares, valid⟩ := mirrors.write rel free cell live map read inside wrote
    cases wrote'.symm.trans again
    exact ⟨one, two, shares, valid⟩

theorem lifted {x : Except MemoryError LinearMemory} {r : LinearMemory} (ok : liftMemory x = .ok r) : x = .ok r := by
  cases x with
  | error e => simp [liftMemory] at ok
  | ok y => simpa [liftMemory] using ok

theorem writes_objectField {a w : Word32} {i : Nat} : WritesCtor a (writeObjectField · a i w) := by
  intro hdr room
  refine ⟨fun m => m.writeUInt32 (objectFieldAddress a.value i) (UInt32.ofNat w.value), fun {s t} read ran => ?_⟩
  simp only [writeObjectField, readObjectField, read, bind, Except.bind, pure, Except.pure] at ran
  by_cases lt : i < hdr.aux1.toNat
  · simp only [lt, ↓reduceIte] at ran
    split at ran
    · cases ran
    split at ran
    · cases ran
    next r wrote =>
    cases ran
    exact ⟨writes_word (by simp only [objectFieldAddress]; omega)
      (by simp only [objectFieldAddress, target] at room ⊢; omega), r, lifted wrote, rfl⟩
  · simp [lt, throw, throwThe, MonadExceptOf.throw] at ran

theorem writes_usizeSlot {a : Word32} {slot : Nat} {v : UInt32} :
    WritesCtor a (writeUSizeSlot · a slot v) := by
  intro hdr room
  refine ⟨fun m => m.writeUInt32 (a.value + headerBytes + target.semanticSlotBytes * slot) v,
    fun {s t} read ran => ?_⟩
  simp only [writeUSizeSlot, writeUSizeField, read, bind, Except.bind, pure, Except.pure] at ran
  by_cases lt : hdr.aux1.toNat ≤ slot ∧ slot < hdr.aux1.toNat + hdr.aux2.toNat
  · have lt' : slot - hdr.aux1.toNat < hdr.aux2.toNat := by omega
    have addSub : hdr.aux1.toNat + (slot - hdr.aux1.toNat) = slot := by omega
    simp only [lt.1, lt.2, lt', decide_true, Bool.and_self, ↓reduceIte, addSub] at ran
    split at ran
    · cases ran
    next r wrote =>
    cases ran
    exact ⟨writes_word (by omega) (by simp only [target] at room ⊢; omega), r, lifted wrote, rfl⟩
  · have no : (decide (hdr.aux1.toNat ≤ slot) && decide (slot < hdr.aux1.toNat + hdr.aux2.toNat)) = false := by
      by_cases h1 : hdr.aux1.toNat ≤ slot
      · have h2 : ¬ slot < hdr.aux1.toNat + hdr.aux2.toNat := by
          intro h2
          exact lt ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    simp [no, throw, throwThe, MonadExceptOf.throw] at ran

theorem writes_tag {a : Word32} {tag : Nat} : WritesCtor a (writeTag · a tag) := by
  intro hdr room
  refine ⟨fun m => { hdr with aux0 := UInt32.ofNat tag }.write m a, fun {s t} read ran => ?_⟩
  simp only [writeTag, read, uint32Field, bind, Except.bind, pure, Except.pure] at ran
  by_cases fits : tag < UInt32.size
  · simp only [fits, ↓reduceIte] at ran
    split at ran
    · cases ran
    next r wrote =>
    cases ran
    refine ⟨writes_words (Nat.le_refl _) ?_, r, lifted wrote, rfl⟩
    have : headerBytes = 32 := rfl
    simp only [Header.words, List.length_cons, List.length_nil]
    omega
  · simp [fits] at ran

theorem writes_scalar {a : Word32} {slot off n : Nat} {put : LinearMemory → Nat → Except MemoryError LinearMemory}
    (inside : ∀ {lo hi p}, lo ≤ p → p + n ≤ hi → Writes lo hi (put · p)) :
    WritesCtor a (fun s => do
      let header ← readConstructorHeader s a
      let address ← scalarFieldAddress a header slot off n
      let memory ← liftMemory (put s.memory address)
      return { s with memory }) := by
  intro hdr room
  refine ⟨fun m => put m (a.value + headerBytes + target.semanticSlotBytes * slot + off), fun {s t} read ran => ?_⟩
  simp only [read, bind, Except.bind, pure, Except.pure] at ran
  split at ran
  · cases ran
  next p at_ =>
  split at ran
  · cases ran
  next r wrote =>
  cases ran
  unfold scalarFieldAddress at at_
  by_cases eq : slot = hdr.aux1.toNat + hdr.aux2.toNat
  · by_cases fit : off + n ≤ hdr.aux3.toNat
    · simp only [eq, fit, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at at_
      subst eq
      subst at_
      exact ⟨inside (by omega) (by omega), r, lifted wrote, rfl⟩
    · simp [eq, fit, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at at_
  · simp [eq, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at at_

theorem writes_scalarField {a : Word32} {slot off : Nat} {c : ConcreteValue} {ty : ScalarType} :
    WritesCtor a (writeScalarField · a slot off c ty) := by
  unfold writeScalarField
  split
  · exact writes_scalar (n := 1) (put := fun m p => m.writeByte p _) writes_byte
  · exact writes_scalar (n := 2) (put := fun m p => m.writeUInt16 p _) writes_half
  · exact writes_scalar (n := 4) (put := fun m p => m.writeUInt32 p _) writes_word
  · exact writes_scalar (n := 8) (put := fun m p => m.writeUInt64 p _) writes_long
  · exact writes_scalar (n := 4) (put := fun m p => m.writeUInt32 p _) writes_word
  · exact writes_scalar (n := 8) (put := fun m p => m.writeUInt64 p _) writes_long
  · intro hdr _; exact ⟨fun _ => .error (.unknownObjectKind 0), fun _ ran => by cases ran⟩

theorem mutates_objectSet {i : Nat} {kind : Fir.Wasm.AbiKind} : Mutates start (.objectSet i kind) (objectSetFn i kind) := by
  rintro tables h am a u _ rel rel' free mirrors ⟨w, v, y, x, h', rfl, val, field, step⟩
  obtain ⟨s', ran, _⟩ := rel.oset val field step
  obtain ⟨u', ran', _⟩ := rel'.oset val field step
  refine ⟨[], s', u', ?_, ?_, mirrors.writeCtor rel rel' free val step writes_objectField ran ran'⟩
  · simp [objectSetFn, objectSetStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, ran, replaceHeap]
  · simp [objectSetFn, objectSetStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, ran', replaceHeap]

theorem mutates_usizeSet {slot : Nat} : Mutates start (.usizeSet slot) (usizeSetFn slot) := by
  rintro tables h am a u _ rel rel' free mirrors ⟨w, v, x, h', rfl, val, step⟩
  obtain ⟨s', ran, _⟩ := rel.uset val x step
  obtain ⟨u', ran', _⟩ := rel'.uset val x step
  refine ⟨[], s', u', ?_, ?_, mirrors.writeCtor rel rel' free val step writes_usizeSlot ran ran'⟩
  · simp [usizeSetFn, usizeSetStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, ran, replaceHeap]
  · simp [usizeSetFn, usizeSetStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, ran', replaceHeap]

theorem mutates_setTag {tag : Nat} (fits : tag < UInt32.size) : Mutates start (.setTag tag) (setTagFn tag) := by
  rintro tables h am a u _ rel rel' free mirrors ⟨w, v, h', rfl, val, step⟩
  obtain ⟨s', ran, _⟩ := rel.setTag val fits step
  obtain ⟨u', ran', _⟩ := rel'.setTag val fits step
  refine ⟨[], s', u', ?_, ?_, mirrors.writeCtor rel rel' free val step writes_tag ran ran'⟩
  · simp [setTagFn, setTagStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, ran, replaceHeap]
  · simp [setTagFn, setTagStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, ran', replaceHeap]

theorem scalarSet_invoke {a : Store Host} {w : Word32} {c : ConcreteValue} {x : Spec.ScalarValue .bits32} {slot off : Nat}
    {t : MemoryState} (scalar : SpecValueRel am c (.scalar x))
    (ran : writeScalarField a.host.runtime.heap w slot off c x.type = .ok t) :
    (scalarSetFn slot off (scalarKind x.type).abiKind).invoke a [objectArg w, physicalOfLane c.toLaneValue] =
      .Return [] (replaceHeap a t) := by
  cases scalar with
  | usize n => simp [writeScalarField, Spec.ScalarValue.type] at ran
  | _ =>
    simp only [writeScalarField, Spec.ScalarValue.type] at ran
    simp only [scalarSetFn, scalarSetStep, objectArg, clearFailure, Spec.ScalarValue.type, scalarKind, BoxedScalarKind.abiKind,
      ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt32_ofNat_value, ran, replaceHeap]

theorem mutates_scalarSet {slot off : Nat} {kind : Fir.Wasm.AbiKind} :
    Mutates start (.scalarSet slot off kind) (scalarSetFn slot off kind) := by
  rintro tables h am a u _ rel rel' free mirrors ⟨w, v, c, x, h', rfl, val, scalar, rfl, step⟩
  obtain ⟨s', ran, _⟩ := rel.sset val scalar step
  obtain ⟨u', ran', _⟩ := rel'.sset val scalar step
  exact ⟨[], s', u', scalarSet_invoke scalar ran, scalarSet_invoke (a := replaceHeap a u) scalar ran',
    mirrors.writeCtor rel rel' free val step writes_scalarField ran ran'⟩

/-! ## The linked operations -/

theorem SameAs.write {b₀ b : Store Unit} {a : Store Host} {t : MemoryState} {mem : Mem} (rel : SameAs b₀ a b)
    (memory : ResidentMemoryRel t mem) (tail : SameTail b.mem mem) : SameAs b₀ (replaceHeap a t) { b with mem := mem } := by
  obtain ⟨_, _, rfl, before⟩ := rel
  exact ⟨memory, mem, rfl, before.trans tail⟩

theorem operation_objectSet_linked {i ordinal index : Nat} {field : Fir.Wasm.AbiKind} {sm : Fir.Wasm.Module}
    {f' : Fir.Wasm.Function} {g' : Wasm.Function} (writing : Writing R ends start g) (closed : n.imports = [])
    (emitted : Emitted n) (function : Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.objectSet index field) = .ok f')
    (adapted : FirTalos.function sm f' = .ok g') (found : n.funcs[i]? = some g') (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.objectSet index field) (objectSetFn index field))) :
    Operation m n env R view full ends z k [.call i] :=
  operation_write mutates_objectSet writing imported host fun _ =>
    operation_objectSet (fun rel => rel.1) (fun rel _ => rel.write) (fun _ _ no => no) closed emitted function adapted found
      imported (withHost_at host)

theorem operation_usizeSet_linked {i ordinal index : Nat} {sm : Fir.Wasm.Module}
    {f' : Fir.Wasm.Function} {g' : Wasm.Function} (writing : Writing R ends start g) (closed : n.imports = [])
    (emitted : Emitted n) (function : Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.usizeSet index) = .ok f')
    (adapted : FirTalos.function sm f' = .ok g') (found : n.funcs[i]? = some g') (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.usizeSet index) (usizeSetFn index))) :
    Operation m n env R view full ends z k [.call i] :=
  operation_write mutates_usizeSet writing imported host fun _ =>
    operation_usizeSet (fun rel => rel.1) (fun rel _ => rel.write) (fun _ _ no => no) closed emitted function adapted found
      imported (withHost_at host)

theorem operation_scalarSet_linked {i ordinal width off : Nat} {field : Fir.Wasm.AbiKind} {sm : Fir.Wasm.Module}
    {f' : Fir.Wasm.Function} {g' : Wasm.Function} (writing : Writing R ends start g) (closed : n.imports = [])
    (emitted : Emitted n) (function : Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.scalarSet width off field) = .ok f')
    (adapted : FirTalos.function sm f' = .ok g') (found : n.funcs[i]? = some g') (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.scalarSet width off field) (scalarSetFn width off field))) :
    Operation m n env R view full ends z k [.call i] :=
  operation_write mutates_scalarSet writing imported host fun _ =>
    operation_scalarSet (fun rel => rel.1) (fun rel _ => rel.write) (fun _ _ no => no) closed emitted function adapted found
      imported (withHost_at host)

/-! ## The rule for writes and the zeros behind the pages -/

/-- What allocators and the panic report need besides `StoreView`: the frontier invariant of the hosted heap, zeros behind
the pages of the linked memory, and a private range that only `P` describes. -/
structure WithTail (start g : Nat) (P : (Nat → UInt8) → Prop) (a : Store Host) (b : Store Unit) : Prop where
  view : StoreView start g a b
  low : start ≤ a.host.runtime.heap.heapCursor
  above : ∀ r ∈ a.host.runtime.heap.released, start ≤ r.address.value
  frontier : a.host.runtime.heap.FrontierInvariant
  zero : ∀ x, b.mem.pages * wasmPageBytes ≤ x → b.mem.bytes x = 0
  private_ : P fun x => if heapBase ≤ x ∧ x < start then b.mem.bytes x else 0

/-- `Writing` holds together with these facts. With an earlier form of `replace`, a relation that had `zero` was empty
(FIR-BUG-wasm-none-write-rule-excludes-zero-tail). -/
theorem writing_withTail {P : (Nat → UInt8) → Prop} (base : heapBase ≤ start) : Writing (WithTail start g P) (fun _ => False) start g where
  store rel := rel.view
  clear rel := ⟨⟨rel.view.memory, rel.view.lists, rel.view.frontier⟩, rel.low, rel.above, rel.frontier, rel.zero, rel.private_⟩
  refusal _ no := no
  base := base
  replace {a b s' mem} rel quiet view := by
    obtain ⟨t, same, mirrors⟩ := view.memory
    refine ⟨view, ?_, fun r at_ => (quiet.released r at_).elim (rel.above r) id,
      quiet.frontier rel.frontier mirrors rel.low (fun r at_ => (view.lists.dead r at_).limit), fun x out => ?_, ?_⟩
    · show start ≤ s'.heapCursor
      rw [quiet.cursor]; exact rel.low
    · have out : b.mem.pages * wasmPageBytes ≤ x := by rw [← quiet.keeps.pages]; exact out
      by_cases low : heapBase ≤ x
      · exact (quiet.keeps.other x low (.inr out)).trans (rel.zero x out)
      · exfalso
        obtain ⟨u, sameU, mirrorsU⟩ := rel.view.memory
        have := mirrorsU.frontier.cursorInBounds
        rw [mirrorsU.cursor, sameU.size_eq] at this
        have := rel.low
        omega
    · have eq : (fun x => if heapBase ≤ x ∧ x < start then mem.bytes x else 0) =
          fun x => if heapBase ≤ x ∧ x < start then b.mem.bytes x else 0 := by
        funext x
        split
        · next i => exact quiet.keeps.other x i.1 (.inl i.2)
        · rfl
      show P (fun x => if heapBase ≤ x ∧ x < start then mem.bytes x else 0)
      rw [eq]; exact rel.private_

end FirTalos.Linking

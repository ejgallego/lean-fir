module

public import FirTalos.Binary.ReleaseCode
public import FirTalos.Binary.HeldBlocks
import all Fir.Wasm.Concrete.SpecHeapRC

/-!
# The recursive decrement does what the model does

`release_linked`: whenever a release of the source semantics succeeds, the
emitted `fir_dec_once` and the release of the hosted model both succeed, and the
two memories are again related, with every released block in the free lists. The
dead objects whose children are still being released stay as they are.

Two assumptions stay open here. `Installed` says what the surrounding functions
do. `ClosureCode` says that the code for closures releases the captured values in
order; it is about the descriptor table of the linked module.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open private exact_count from Fir.Wasm.Concrete.SpecHeapRC
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Wasm FirTalos.HostedSteps FirTalos.Concrete FirTalos.Resident.Reuse FirTalos.Concrete.ResidentRelease

/-! ## The branches of the code -/

section Code
variable {n : Wasm.Module} {Q : Assertion Unit} {b b₁ b₂ : Store Unit} {self release recycle : Nat} {closure : Program}
  {object check flags descriptor refCount kind marker count captured : UInt32}

theorem wp_recycleEnd {locals : Locals} (address : locals.get addressIndex = some (.i32 object)) (empty : locals.values = [])
    (last : TerminatesWith {} n recycle b₁ [.i32 object] fun final out => final = b₂ ∧ out = []) (done : Q (.Return b₂ [])) :
    wp n (recycleEnd recycle) Q b₁ locals {} := by
  simp only [recycleEnd, Wasm.wp_localGet_cons, address, empty]
  apply Wasm.wp_call_tw last
  rintro _ _ ⟨rfl, rfl⟩
  rw [Wasm.wp_ret_cons]
  exact done

theorem wp_slots {size : Nat} (small : size < UInt32.size) (runs : ReleaseChildrenRun {} n self object (List.range size) b b₁)
    (last : TerminatesWith {} n recycle b₁ [.i32 object] fun final out => final = b₂ ∧ out = []) (done : Q (.Return b₂ [])) :
    wp n (slotsProgram self recycle) Q b (ownedEntry object check flags descriptor refCount kind marker (UInt32.ofNat size) captured) {} := by
  have address (l : List Value) : ({ ownedEntry object check flags descriptor refCount kind marker (UInt32.ofNat size) captured with
      values := l } : Locals).get addressIndex = some (.i32 object) := rfl
  have base : UInt32.ofNat headerBytes + object = arrayReleaseCursor object 0 := by rw [arrayReleaseCursor_zero, UInt32.add_comm]
  have cursor (l : List Value) : ({ ownedEntry object check flags descriptor refCount kind marker (UInt32.ofNat size) captured with
      values := l } : Locals).set? arrayCursorIndex (.i32 (arrayReleaseCursor object 0)) =
      some { arrayReleaseLocals object check flags descriptor refCount kind marker (UInt32.ofNat size) captured
        (arrayReleaseCursor object 0) 0 with values := l } := rfl
  have index (l : List Value) : ({ arrayReleaseLocals object check flags descriptor refCount kind marker (UInt32.ofNat size) captured
      (arrayReleaseCursor object 0) 0 with values := l } : Locals).set? arrayIndex (.i32 0) =
      some { arrayReleaseLocals object check flags descriptor refCount kind marker (UInt32.ofNat size) captured
        (arrayReleaseCursor object 0) 0 with values := l } := rfl
  simp only [slotsProgram, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, address, Wasm.wp_const_cons, Wasm.wp_add_cons, base,
    Wasm.wp_localSet_cons, cursor, index]
  exact wp_arrayReleaseLoop_of_run small runs (wp_recycleEnd rfl rfl last done)

theorem wp_kind {k : UInt32} {yes no : Program}
    (next : wp n (if kind = k then yes else no) (TerminalPost Q) b
      (ownedEntry object check flags descriptor refCount kind marker count captured) {}) :
    wp n [.localGet kindIndex, .const k, .eq, .iff 0 0 yes no] Q b
      (ownedEntry object check flags descriptor refCount kind marker count captured) {} := by
  have get (l : List Value) : ({ ownedEntry object check flags descriptor refCount kind marker count captured with
      values := l } : Locals).get kindIndex = some (.i32 kind) := rfl
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  have same : (if (if kind = k then (1 : UInt32) else 0) ≠ 0 then yes else no) = if kind = k then yes else no := by
    by_cases h : kind = k <;> simp [h]
  rw [same]
  refine wp.conseq ?_ next
  intro c at_
  cases c <;> first | exact at_ | exact at_.elim

theorem wp_marker {yes no : Program}
    (next : wp n (if marker = Fir.Wasm.Emit.ResidentContainerLayout.arrayMarker then yes else no) (TerminalPost Q) b
      (ownedEntry object check flags descriptor refCount kind marker count captured) {}) :
    wp n [.localGet markerIndex, .const Fir.Wasm.Emit.ResidentContainerLayout.arrayMarker, .eq, .iff 0 0 yes no] Q b
      (ownedEntry object check flags descriptor refCount kind marker count captured) {} := by
  have get (l : List Value) : ({ ownedEntry object check flags descriptor refCount kind marker count captured with
      values := l } : Locals).get markerIndex = some (.i32 marker) := rfl
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  have same : (if (if marker = Fir.Wasm.Emit.ResidentContainerLayout.arrayMarker then (1 : UInt32) else 0) ≠ 0 then yes else no) =
      if marker = Fir.Wasm.Emit.ResidentContainerLayout.arrayMarker then yes else no := by
    by_cases h : marker = Fir.Wasm.Emit.ResidentContainerLayout.arrayMarker <;> simp [h]
  rw [same]
  refine wp.conseq ?_ next
  intro c at_
  cases c <;> first | exact at_ | exact at_.elim

theorem no_children {stride : Nat} (runs : ReleaseChildrenRunAt stride {} n self object [] b b₁) : b = b₁ := by
  cases runs; rfl

end Code

/-! ## The children in memory -/

/-- The words behind the header, `stride` bytes apart. -/
def Kids (stride w bytes : Nat) (mem : Mem) (words : List Word32) : Prop :=
  ∀ (i : Nat) x, words[i]? = some x → headerBytes + stride * i + 4 ≤ bytes ∧
    mem.read32 (UInt32.ofNat (w + (headerBytes + stride * i))) = UInt32.ofNat x.value

theorem word_unique {am : AddrMap} {x y : Word32} {v : Spec.Value .bits32} (one : SpecObjectRel am x v) (two : SpecObjectRel am y v) :
    x = y := by
  cases one <;> cases two
  · rfl
  · next one _ _ two => exact Option.some.inj (one.symm.trans two)
  · rfl

theorem readWord_read32 {u : MemoryState} {mem : Mem} (same : ResidentMemoryRel u mem) {n : Nat} {x : Word32}
    (inside : n + 3 < u.memory.size) (read : u.memory.readWord32 n = .ok x) : mem.read32 (UInt32.ofNat n) = UInt32.ofNat x.value := by
  unfold LinearMemory.readWord32 at read
  rw [same.readUInt32_eq_read32 inside] at read
  simp only [bind, Except.bind] at read
  split at read
  · next word is =>
    cases read
    unfold Word32.ofNat? at is
    split at is <;> cases is
    simp
  · cases read

/-- The distance between two children. -/
def strideOf : ObjectKind → Nat
  | .closure => captureSlotBytes
  | _ => objectSlotBytes

/-- What the released object has behind its header, for each kind. -/
theorem kids_of {tables : ClosureTables} {u : MemoryState} {am : AddrMap} {w : Word32} {hdr : Header} {c : Spec.HeapCell .bits32}
    {mem : Mem} (same : ResidentMemoryRel u mem) (obj : ObjectRel tables u am w hdr c) (read : u.readLiveHeader w = .ok hdr)
    (limit : w.value + hdr.allocationBytes.toNat ≤ u.memory.size) {words : List Word32}
    (len : words.length = c.object.fields.size)
    (each : (∀ (i : Nat) x v, words[i]? = some x → c.object.fields[i]? = some v → SpecObjectRel am x v) ∨
      ∃ f arity xs, c.object = .closure f arity xs)
    (slots : ∀ f arity xs, c.object = .closure f arity xs → ∀ kinds : Array Fir.Wasm.AbiKind, (∀ k ∈ kinds.toList, k.isObjectField = true) →
      hdr.kind = .closure → tables.descriptors.lookup? hdr.aux3 = some kinds → kinds.size = hdr.aux2.toNat →
      ∀ (i : Nat) k x, kinds[i]? = some k → words[i]? = some x →
        u.memory.readClosureCapture (closureCaptureAddress w.value i) k = .ok (.word32 x)) :
    Kids (strideOf hdr.kind) w.value hdr.allocationBytes.toNat mem words := by
  intro i x at_
  have lt : i < c.object.fields.size := by rw [← len]; exact (List.getElem?_eq_some_iff.mp at_).1
  have four : target.semanticSlotBytes = 4 := rfl
  have four' : objectSlotBytes = 4 := rfl
  have eight : captureSlotBytes = 8 := rfl
  have size : headerBytes = 32 := rfl
  cases e : c.object <;> simp only [ObjectRel, e] at obj <;> simp only [e, Spec.HeapObject.fields] at lt
  case ctor o =>
    obtain ⟨r, get, kind, room, _, _, count, _⟩ := obj.header
    rw [read] at get; cases get
    have val := each.resolve_right (by simp [e]) i x _ at_ (by rw [e]; exact Array.getElem?_eq_getElem lt)
    obtain ⟨y, load, val'⟩ := obj.objectFields i _ (Array.getElem?_eq_getElem lt)
    cases word_unique val val'
    rw [kind]
    change _ + objectSlotBytes * i + 4 ≤ _ ∧ mem.read32 (UInt32.ofNat (_ + (_ + objectSlotBytes * i))) = _
    have room' : headerBytes + 4 * i + 4 ≤ hdr.allocationBytes.toNat := by
      refine Nat.le_trans ?_ room
      have lt' : i < o.objectFields.size := by simpa only [e, Spec.HeapObject.fields] using lt
      unfold specCtorAllocationBytes
      refine Nat.le_trans ?_ (align8_ge _)
      rw [four]
      omega
    refine ⟨by rw [four']; omega, ?_⟩
    have word := readObjectField_word_of_eq_ok read kind (by rw [count]; exact lt) load
    rw [four', ← Nat.add_assoc]
    exact readWord_read32 same (by omega) word
  case closure f arity xs =>
    obtain ⟨kind, _, _, count, room, kinds, found, _, sizes, fields⟩ := obj
    have owned : ∀ k ∈ kinds.toList, k.isObjectField = true := fun k mem => by
      obtain ⟨j, bound, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
      exact (fields j _ _ (Array.getElem?_eq_getElem bound) (Array.getElem?_eq_getElem (by omega))).1
    have lt' : i < xs.size := by simpa only [e, Spec.HeapObject.fields] using lt
    rw [kind]
    change _ + captureSlotBytes * i + 4 ≤ _ ∧ mem.read32 (UInt32.ofNat (_ + (_ + captureSlotBytes * i))) = _
    refine ⟨by rw [eight]; omega, ?_⟩
    have isObj := (fields i kinds[i] _ (Array.getElem?_eq_getElem (by omega)) (Array.getElem?_eq_getElem lt)).1
    have load := slots f arity xs e kinds owned kind found (sizes.trans count.symm) i kinds[i] x (Array.getElem?_eq_getElem (by omega)) at_
    have lane : kinds[i].valueType = .i32 := by
      cases k : kinds[i] <;> rw [k] at isObj <;> first | rfl | cases isObj
    unfold LinearMemory.readClosureCapture at load
    simp only [lane, bind, Except.bind] at load
    split at load
    · cases load
    next y' word =>
    have : y' = x := by
      split at load
      · cases load
      · split at load <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at load
        exact load
    subst this
    rw [eight, ← Nat.add_assoc]
    exact readWord_read32 same (by omega) word
  case array xs =>
    obtain ⟨kind, _, count, room, _, total, places⟩ := obj
    rw [kind]
    change _ + objectSlotBytes * i + 4 ≤ _ ∧ mem.read32 (UInt32.ofNat (_ + (_ + objectSlotBytes * i))) = _
    have val := each.resolve_right (by simp [e]) i x _ at_ (by rw [e]; exact Array.getElem?_eq_getElem lt)
    obtain ⟨y, word, val'⟩ := places i _ (Array.getElem?_eq_getElem lt)
    cases word_unique val val'
    have room' : headerBytes + 4 * i + 4 ≤ hdr.allocationBytes.toNat := by
      rw [total]
      have lt' : i < xs.size := by simpa only [e, Spec.HeapObject.fields] using lt
      unfold residentArrayAllocationBytes
      refine Nat.le_trans ?_ (align8_ge _)
      rw [four]
      omega
    refine ⟨by rw [four']; omega, ?_⟩
    rw [four', ← Nat.add_assoc]
    exact readWord_read32 same (by omega) word
  all_goals simp at lt

/-! ## The recursion -/

/-- What the emitted functions around the recursion do. -/
structure Installed (n : Wasm.Module) (own release recycle g : Nat) (closure : Program) : Prop where
  enter : ∀ {b b' : Store Unit} {w check : UInt32}, (∀ Q : Assertion Unit, Q (.Return b' []) →
      wp n (decrementProgram own release recycle closure) Q b (decrementEntry w check) {}) →
    TerminatesWith {} n own b [.i32 check, .i32 w] fun final out => final = b' ∧ out = []
  header : ∀ {b : Store Unit} {w : UInt32}, w.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes →
    TerminatesWith {} n release b [.i32 w] fun final out => final = { b with mem := releaseHeaderMemory b.mem w } ∧ out = []
  recycler : ∀ {b : Store Unit} {frontier : Nat} {blocks : ReleasedBlockIndex} {w : Word32} {hdr : Header}, AtFrontier b g frontier →
    FreeLists b.mem frontier blocks → DeadBlock b.mem frontier ⟨w, hdr.allocationBytes.toNat⟩ →
    (∀ x ∈ blocks, Apart ⟨w, hdr.allocationBytes.toNat⟩ x) →
    TerminatesWith {} n recycle b [.i32 (UInt32.ofNat w.value)]
      fun final out => final = { b with mem := recycled b.mem ⟨w, hdr.allocationBytes.toNat⟩ } ∧ out = []

/-- The code for closures releases the captured values in order and then the block. -/
def ClosureCode (descriptors : ClosureDescriptorTable) (n : Wasm.Module) (self recycle : Nat) (closure : Program) : Prop :=
  ∀ {Q : Assertion Unit} {b b₁ b₂ : Store Unit} {object check flags descriptor refCount kind marker count captured : UInt32}
    {kinds : Array Fir.Wasm.AbiKind}, descriptors.lookup? descriptor = some kinds → captured.toNat = kinds.size →
    (∀ k ∈ kinds, k.isObjectField = true) →
    ReleaseChildrenRunAt captureSlotBytes {} n self object (List.range kinds.size) b b₁ →
    TerminatesWith {} n recycle b₁ [.i32 object] (fun final out => final = b₂ ∧ out = []) → Q (.Return b₂ []) →
    wp n closure Q b (ownedEntry object check flags descriptor refCount kind marker count captured) {}

/-- The relation during a release. The blocks of `held` are dead and in no list. -/
structure Releasing (start g : Nat) (tables : ClosureTables) (am : AddrMap) (a : Store Host) (held : ReleasedBlockIndex)
    (h : Spec.Heap .bits32) (r : MemoryState × ReleasedBlockIndex) (b : Store Unit) : Prop where
  rel : HeapRel tables h r.1 am
  free : Free (held ++ r.2) h r.1 am
  view : StoreView start g (setHeap a r.1 r.2) b

variable {start g : Nat} {tables : ClosureTables} {am : AddrMap} {a : Store Host} {held : ReleasedBlockIndex}

/-- The word of a check in the linked module. -/
def checkWord (check : Bool) : UInt32 := if check then 1 else 0

/-- The hosted side allocates nothing, and every new free block was an object of the program. -/
structure Near (start : Nat) (r r' : MemoryState × ReleasedBlockIndex) : Prop where
  cursor : r'.1.heapCursor = r.1.heapCursor
  size : r'.1.memory.size = r.1.memory.size
  blocks : ∀ x ∈ r'.2, x ∈ r.2 ∨ start ≤ x.address.value

theorem Near.refl {r : MemoryState × ReleasedBlockIndex} : Near start r r := ⟨rfl, rfl, fun _ => .inl⟩

theorem Near.trans {r r' r'' : MemoryState × ReleasedBlockIndex} (one : Near start r r') (two : Near start r' r'') : Near start r r'' :=
  ⟨two.cursor.trans one.cursor, two.size.trans one.size, fun x mem => (two.blocks x mem).elim (one.blocks x) .inr⟩

/-- One release on both sides. -/
def Released (start g : Nat) (tables : ClosureTables) (am : AddrMap) (a : Store Host) (n : Wasm.Module) (self fuel : Nat)
    (held : ReleasedBlockIndex) (h h' : Spec.Heap .bits32) (r : MemoryState × ReleasedBlockIndex) (b : Store Unit) (w : Word32)
    (check : Bool) : Prop :=
  ∃ r' mem', releaseFuel tables.descriptors fuel r w check = .ok r' ∧ Near start r r' ∧ liveCount h' ≤ liveCount h ∧
    Releasing start g tables am a held h' r' { b with mem := mem' } ∧ Keeps start held b.mem mem' ∧
    TerminatesWith {} n self b [.i32 (checkWord check), .i32 (UInt32.ofNat w.value)]
      fun final out => final = { b with mem := mem' } ∧ out = []

/-- The children, one after the other. Their words stay in the block of the object, which is held. -/
theorem release_children {n : Wasm.Module} {self depth fuel stride : Nat} {w : Word32} {bytes : Nat} (mine : ⟨w, bytes⟩ ∈ held)
    (step : ∀ {h h' r b x v}, Releasing start g tables am a held h r b → SpecObjectRel am x v → liveCount h ≤ fuel →
      Spec.releaseAt depth h v = .ok h' → Released start g tables am a n self fuel held h h' r b x true) :
    ∀ (words : List Word32) (vs : List (Spec.Value .bits32)) (first : Nat) (h h' : Spec.Heap .bits32)
      (r : MemoryState × ReleasedBlockIndex) (b : Store Unit), words.length = vs.length →
      (∀ (i : Nat) x v, words[i]? = some x → vs[i]? = some v → SpecObjectRel am x v) →
      (∀ (i : Nat) x, words[i]? = some x → headerBytes + stride * (first + i) + 4 ≤ bytes ∧
        b.mem.read32 (UInt32.ofNat (w.value + (headerBytes + stride * (first + i)))) = UInt32.ofNat x.value) →
      Releasing start g tables am a held h r b → liveCount h ≤ fuel → vs.foldlM (Spec.releaseAt depth) h = .ok h' →
      ∃ r' mem', words.foldlM (fun r child => releaseFuel tables.descriptors fuel r child true) r = .ok r' ∧
        Near start r r' ∧ liveCount h' ≤ liveCount h ∧ Releasing start g tables am a held h' r' { b with mem := mem' } ∧
        Keeps start held b.mem mem' ∧
        ReleaseChildrenRunAt stride {} n self (UInt32.ofNat w.value) (List.range' first words.length) b { b with mem := mem' }
  | [], [], first, h, h', r, b, _, _, _, state, _, fold => by
    cases fold; exact ⟨r, b.mem, rfl, .refl, Nat.le_refl _, state, .refl, .nil _⟩
  | x :: words, v :: vs, first, h, h', r, b, len, pair, kids, state, enough, fold => by
    simp only [List.foldlM_cons, bind, Except.bind] at fold ⊢
    cases one : Spec.releaseAt depth h v with
    | error => rw [one] at fold; cases fold
    | ok mid =>
      rw [one] at fold
      obtain ⟨r₁, mem₁, ok, cursor, count, state₁, keeps, run⟩ := step state (pair 0 x v rfl rfl) enough one
      have fits := state.free.blocks.fits _ (List.mem_append_left _ mine)
      obtain ⟨u, same, mirrors⟩ := state.view.memory
      have inside : w.value + bytes ≤ b.mem.pages * wasmPageBytes := by
        have := mirrors.frontier.cursorInBounds
        rw [mirrors.cursor, same.size_eq] at this
        exact Nat.le_trans fits.2.1 this
      have most : b.mem.pages * wasmPageBytes ≤ UInt32.size := by rw [← same.size_eq]; exact same.size_le
      obtain ⟨r₂, mem₂, ok', cursor', count', state₂, keeps', runs⟩ := release_children mine step words vs (first + 1) mid h' r₁
        { b with mem := mem₁ } (Nat.succ.inj len) (fun i x v hx hv => pair (i + 1) x v hx hv) (fun i x hx => by
          obtain ⟨room, read⟩ := kids (i + 1) x hx
          rw [show first + (i + 1) = first + 1 + i by omega] at room read
          have : headerBytes = 32 := rfl
          exact ⟨room, (keeps.read mine (by omega) (by dsimp only; omega) (by dsimp only; omega)).trans read⟩)
        state₁ (Nat.le_trans count enough) fold
      obtain ⟨room, read⟩ := kids 0 x rfl
      simp only [Nat.add_zero] at room read
      have word : (UInt32.ofNat w.value).toNat = w.value := UInt32.toNat_ofNat_of_lt' (by omega)
      have off : (UInt32.ofNat (headerBytes + stride * first)).toNat = headerBytes + stride * first :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      rw [ok]
      exact ⟨r₂, mem₂, ok', cursor.trans cursor', Nat.le_trans count' count, state₂, keeps.trans keeps',
        .cons (by rw [word, off]; omega) most (by rw [← UInt32.ofNat_add]; exact read) run runs⟩

theorem Releasing.free_list {h : Spec.Heap .bits32} {r : MemoryState × ReleasedBlockIndex} {b : Store Unit}
    (state : Releasing start g tables am a held h r b) : Free r.2 h r.1 am :=
  ⟨state.free.blocks.sub (List.sublist_append_right _ _), state.free.headers, state.free.numbers⟩

/-- Nothing happens on either side. -/
theorem Released.same {n : Wasm.Module} {self fuel : Nat} {h : Spec.Heap .bits32} {r : MemoryState × ReleasedBlockIndex} {b : Store Unit}
    {w : Word32} {check : Bool} (state : Releasing start g tables am a held h r b)
    (ok : releaseFuel tables.descriptors fuel r w check = .ok r)
    (run : TerminatesWith {} n self b [.i32 (checkWord check), .i32 (UInt32.ofNat w.value)] fun final out => final = b ∧ out = []) :
    Released start g tables am a n self fuel held h h r b w check :=
  ⟨r, b.mem, ok, .refl, Nat.le_refl _, state, .refl, run⟩

theorem at_field {mem : Mem} {w : UInt32} {hdr : Header} (at_ : ResidentArrayReads.HeaderAt mem w hdr) {i : Nat} {x : UInt32}
    (word : hdr.words[i]? = some x) :
    ¬(w.toNat + (UInt32.ofNat (4 * i)).toNat + 4 > mem.pages * wasmPageBytes) ∧ mem.read32 (w + UInt32.ofNat (4 * i)) = x := by
  have lt : i < 8 := by simpa [Header.words] using (List.getElem?_eq_some_iff.mp word).1
  have small : (UInt32.ofNat (4 * i)).toNat = 4 * i := UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
  have bound := at_.bound
  have : headerBytes = 32 := rfl
  exact ⟨by rw [small]; omega, at_.word i x word⟩

theorem writeLiveHeader_withReleased {s t : MemoryState} {w : Word32} {hdr : Header} (ok : writeLiveHeader s w hdr = .ok t)
    (list : ReleasedBlockIndex) : writeLiveHeader { s with released := list } w hdr = .ok { t with released := list } := by
  simp only [writeLiveHeader, bind, Except.bind, pure, Except.pure] at ok ⊢
  split at ok
  · cases ok
  next m eq => cases ok; rfl

/-- The emitted recursive decrement does what the model does, with every block back in the free lists. -/
theorem release_linked {n : Wasm.Module} {self release recycle : Nat} {closure : Program}
    (installed : Installed n self release recycle g closure) (code : ClosureCode tables.descriptors n self recycle closure)
    (base : heapBase ≤ start) (depth : Nat) :
    ∀ {fuel : Nat} {held : ReleasedBlockIndex} {h h' : Spec.Heap .bits32} {r : MemoryState × ReleasedBlockIndex} {b : Store Unit}
      {w : Word32} {v : Spec.Value .bits32} {check : Bool}, (∀ x ∈ held, heapBase ≤ x.address.value) →
      Releasing start g tables am a held h r b → SpecObjectRel am w v → liveCount h ≤ fuel →
      ((v = .erased ∨ ∃ p b, v = .object (.tagged p b)) → check = true) → Spec.releaseAt depth h v = .ok h' →
      Released start g tables am a n self fuel held h h' r b w check := by
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
  intro fuel held h h' r b w v check low state val enough checks step
  cases val with
  | erased =>
    have chk := checks (.inl rfl)
    simp [Spec.releaseAt] at step
    subst h' chk
    refine .same state ?_ (installed.enter fun Q done => ?_)
    · cases fuel <;> (simp only [releaseFuel, decrementReferenceOnceFuel, Word32.classify_zero]; rfl)
    · exact wp_decrementOnceProgram_sentinel (by rw [ite_eq_left (by decide)]; exact done)
  | tagged p small =>
    have chk := checks (.inr ⟨p, small, rfl⟩)
    simp [Spec.releaseAt] at step
    subst h' chk
    refine .same state ?_ (installed.enter fun Q done => ?_)
    · cases fuel <;> (simp only [releaseFuel, decrementReferenceOnceFuel, classify_encodeImmediate_bits32]; rfl)
    · refine wp_decrementOnceProgram_tagged ?_ (by rw [ite_eq_left (by decide)]; exact done)
      have odd : (Word32.encodeImmediate p small).value % 2 = 1 := by simp [Word32.encodeImmediate]
      intro zero
      have := congrArg UInt32.toNat zero
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using (Word32.encodeImmediate p small).isLt), Nat.and_comm] at this
      have mask : (Word32.encodeImmediate p small).value &&& (1 : UInt32).toNat = _ := Nat.and_two_pow_sub_one_eq_mod _ 1
      rw [mask] at this
      simp at this
      omega
  | heap l _ map class_ =>
  cases depth with
  | zero => simp [Spec.releaseAt] at step
  | succ depth =>
  rw [Spec.releaseAt] at step
  cases live : Spec.live h l with
  | error => simp [live, bind, Except.bind] at step
  | ok cell =>
  obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
  obtain ⟨head, read, limit, ⟨pers, frozen, rc⟩, obj⟩ := state.rel.at_live atCell alive map
  have drop : liveCount (h.setIfInBounds l {cell with live := false, rc := 0}) + 1 = liveCount h := liveCount_markDead atCell alive
  cases fuel with
  | zero => omega
  | succ fuel =>
  -- the header in the linked memory
  have relA := state.rel.withReleased r.2
  have freeA := state.free_list.withReleased r.2
  obtain ⟨u, same, mirrors⟩ := state.view.memory
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ w head read
  have readU := mirrors.sameHeader freeA.blocks atCell alive map read
  have factsU := MemoryState.PrefixExtension.readLiveHeader_facts _ w head readU
  have exact_ := mirrors.exactWords freeA (.inr ⟨l, cell, atCell, alive, map⟩) relA readU
  have least : headerBytes ≤ head.allocationBytes.toNat := facts.2.2.2.1
  have insideS : w.value + headerBytes ≤ r.1.memory.size := Nat.le_trans (Nat.add_le_add_left least _) facts.2.2.2.2.2
  have insideU : w.value + head.allocationBytes.toNat ≤ u.memory.size := factsU.2.2.2.2.2
  have at_ := ResidentArrayReads.headerAt same exact_ (by omega)
  have shape : w.value ≠ 0 ∧ w.value % 2 ≠ 1 ∧ w.value % 8 = 0 := by
    unfold Word32.classify at class_
    split at class_ <;> try cases class_
    split at class_ <;> try cases class_
    split at class_
    case isFalse => cases class_
    exact ⟨by assumption, by assumption, by assumption⟩
  have word : (UInt32.ofNat w.value).toNat = w.value := UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)
  have even : (1 : UInt32) &&& UInt32.ofNat w.value = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.and_comm, UInt32.toNat_and, word]
    exact (Nat.and_two_pow_sub_one_eq_mod w.value 1).trans (by simp; omega)
  have aligned : UInt32.ofNat (target.heapAlignment - 1) &&& UInt32.ofNat w.value = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.and_comm, UInt32.toNat_and, word]
    exact (Nat.and_two_pow_sub_one_eq_mod w.value 3).trans shape.2.2
  have nonzero : UInt32.ofNat w.value ≠ 0 := by intro zero; exact shape.1 (by rw [← word, zero]; rfl)
  have isLive : liveFlag &&& head.flags = liveFlag := by
    unfold Header.flags; rw [facts.2.2.1]; cases head.persistent <;> decide
  have kindAt := at_field at_ (i := 0) rfl
  have flagsAt := at_field at_ (i := 1) rfl
  have countAt := at_field at_ (i := 2) rfl
  have aux0At := at_field at_ (i := 4) rfl
  have aux1At := at_field at_ (i := 5) rfl
  have aux2At := at_field at_ (i := 6) rfl
  have aux3At := at_field at_ (i := 7) rfl
  have apart : ∀ x ∈ held, Apart ⟨w, head.allocationBytes.toNat⟩ x := fun x mem =>
    (state.free.blocks.live x (List.mem_append_left _ mem) l cell w head atCell alive map read).symm
  simp only [live, bind, Except.bind] at step
  by_cases keep : cell.persistent || cell.frozen
  · simp only [keep, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
    subst h'
    refine .same state ?_ (installed.enter fun Q done => ?_)
    · rw [releaseFuel]
      simp [class_, read, obj.not_promoted read, decrementReferenceOnceFuel, liftMemory, bind, Except.bind,
        pers, frozen, keep, pure, Except.pure, Except.map]
    · cases p : head.persistent with
      | true =>
        have isPers : head.flags &&& persistentFlag = persistentFlag := by
          unfold Header.flags; rw [facts.2.2.1, p]; decide
        refine wp_decrementOnceProgram_persistent even nonzero aligned flagsAt.1 flagsAt.2 isLive aux3At.1 aux3At.2 isPers
          kindAt.1 kindAt.2 aux0At.1 aux0At.2 ?_ done
        have no := obj.not_promoted read
        by_cases natural : head.kind.code = ObjectKind.natural.code
        · right
          intro marker
          have kind : head.kind = .natural := by
            cases k : head.kind <;> rw [k] at natural
            all_goals exact absurd natural (by decide)
          rw [Header.isPromotedTag, kind, p, marker] at no
          exact absurd no (by decide)
        · exact .inl natural
      | false =>
        have isFrozen : head.isFrozen = true := by
          rw [← pers, p, Bool.false_or, ← frozen] at keep
          exact keep
        exact wp_decrementOnceProgram_frozen even nonzero aligned flagsAt.1 flagsAt.2 isLive aux3At.1 aux3At.2
          (by unfold Header.flags; rw [facts.2.2.1, p]; decide) countAt.1 countAt.2
          (by rw [UInt32.lt_iff_toNat_lt]; exact (Header.isFrozen_iff head).mp isFrozen) done
  rw [ite_eq_right keep] at step
  have flags := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr keep)
  rcases rc with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, pos, max, eq⟩
  · rw [flags.1] at p; contradiction
  · rw [flags.2] at f; contradiction
  have ordinary : head.flags &&& persistentFlag ≠ persistentFlag := by
    unfold Header.flags; rw [facts.2.2.1, pers.trans flags.1]; decide
  have oneWord : (1 : UInt32).toNat = 1 := rfl
  simp only [Spec.ensure, show cell.rc > 0 from pos, decide_true, ↓reduceIte] at step
  by_cases many : 1 < cell.rc
  · simp only [many, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
    subst h'
    have more : (head.refCount != 1) = true := by
      rw [bne_iff_ne]; intro one; rw [one] at eq; omega
    have zero : (head.refCount == 0) = false := by
      apply beq_eq_false_iff_ne.mpr; intro zero; rw [zero] at eq
      have : (0 : UInt32).toNat = 0 := rfl
      omega
    obtain ⟨t, ok, cursor, result, inv⟩ := state.rel.update_with (I := fun h s => Free (held ++ r.2) h s am) Free.stable state.free
      atCell alive map read (next := {cell with rc := cell.rc - 1}) (new := {head with refCount := UInt32.ofNat (cell.rc - 1)}) (fun _ =>
        ⟨rfl, rfl, exact_count (pers.trans flags.1) flags.1 flags.2 (by omega) (by omega)⟩)
      fun _ p => Bool.noConfusion ((pers.trans flags.1).symm.trans p)
    obtain ⟨view, keeps⟩ := state.view.lower (held := held) relA freeA base atCell alive map read (writeLiveHeader_withReleased ok r.2) apart
    have less : head.refCount - 1 = UInt32.ofNat (cell.rc - 1) := by
      have big : cell.rc < UInt32.size := by rw [← eq]; exact head.refCount.toNat_lt
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega), eq, UInt32.toNat_ofNat_of_lt' (by omega), oneWord]
    refine ⟨(t, r.2), _, ?_, ⟨cursor, writeLiveHeader_size ok insideS, fun _ => .inl⟩, Nat.le_of_eq (liveCount_update_live atCell rfl), ⟨result, inv, view⟩, keeps,
      installed.enter fun Q done => ?_⟩
    · rw [releaseFuel]
      rw [pers] at ok
      simp only [class_, read, obj.not_promoted read, Bool.false_or, more, Bool.or_true, ↓reduceIte, decrementReferenceOnceFuel, liftMemory, bind,
        Except.bind, Bool.false_eq_true, pers, frozen, keep, zero, eq, many, ok]
      rfl
    · refine wp_decrementOnceProgram_aboveOne even nonzero aligned flagsAt.1 flagsAt.2 isLive aux3At.1 aux3At.2 ordinary
        countAt.1 countAt.2 (by intro z; rw [z] at zero; cases zero) (by rw [UInt32.lt_iff_toNat_lt]; omega)
        (by rw [UInt32.lt_iff_toNat_lt, eq]; exact Nat.not_lt.mpr max) ?_
      rw [less]
      exact done
  · have oneNat : head.refCount.toNat = 1 := by omega
    have one : head.refCount = 1 := UInt32.toNat_inj.mp oneNat
    have fold : cell.object.fields.toList.foldlM (Spec.releaseAt depth) (h.setIfInBounds l {cell with live := false, rc := 0}) = .ok h' := by
      simpa [many, Array.foldlM_toList] using step
    obtain ⟨words, stored, owned, len, children, stands, whole⟩ := obj.owned read
    obtain ⟨mid, marked, cursor, related, headers, numbers⟩ := state.rel.update_with
      (CountStable.and (CanonicalFrom.stable (low := 0)) Numbers.stable)
      ⟨state.free.headers, state.free.numbers⟩ atCell alive map read (next := {cell with live := false, rc := 0}) (new := head.forRelease)
      (fun impossible => by cases impossible) (fun impossible => by cases impossible)
    have blocks : Blocks ((held ++ [⟨w, head.allocationBytes.toNat⟩]) ++ r.2) (h.setIfInBounds l {cell with live := false, rc := 0}) mid am :=
      (state.free.blocks.dead state.rel atCell alive map read rfl marked).perm (by simpa using List.perm_middle.symm)
    obtain ⟨view, dead⟩ := state.view.markDead relA freeA base atCell alive map read (writeLiveHeader_withReleased marked r.2)
    have low' : ∀ x ∈ held ++ [⟨w, head.allocationBytes.toNat⟩], heapBase ≤ x.address.value := fun x mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact low x mem
      · rw [List.mem_singleton.mp mem]; exact dead.base
    have mine : (⟨w, head.allocationBytes.toNat⟩ : ReleasedBlock) ∈ held ++ [⟨w, head.allocationBytes.toNat⟩] := by simp
    have fitsWord : w.value + head.allocationBytes.toNat < UInt32.size := by
      have := state.view.lists.fits
      exact Nat.lt_of_le_of_lt limit this
    have small : headerBytes = 32 := rfl
    obtain ⟨_, readU', _, _, objU⟩ := (mirrors.heapRel relA freeA.blocks).at_live atCell alive map
    cases readU.symm.trans readU'
    have kids := kids_of same objU readU insideU len
      (whole.imp_left fun whole i x v hx hv => children i x v hx (by rw [whole]; simpa using hv))
      (fun f arity xs e kinds objects kind found size i k x hk hx => by
        rw [readOwnedReferences, kind] at owned
        simp only [found, size, beq_self_eq_true, ↓reduceIte] at owned
        have slot := closure_word_read objects owned (by simpa using hk) hx
        rw [Nat.zero_add] at slot
        rw [LinearMemory.readClosureCapture_of_byteFrame r.1.memory u.memory _ k, slot]
        intro off lt
        have bound := (List.getElem?_eq_some_iff.mp hx).1
        have inside : closureCaptureAddress w.value i + 8 ≤ w.value + head.allocationBytes.toNat := by
          simp only [ObjectRel, e] at obj
          obtain ⟨_, _, _, _, room, _⟩ := obj
          rw [len, e] at bound
          have bound : i < xs.size := bound
          simp only [closureCaptureAddress, captureSlotBytes_eq] at room ⊢
          omega
        have low : w.value ≤ closureCaptureAddress w.value i := by unfold closureCaptureAddress; omega
        have within : closureCaptureAddress w.value i + off < r.1.memory.size :=
          Nat.lt_of_lt_of_le (m := w.value + head.allocationBytes.toNat) (by omega) facts.2.2.2.2.2
        exact readByte_of_get (mirrors.bytes _ (mirrors.own freeA.blocks atCell alive map read (by omega) (by omega))
          within) within)
    obtain ⟨r₁, mem₁, ok, cursor₁, count, state₁, keeps, runs⟩ := release_children (n := n) (self := self) (depth := depth) (fuel := fuel)
      (stride := strideOf head.kind) mine
      (fun state val enough step => ih depth (Nat.lt_succ_self depth) low' state val enough (fun _ => rfl) step)
      words stored 0 _ h' (mid, r.2) { b with mem := releaseHeaderMemory b.mem (UInt32.ofNat w.value) }
      (by simpa using len.trans stands.length_eq.symm) children (fun i x hx => by
        obtain ⟨room, load⟩ := kids i x hx
        rw [Nat.zero_add]
        refine ⟨room, (read32_congr (by omega) fun k first last => releaseHeader_bytes (by omega) (.inr (by omega))).trans load⟩)
      ⟨related, ⟨blocks, headers, numbers⟩, view⟩ (by omega) (foldlM_stored (releaseAt_idle depth) stands fold)
    have cursors : r₁.1.heapCursor = r.1.heapCursor := cursor₁.cursor.trans cursor
    have dead₁ := keeps.dead mine dead state.view.lists.fits
    have away : ∀ x ∈ r₁.2, Apart ⟨w, head.allocationBytes.toNat⟩ x := fun x mem =>
      (List.pairwise_append.mp state₁.free.blocks.apart).2.2 _ mine x mem
    have dead₂ : DeadBlock mem₁ r₁.1.heapCursor ⟨w, head.allocationBytes.toNat⟩ := by rw [cursors]; exact dead₁
    have view₂ := state₁.view.push (w := w) (hdr := head) dead₂ base away
    obtain ⟨u₁, same₁, mirrors₁⟩ := state₁.view.memory
    have frontier : AtFrontier { b with mem := mem₁ } g r₁.1.heapCursor :=
      ⟨state₁.view.frontier, by have := dead₂.base; have := dead₂.limit; dsimp only at *; omega, by
        have := mirrors₁.frontier.cursorAligned
        rwa [mirrors₁.cursor] at this, by
        have := mirrors₁.frontier.cursorInBounds
        rwa [mirrors₁.cursor, same₁.size_eq] at this, by
        have one := same₁.size_eq; have two := same₁.size_le
        unfold wasmPageBytes at one; unfold UInt32.size at two
        dsimp only at *; omega⟩
    have last := installed.recycler (hdr := head) frontier state₁.view.lists dead₂ away
    have above : start ≤ w.value := mirrors.above read
    have room : w.value + head.allocationBytes.toNat ≤ b.mem.pages * wasmPageBytes := by rw [← same.size_eq]; exact insideU
    have near : Near start r (r₁.1, r₁.2.free w head) := by
      refine ⟨cursors, cursor₁.size.trans (writeLiveHeader_size marked insideS), fun x mem => ?_⟩
      simp only [ReleasedBlockIndex.free] at mem
      split at mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .inr above
        · exact cursor₁.blocks x mem
      · exact cursor₁.blocks x mem
    have keepsAll : Keeps start held b.mem (recycled mem₁ ⟨w, head.allocationBytes.toNat⟩) :=
      ((keeps_releaseHeader least fitsWord apart above room).trans (keeps.sub fun x mem => List.mem_append_left _ mem)).trans
        (keeps_recycled dead₂ state₁.view.lists.fits low apart above (by rw [keeps.pages]; exact room))
    refine ⟨(r₁.1, r₁.2.free w head), recycled mem₁ ⟨w, head.allocationBytes.toNat⟩, ?_, near, by omega,
      ⟨state₁.rel, ⟨?_, state₁.free.headers, state₁.free.numbers⟩, view₂⟩, keepsAll, installed.enter fun Q done => ?_⟩
    · have single : (head.refCount != 1) = false := by rw [one]; rfl
      rw [releaseFuel]
      simp only [class_, read, obj.not_promoted read, pers, frozen, keep, single, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        owned, marked, bind, Except.bind, ok]
      rfl
    · have free := state₁.free.blocks
      unfold ReleasedBlockIndex.free
      split
      · simpa using free
      · exact free.sub (by simp)
    · refine wp_decrementOnceProgram_owned even nonzero aligned flagsAt.1 flagsAt.2 isLive aux3At.1 aux3At.2 ordinary
        countAt.1 countAt.2 one kindAt.1 kindAt.2 aux0At.1 aux0At.2 aux1At.1 aux1At.2 aux2At.1 aux2At.2
        (installed.header at_.bound) ?_
      have count_ {k : UInt32} (eq : k.toNat = cell.object.fields.size) : k = UInt32.ofNat words.length := by
        rw [len, ← eq, UInt32.ofNat_toNat]
      have fits_ {k : UInt32} (eq : k.toNat = cell.object.fields.size) : words.length < UInt32.size := by
        rw [len, ← eq]; exact k.toNat_lt
      have leaf (none_ : cell.object.fields.size = 0) : ({ b with mem := releaseHeaderMemory b.mem (UInt32.ofNat w.value) } : Store Unit) =
          { b with mem := mem₁ } := by
        rw [show words.length = 0 from len.trans none_] at runs
        exact no_children runs
      unfold ownedProgram
      apply wp_kind
      cases e : cell.object with
      | ctor o =>
        simp only [ObjectRel, e] at obj
        obtain ⟨_, get, kind, _, _, _, size, _⟩ := obj.header
        rw [read] at get; cases get
        have size : head.aux1.toNat = cell.object.fields.size := by rw [e]; exact size
        rw [kind] at runs ⊢
        rw [ite_eq_left rfl, count_ size]
        exact wp_slots (fits_ size) (by rw [List.range_eq_range']; exact runs) last done
      | closure f arity xs =>
        simp only [ObjectRel, e] at obj
        obtain ⟨kind, _, _, size, _, kinds, found, _, sizes, fields⟩ := obj
        have length : words.length = kinds.size := by rw [len, e, sizes]; rfl
        rw [kind] at runs ⊢
        rw [ite_eq_right (by decide)]
        apply wp_kind
        rw [ite_eq_left rfl]
        refine code found (size.trans sizes.symm) (fun k mem => ?_) (by rw [List.range_eq_range', ← length]; exact runs) last done
        obtain ⟨i, lt, rfl⟩ := Array.getElem_of_mem mem
        exact (fields i _ _ (Array.getElem?_eq_getElem lt) (Array.getElem?_eq_getElem (by omega))).1
      | array xs =>
        simp only [ObjectRel, e] at obj
        obtain ⟨kind, marker, size, _⟩ := obj
        have size : head.aux1.toNat = cell.object.fields.size := by rw [e]; exact size
        rw [kind] at runs ⊢
        rw [ite_eq_right (by decide)]
        apply wp_kind
        rw [ite_eq_right (by decide)]
        apply wp_kind
        rw [ite_eq_left rfl]
        apply wp_marker
        rw [ite_eq_left (by rw [marker]; rfl), count_ size]
        exact wp_slots (fits_ size) (by rw [List.range_eq_range']; exact runs) last done
      | «opaque» x => simp only [ObjectRel, e] at obj
      | _ =>
        simp only [ObjectRel, e] at obj
        have kind := obj.1
        rw [leaf (by rw [e]; rfl), kind, ite_eq_right (by decide)]
        apply wp_kind
        rw [ite_eq_right (by decide)]
        apply wp_kind
        rw [ite_eq_right (by decide)]
        exact wp_recycleEnd rfl rfl last done

end FirTalos.Linking

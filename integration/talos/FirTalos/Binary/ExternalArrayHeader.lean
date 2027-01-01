module

public import FirTalos.ResidentArrayReads
public import FirTalos.Binary.HostedView
public import Fir.Compiler.ReuseBoundary
public import FirTalos.ConcreteResidentMemory

/-!
# Reading an array length through mirrored memories

Recover the mapped live cell, its extent and the physical header needed
by the resident helper. The source and linked heaps may differ outside
the mirrored range.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ResidentArrayReads

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Primitives Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete

variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
  {Q : Wasm.Assertion host} {st : Wasm.Store host} {locals : Wasm.Locals}
  {rest : Wasm.Program} {vs : List Wasm.Value}

private theorem arrayHeader_mirrored {start : Nat} {tables : ClosureTables}
    {h : Heap .bits32} {s u : MemoryState} {am : AddrMap}
    {l : Location} {c : HeapCell .bits32} {a : Word32} {n : Nat}
    {f : Nat → Option ConcreteValue}
    (heapRel : HeapRel tables h s am) (free : Free s.released h s am)
    (view : FirTalos.Linking.Mirrors start s u) (above : heapBase ≤ start)
    (map : am l = some a) (cell : h[l]? = some c) (live : c.live = true)
    (block : arrayBlock s a = some (n, f)) :
    ∃ hdr, u.readLiveHeader a = .ok hdr ∧ hdr.aux1.toNat = n ∧
      hdr.ExactWords u.memory a ∧ a.value + headerBytes ≤ u.memory.size ∧
      ArrayHeader (UInt32.ofNat a.value) hdr := by
  obtain ⟨a', map', heap, cellRel⟩ := heapRel.live l c cell live
  have aEq : a' = a := Option.some.inj (map'.symm.trans map)
  subst a'
  obtain ⟨hdr, read, allocBound, rc, obj⟩ := cellRel
  obtain ⟨_, exactS, zero⟩ := free.headers.header l c a hdr cell live map read
  obtain ⟨isHeap, _, hdrLive, minAlloc, aligned, insideS⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have ownBytes : ∀ off, a.value ≤ off → off < a.value + headerBytes →
      u.memory.readByte off = s.memory.readByte off := by
    intro off lo hi
    have own := view.own free.blocks cell live map read lo (by omega)
    have inside : off < s.memory.size := by
      exact Nat.lt_of_lt_of_le (by omega) insideS
    exact FirTalos.Linking.readByte_of_get (view.bytes off own inside) inside
  have readT : u.readLiveHeader a = .ok hdr :=
    readLiveHeader_of_bytes_eq view.size read ownBytes
  have exactT : hdr.ExactWords u.memory a := exactWords_of_bytes_eq exactS ownBytes
  have headerBoundT : a.value + headerBytes ≤ u.memory.size :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_left minAlloc _) insideS) view.size
  have hdrBase : heapBase ≤ a.value := Nat.le_trans above (view.above read)
  have hdrWord : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  have alignedNat : a.value % 8 = 0 := by
    unfold Word32.classify at isHeap
    split at isHeap <;> try cases isHeap
    split at isHeap <;> try cases isHeap
    split at isHeap
    · assumption
    · cases isHeap
  have aligned : UInt32.ofNat a.value &&& UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, hdrWord]
    exact (Nat.and_two_pow_sub_one_eq_mod a.value 3).trans alignedNat
  have count : hdr.persistent = true ↔ hdr.refCount = 0 := by
    refine ⟨zero, ?_⟩
    intro z
    obtain ⟨persistent, frozen, cases_⟩ := rc
    rcases cases_ with ⟨p, _⟩ | ⟨_, fr⟩ | ⟨_, _, one, _, eq⟩
    · rw [persistent, p]
    · rw [fr, Header.isFrozen_iff, z] at frozen
      exact absurd frozen (by decide)
    · rw [z] at eq
      simp at eq
      omega
  have liveHdr : LiveHeader (UInt32.ofNat a.value) hdr :=
    ⟨by simpa [hdrWord] using hdrBase, aligned, hdrLive, count⟩
  unfold arrayBlock at block
  rw [read] at block
  have isOpaque : hdr.kind = .opaque ∧ hdr.aux1.toNat = n := by
    cases kind : hdr.kind <;> simp [kind] at block
    exact ⟨rfl, block.1⟩
  refine ⟨hdr, readT, isOpaque.2, exactT, headerBoundT, ?_⟩
  cases object : c.object with
  | array xs =>
      simp only [ObjectRel, object] at obj
      obtain ⟨kind, marker, size, capacity, spare, bytes, _⟩ := obj
      refine { liveHdr with most := ?_, kind, marker, spare, size := size ▸ capacity }
      have top := hdr.allocationBytes.toNat_lt
      rw [bytes] at top
      simp only [residentArrayAllocationBytes, align8, headerBytes, Fir.Wasm.Concrete.target] at top
      omega
  | ctor x =>
      simp only [ObjectRel, object] at obj
      obtain ⟨hdr', read', kind, _⟩ := obj.header
      cases read.symm.trans read'
      rw [isOpaque.1] at kind
      cases kind
  | «opaque» => simp only [ObjectRel, object] at obj
  | string x =>
      simp only [ObjectRel, object] at obj
      rw [isOpaque.1] at obj
      cases obj.1
  | boxed x =>
      simp only [ObjectRel, object] at obj
      rw [isOpaque.1] at obj
      cases obj.1
  | natural x =>
      simp only [ObjectRel, object] at obj
      rw [isOpaque.1] at obj
      cases obj.1
  | integer x =>
      simp only [ObjectRel, object] at obj
      rw [isOpaque.1] at obj
      cases obj.1
  | byteArray x =>
      simp only [ObjectRel, object] at obj
      rw [isOpaque.1] at obj
      cases obj.1
  | closure f arity xs =>
      simp only [ObjectRel, object] at obj
      rw [isOpaque.1] at obj
      cases obj.1

private theorem mappedArrayLive {h : Heap .bits32} {s : MemoryState}
    {am : AddrMap} {a : Word32} {v : Value .bits32}
    {b : Nat × (Nat → Option ConcreteValue)}
    (liveArgs : LiveArgs h #[v]) (val : SpecValueRel am (.word32 a) v)
    (word : ∀ x, v ≠ .scalar x) (block : arrayBlock s a = some b) :
    ∃ l c, am l = some a ∧ h[l]? = some c ∧ c.live = true := by
  have heap : a.classify = .heap := by
    unfold arrayBlock at block
    split at block
    · cases block
    · next hdr read => exact (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).1
  cases val with
  | heap l _ map _ =>
      have root : Spec.Reachable h #[.object (.heap l)] l :=
        .root (Array.mem_singleton.mpr rfl) rfl
      obtain ⟨cell, cellAt, alive⟩ := liveArgs l root
      exact ⟨l, cell, map, cellAt, alive⟩
  | tagged n p => simp at heap
  | erased => simp at heap
  | _ => exact absurd rfl (word _)

private theorem countSlot_mirrored {start : Nat} {mem : Wasm.Mem} {tables : ClosureTables}
    {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s u t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed}
    (op : readOp q.name = some .size) (wf : q.wellFormed m)
    (rel : MemRel true tables h s am) (live : LiveArgs h q.args)
    (view : FirTalos.Linking.Mirrors start s u) (above : heapBase ≤ start)
    (memory : ResidentMemoryRel u mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (answer : arrayHost m q.name args s w = .ok x t z event) :
    ∃ e a hdr, args.toList = [e, .word32 a] ∧
      HeaderAt mem (UInt32.ofNat a.value) hdr ∧
      ArrayHeader (UInt32.ofNat a.value) hdr ∧
      arrayAnswer s w (.count hdr.aux1.toNat false) = .ok x t z event := by
  obtain ⟨_, d, declared, _, params, _, _, _, env, typed⟩ := wf
  have pairs := typed_pairs live typed vals
  have heapRel : HeapRel tables h s am := MemRel.heap rel
  have free : Free s.released h s am := by simpa [MemRel] using rel.2
  unfold arrayHost at answer
  rw [declared] at answer
  simp only [op, Option.bind_some, ← params] at answer
  split at answer
  case isFalse => cases answer
  split at answer
  · cases answer
  next r result =>
  split at answer
  case isFalse => cases answer
  have whole : args.toList = (q.params.toList.zip args.toList).map Prod.snd := by
    have sizes := (Spec.RC.bindParams_typed typed).1
    have sizes' := vals.1
    exact (List.map_snd_zip (by simp only [Array.length_toList]; omega)).symm
  generalize q.params.toList.zip args.toList = l at result pairs whole
  generalize q.params.toList.zip q.args.toList = l' at pairs
  have shape : ∃ e p c b, l = [e, (p, c)] ∧ (hostReader s).array p c = some b ∧ r = .count b.1 false := by
    unfold find at result
    split at result <;> try contradiction
    obtain ⟨b, block, rfl⟩ := Option.map_eq_some_iff.mp result
    exact ⟨_, _, _, b, rfl, block, rfl⟩
  obtain ⟨e, p, c, ⟨n, f⟩, rfl, block, rfl⟩ := shape
  cases pairs with
  | cons _ pairs =>
    cases pairs with
    | cons both _ =>
      obtain ⟨val, liveArg, _, ok⟩ := both
      simp only [hostReader] at block
      split at block <;> try cases block
      next addr plain =>
      have word := checked_word (fun t e => plain t e) ok
      obtain ⟨l, cell, map, cellAt, alive⟩ := mappedArrayLive liveArg val word block
      obtain ⟨hdr, read, size, exact, bound, arr⟩ :=
        arrayHeader_mirrored heapRel free view above map cellAt alive block
      exact ⟨_, addr, hdr, whole, headerAt memory exact bound, arr, by rw [size]; exact answer⟩

theorem size_runs_mirrored {idx : Nat}
    {tables : ClosureTables} {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s u t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {tail : List Wasm.Value} {start : Nat}
    (name : q.name = `Array.size) (wf : q.wellFormed m)
    (rel : MemRel true tables h s am) (live : LiveArgs h q.args)
    (view : FirTalos.Linking.Mirrors start s u) (above : heapBase ≤ start)
    (memory : ResidentMemoryRel u st.mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (hostAnswer : arrayHost m q.name args s w = .ok x t z event)
    (run : ∀ {a : UInt32} {hdr : Header} {erased : Wasm.Value},
      HeaderAt st.mem a hdr → ArrayHeader a hdr →
      Wasm.TerminatesWith env module idx st (.i32 a :: erased :: tail)
        (fun final values => final = st ∧ values = .i32 (hdr.aux1 + hdr.aux1 + 1) :: tail)) :
    t = s ∧ z = w ∧ event = none ∧ ∃ e a v,
      args.toList = [e, .word32 a] ∧ x = .word32 v ∧
      ∀ erased, Wasm.TerminatesWith env module idx st
        (.i32 (UInt32.ofNat a.value) :: erased :: tail)
        (fun final values => final = st ∧ values = .i32 (UInt32.ofNat v.value) :: tail) := by
  obtain ⟨e, a, hdr, whole, at_, header, slotAnswer⟩ :=
    countSlot_mirrored (by rw [name]; rfl) wf rel live view above memory vals hostAnswer
  simp only [arrayAnswer] at slotAnswer
  split at slotAnswer
  case isFalse => cases slotAnswer
  next fits =>
  simp only [TargetReply.ok.injEq] at slotAnswer
  obtain ⟨rfl, rfl, rfl, rfl⟩ := slotAnswer
  refine ⟨rfl, rfl, rfl, e, a, _, whole, rfl, fun erased => ?_⟩
  have most : WordSize.bits32.maxTaggedPayload = 2147483647 := by decide
  have eq : UInt32.ofNat (Word32.encodeImmediate hdr.aux1.toNat fits).value = hdr.aux1 + hdr.aux1 + 1 := by
    apply UInt32.toNat_inj.mp
    simp only [Word32.encodeImmediate, UInt32.toNat_add, UInt32.toNat_ofNat']
    have : (1 : UInt32).toNat = 1 := rfl
    omega
  rw [eq]
  exact run at_ header

end FirTalos.ResidentArrayReads

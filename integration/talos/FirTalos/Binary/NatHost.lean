module

public import Fir.Compiler.HeapReuse
public import Fir.Compiler.PrimitiveHost
public import Fir.Compiler.ReleasedHost
public import Fir.Wasm.Concrete.NatShortDivision
public import FirTalos.Binary.BinaryModel

/-!
# A frugal binary host for private natural arithmetic

A binary cursor must remain representable after a successful reply.
A fresh natural always costs strictly less than the source charge. Thus a
host can signal exhaustion at an exact fit without denying a funded call.
The memory model admits byte arrays whose length is not a page multiple.
Round these up before ordinary page growth to stay within Wasm32.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.NatHost

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.BinaryModel FirTalos.Resident.Reuse

variable {art : BinaryArtifact} {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap}

/-- Back additional addresses with zeros. This permits moving the cursor
over a hole, as well as extending the last partial page in place. -/
def extend (s : MemoryState) (endAt cursor : Nat) : MemoryState :=
  {s with memory := s.memory ++ Array.replicate (endAt - s.memory.size) 0
          heapCursor := cursor}

theorem extend_size {endAt cursor : Nat} (le : s.memory.size ≤ endAt) :
    (extend s endAt cursor).memory.size = endAt := by
  simp only [extend, Array.size_append, Array.size_replicate]
  omega

theorem extend_related {endAt cursor : Nat}
    (heap : binaryHeapRel art h s am)
    (le : s.memory.size ≤ endAt) (limit : endAt ≤ wordModulus)
    (advance : s.heapCursor ≤ cursor) (upto : cursor ≤ endAt)
    (fits : cursor < wordModulus) (aligned : cursor % 8 = 0) :
    binaryHeapRel art h (extend s endAt cursor) am := by
  obtain ⟨blocks, heap, extra⟩ := heap
  let t := extend s endAt cursor
  have size : t.memory.size = endAt := extend_size le
  have inside := heap.frontier.cursorInBounds
  have grow : s.memory.size ≤ t.memory.size := by omega
  have bytes (n : Nat) (lt : n < s.memory.size) : t.memory.readByte n = s.memory.readByte n := by
    have same : t.memory[n]? = s.memory[n]? := Array.getElem?_append_left lt
    simp [LinearMemory.readByte, same, Array.getElem?_eq_getElem lt]
  have header {a : Word32} {hdr : Header} (read : s.readLiveHeader a = .ok hdr)
      (n : Nat) (_ : a.value ≤ n) (lt : n < a.value + headerBytes) :
      t.memory.readByte n = s.memory.readByte n := by
    obtain ⟨_, _, _, least, _, bounded⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ read
    exact bytes n (by omega)
  have old {l : Nat} {c : Spec.HeapCell .bits32} {a : Word32} {hdr : Header}
      (e : h[l]? = some c) (live : c.live) (map : am l = some a)
      (read : t.readLiveHeader a = .ok hdr) : s.readLiveHeader a = .ok hdr := by
    obtain ⟨a', at_, _, hdr', r, _⟩ := heap.live l c e live
    cases map.symm.trans at_
    cases read.symm.trans (readLiveHeader_of_bytes_eq grow r (header r))
    exact r
  have rel : HeapRel (ClosureTables.ofModule art.source) h t am := by
    refine ⟨⟨aligned, by change cursor ≤ _; omega, ?_⟩,
      lt_of_lt_of_le heap.cursorPos advance, heap.domainBound, ?_, ?_⟩
    · intro n lo hi
      change cursor ≤ n at lo
      by_cases was : n < s.memory.size
      · rw [show t.memory[n]? = s.memory[n]? from Array.getElem?_append_left was]
        exact heap.frontier.unusedZero n (by omega) was
      simp only [t, extend, Array.getElem?_append_right (Nat.le_of_not_lt was),
        Array.getElem?_replicate]
      split <;> first | rfl | omega
    · intro l c e live
      obtain ⟨a, map, cls, cell⟩ := heap.live l c e live
      refine ⟨a, map, cls, cell.of_bytes_eq (.refl _) advance grow ?_⟩
      intro hdr r n _ lt
      obtain ⟨_, _, _, _, _, bounded⟩ := MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ r
      exact bytes n (by omega)
    · intro l k c d a b u v ne e liveE f liveF m n r q
      exact heap.disjoint l k c d a b u v ne e liveE f liveF m n
        (old e liveE m r) (old f liveF n q)
  refine ⟨blocks, rel, fun room => ?_⟩
  obtain ⟨low, _, _, addr, free, canon, nums⟩ := extra room
  refine ⟨le_trans low advance, fits, le_trans (le_of_eq size) limit, addr,
    ⟨?_, ⟨?_, free.free.apart, ?_⟩, free.above⟩, ⟨Nat.zero_le _, ?_⟩, ?_⟩
  · refine free_lists_frame free.lists advance fits fun n at_ => ?_
    have gt := (free.watched (linkedReportFinish_ge_heapBase art.linked) low at_).2
    exact image_congr (bytes n (by omega))
  · intro b mem
    obtain ⟨a, u, v⟩ := free.free.fits b mem
    exact ⟨a, le_trans u advance, v⟩
  · intro b mem l c a hdr e live map read
    exact free.free.live b mem l c a hdr e live map (old e live map read)
  · intro l c a hdr e live map read
    have prev := old e live map read
    obtain ⟨lo, words, count⟩ := canon.header l c a hdr e live map prev
    exact ⟨lo, exactWords_of_bytes_eq words (header prev), count⟩
  · intro l c a hdr e live map read
    exact nums l c a hdr e live map (old e live map read)

def pageEnd (n : Nat) := (n + wasmPageBytes - 1) / wasmPageBytes * wasmPageBytes

def pad (s : MemoryState) := extend s (pageEnd s.memory.size) s.heapCursor

private theorem padded (rel : binaryHeapRel art h s am)
    (room : linkedReportFinish art.linked + floorBytes < wordModulus) :
    binaryHeapRel art h (pad s) am ∧ (pad s).memory.size % wasmPageBytes = 0 := by
  obtain ⟨bs, mapped, rest⟩ := rel
  obtain ⟨_, cur, size, _⟩ := rest room
  have le : s.memory.size ≤ pageEnd s.memory.size := by unfold pageEnd wasmPageBytes; omega
  have limit : pageEnd s.memory.size ≤ wordModulus := by
    unfold pageEnd wasmPageBytes
    unfold wordModulus at *
    omega
  refine ⟨extend_related ⟨bs, mapped, rest⟩ le limit (Nat.le_refl _)
    (le_trans mapped.frontier.cursorInBounds le) cur mapped.frontier.cursorAligned, ?_⟩
  rw [pad, extend_size le, pageEnd, Nat.mul_mod_left]

private theorem grows_inside {n : Nat} {a : Word32} (valid : s.FrontierInvariant)
    (page : s.memory.size % wasmPageBytes = 0) (limit : s.memory.size ≤ wordModulus)
    (big : Impure.maxTaggedPayload < n) (ok : allocateNatural s n = .ok (t, a)) :
    t.memory.size ≤ wordModulus := by
  obtain ⟨count, mid, _, alloc, write, _⟩ := allocateNatural_heap_decompose s t n a big ok
  have room := (valid.allocateObject alloc).cursorInBounds
  rw [MemoryState.allocateObject_extent alloc, align8_limbs] at room
  have payload := writeNaturalLimbs_post _ _ _ _ _ (by rw [Nat.zero_add]; omega) write
  obtain ⟨raw, op, header, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ alloc
  have post := MemoryState.allocate_spec _ _ _ _ op
  have space := post.endInBounds
  rw [align8_align8, align8_limbs] at space
  have hdr := Header.write_preserves_size _ _ _ _ (by omega) header
  have enough := post.endWithinAddressSpace
  rw [post.addressValue] at enough
  rw [payload.size, hdr, post.memory, LinearMemory.growToFit]
  split
  · exact limit
  · simp only [Array.size_append, Array.size_replicate]
    unfold wasmPageBytes wordModulus at *
    omega

/-- A fresh leaf does not consume any released blocks, but its placement
has to preserve both the free list in memory and all the canonical headers. -/
private theorem bump {a : Word32} {n : Nat}
    (rel : binaryHeapRel art h s am)
    (page : s.memory.size % wasmPageBytes = 0)
    (fine : answerable (.leaf (.natural n)) = true)
    (ok : allocateLeaf s (.natural n) = .ok (t, a)) (fits : t.heapCursor < wordModulus) :
    binaryHeapRel art (Spec.alloc h (.natural n)).1 t (am.extend h.size a) := by
  obtain ⟨blocks, heap, extra⟩ := rel
  have fresh := allocateLeaf_placed heap fine ok
  obtain ⟨_, next, _⟩ := fresh.related heap
  refine ⟨blocks, next, fun room => ?_⟩
  obtain ⟨lo, _, size, addr, free, canon, nums⟩ := extra room
  have grown := grows_inside heap.frontier page size (of_decide_eq_true fine) ok
  refine ⟨le_trans lo fresh.growth.cursor, fits, grown, ?_,
    ⟨?_, ?_, free.above⟩, leaf_canonical heap canon fine ok, ?_⟩
  · intro l c p e live map
    by_cases isNew : l = h.size
    · subst l
      rw [AddrMap.extend_self] at map
      cases map
      exact le_trans lo fresh.fresh
    rw [AddrMap.extend_other _ _ isNew] at map
    change (h.push _)[l]? = some c at e
    rw [Array.getElem?_push, ite_eq_right isNew] at e
    exact addr _ _ _ e live map
  · refine free_lists_frame free.lists fresh.growth.cursor fits fun i watched => ?_
    have before := (free.watched (linkedReportFinish_ge_heapBase art.linked) lo watched).2
    exact image_congr (fresh.growth.readByte i before)
  · exact free.free.grow heap
      ⟨fresh.frontier, fresh.growth, fresh.fresh, fresh.heap, fresh.cell _, fresh.spent⟩
  · have plain : allocateIn (allocateLeaf · (.natural n)) [] s = .ok (t, [], a) := by
      unfold allocateIn
      dsimp only
      rw [ok]
      split <;> rfl
    exact (heap.leaf_in ⟨.none, canon, nums⟩ fine plain).free.numbers

/-- Padding is silent. The only change to a completed answer is to report
exhaustion when the next frontier itself is unrepresentable. -/
def checkCursor : TargetReply → TargetReply
  | .ok v s w event =>
    if h : s.heapCursor < wordModulus then .ok v s w event
    else .exhausted ⟨.heapMemory, "store the next heap frontier", 0,
      s.heapCursor, wordModulus - 1, by unfold wordModulus at *; omega⟩
  | r => r

def host (m : Spec.Module) : TargetOracle := fun name args s w =>
  checkCursor (leafHost m scalarTable name args (pad s) w)

/-- The oracle laws quantify over all well-formed requests, independently
of reachability, their arguments, and the amount of headroom. -/
def PrivateNat (m : Spec.Module) : Prop :=
  ∀ req : Spec.Request .bits32, req.wellFormed m →
    req.publicIO = false ∧ ∃ f : Nat → Nat → Nat, leafTable req.name = some (fn2 f)

private theorem outputs {f : Nat → Nat → Nat} {cs : List Content} {c : Content}
    (result : fn2 f cs = some c) : ∃ n : Nat, c = Leaf.give n := by
  match cs with
  | [] | [_] | _ :: _ :: _ :: _ => cases result
  | [a, b] =>
    simp only [fn2, fn2?, Option.bind_eq_bind, Option.bind_eq_some_iff] at result
    obtain ⟨x, _, y, _, z, _, eq⟩ := result
    exact ⟨z, (Option.some.inj eq).symm⟩

private theorem leaf_type {req : Spec.Request .bits32} {f : Nat → Nat → Nat}
    {w : Nat} {o : Spec.HeapObject .bits32}
    (table : leafTable req.name = some (fn2 f))
    (ok : scalarPrimitives.meaning req h w =
      .ok (build h (.leaf o)).2 (build h (.leaf o)).1 w) :
    ∃ n, o = .natural n := by
  change leafMeaning (fun cs => do (← leafTable req.name) cs) req h w = _ at ok
  simp only [leafMeaning, table] at ok
  split at ok
  · split at ok
    · contradiction
    next c eq =>
      split at ok
      · obtain ⟨cs, _, result⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨n, rfl⟩ := outputs result
        refine ⟨n, ?_⟩
        by_cases small : n ≤ WordSize.bits32.maxTaggedPayload
        · rw [show Leaf.give n = .tagged n small from dite_eq_left small] at ok
          cases ok
        · rw [show Leaf.give n = .leaf (.natural n) from dite_eq_right small] at ok
          simp [build, Spec.alloc] at ok
          simpa using congrArg Array.toList ok.symm
      · contradiction
  · contradiction

private theorem cell_lt_charge (n : Nat) :
    cellBytes (.natural n) < objectBytes (.natural n) := by
  change align8 (headerBytes + naturalLimbBytes * (naturalLimbs n).length) < _
  rw [align8_limbs, NatShortDivision.limb_count, objectBytes]
  unfold naturalLimbBytes
  omega

private theorem checked_answer {c : Content} (w : Nat)
    (room : linkedReportFinish art.linked + floorBytes < wordModulus)
    (rel : binaryHeapRel art h s am)
    (page : s.memory.size % wasmPageBytes = 0)
    (fine : answerable c = true)
    (kind : ∀ o, c = .leaf o → ∃ n, o = .natural n) :
    (∃ e, checkCursor (answer s w c) = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes (build h c).1) ∨
    ∃ x t am', checkCursor (answer s w c) = .ok x t w none ∧
      h.size ≤ (build h c).1.size ∧ am.Extends am' ∧
      binaryHeapRel art (build h c).1 t am' ∧ SpecValueRel am' x (build h c).2 ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes (build h c).1 := by
  obtain ⟨blocks, r⟩ := rel
  have valid := (r.2 room).2.1
  have same (v) : checkCursor (.ok v s w none) = .ok v s w none := dite_eq_left valid
  cases c with
  | erased => exact .inr ⟨_, s, am, same _, Nat.le_refl _, .refl _, ⟨blocks, r⟩, .erased, Nat.le_refl _⟩
  | scalar x => exact .inr ⟨_, s, am, same _, Nat.le_refl _, .refl _, ⟨blocks, r⟩, lane_rel x, Nat.le_refl _⟩
  | tagged n p => exact .inr ⟨_, s, am, same _, Nat.le_refl _, .refl _, ⟨blocks, r⟩, .tagged n p, Nat.le_refl _⟩
  | leaf o =>
    obtain ⟨n, rfl⟩ := kind o rfl
    have charge : heapBytes (build h (.leaf (.natural n))).1 = heapBytes h + objectBytes (.natural n) :=
      heapBytes_alloc _
    have cost := cell_lt_charge n
    by_cases lack : wordModulus - s.heapCursor < cellBytes (.natural n)
    · exact .inl ⟨_, by rw [answer, dite_eq_left lack]; rfl, by omega⟩
    obtain ⟨t, a, ok⟩ := allocateLeaf_enough r.1 fine (Nat.le_of_not_lt lack)
    have new := allocateLeaf_placed r.1 fine ok
    have spent := new.spent
    rw [answer, dite_eq_right lack, ok, checkCursor]
    by_cases fits : t.heapCursor < wordModulus
    · obtain ⟨ext, _, val⟩ := new.related r.1
      exact .inr ⟨_, t, _, dite_eq_left fits, by simp [build, Spec.alloc], ext,
        bump ⟨blocks, r⟩ page fine ok fits, val, by omega⟩
    · exact .inl ⟨_, dite_eq_right fits, by omega⟩

variable {m : Spec.Module}

/-- Perform the same lookup on both sides, then check the post-cursor
once. Both host laws use this case split. -/
private theorem agrees (ops : PrivateNat m)
    (room : linkedReportFinish art.linked + floorBytes < wordModulus)
    {q : Spec.Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args)
    (rel : binaryHeapRel art h s am) (vals : TraceRel (SpecValueRel am) args q.args) :
    (∃ r, scalarPrimitives.meaning q h w = .refuse r ∧ host m q.name args s w = .refuse r) ∨
    ∃ c, scalarPrimitives.meaning q h w = .ok (build h c).2 (build h c).1 w ∧
      ((∃ e, host m q.name args s w = .exhausted e ∧
        wordModulus + heapBytes h < s.heapCursor + heapBytes (build h c).1) ∨
      ∃ x t am', host m q.name args s w = .ok x t w none ∧
        h.size ≤ (build h c).1.size ∧ am.Extends am' ∧
        binaryHeapRel art (build h c).1 t am' ∧ SpecValueRel am' x (build h c).2 ∧
        t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes (build h c).1) := by
  obtain ⟨rel', page⟩ := padded rel room
  obtain ⟨bs, heap⟩ := rel'
  obtain ⟨_, f, table⟩ := ops _ wf
  unfold host
  rcases leafHost_agrees m scalarTable w wf live heap.1 vals with
    ⟨r, source, target⟩ | ⟨c, fine, source, target⟩
  · exact .inl ⟨r, source, by rw [target]; rfl⟩
  · refine .inr ⟨c, source, ?_⟩
    rw [target]
    exact checked_answer w room ⟨bs, heap⟩ page fine fun o eq =>
      leaf_type table (by subst c; exact source)

theorem hosts (ops : PrivateNat m)
    (room : linkedReportFinish art.linked + floorBytes < wordModulus) :
    Hosts m scalarPrimitives (binaryHeapRel art) scalarPrimitives.meaning (host m) := by
  refine ⟨scalarPrimitives.admissible _, fun _ _ _ _ _ => rfl, ?_⟩
  intro q h s am args w wf _ live rel vals
  rcases agrees ops room w wf live rel vals with ⟨_, src, tgt⟩ | ⟨c, src, outcome⟩
  · rw [src, tgt]
  rw [src]
  rcases outcome with ⟨e, exhausted, _⟩ | ⟨x, t, am', done, size, ext, ok, val, _⟩
  · exact .inl ⟨e, exhausted⟩
  · exact .inr ⟨x, t, am', none, done, size, ext, ok, val, by simp [(ops _ wf).1]⟩

theorem frugal (ops : PrivateNat m)
    (room : linkedReportFinish art.linked + floorBytes < wordModulus) :
    Frugal m (binaryHeapRel art) scalarPrimitives.meaning (host m) := by
  intro q h s am args w wf _ live rel vals
  rcases agrees ops room w wf live rel vals with ⟨_, src, tgt⟩ | ⟨c, src, outcome⟩
  · rw [src, tgt]
    exact ⟨fun _ _ _ _ no => (nomatch no), fun _ _ _ _ _ _ _ _ no => (nomatch no)⟩
  rw [src]
  rcases outcome with ⟨e, exhausted, full⟩ | ⟨x, t, am', done, _, _, _, _, cost⟩
  · rw [exhausted]
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ no => (nomatch no)⟩
    intro v h' w' r ok budget
    cases ok
    omega
  · rw [done]
    refine ⟨fun _ _ _ _ _ _ _ no => (nomatch no), ?_⟩
    intro _ _ _ _ _ _ _ _ ok reply
    cases ok
    cases reply
    omega

/-! ## The laws that the contract asks

`Correct` and the headroom certificate ask the laws in `binaryHostRel`, where the frontier may be at `2^32`.
There `host` signals exhaustion even for an answer without an allocation. The host that allocates as the
emitted code does needs no cursor check, because the reply that fills the memory is related. -/

theorem hosts_in (ops : PrivateNat m) :
    Hosts m scalarPrimitives (binaryHostRel art) scalarPrimitives.meaning (leafHostIn m scalarTable) := by
  refine ⟨scalarPrimitives.admissible _, fun _ _ _ _ _ => rfl, ?_⟩
  intro q h s am args w wf _ live rel vals
  rcases leafHostIn_agrees m scalarTable w wf live rel.heap vals with ⟨r, src, tgt⟩ | ⟨c, fine, src, tgt⟩
  · rw [show scalarPrimitives.meaning q h w = .refuse r from src, tgt]
  rw [show scalarPrimitives.meaning q h w = .ok (build h c).2 (build h c).1 w from src, tgt]
  rcases answerIn_related rel w fine with ⟨e, out, _⟩ | ⟨x, t, am', out, size, ext, next, val, _⟩
  · exact .inl ⟨e, out⟩
  · exact .inr ⟨x, t, am', none, out, size, ext, next, val, by simp [(ops _ wf).1]⟩

theorem frugal_in (m : Spec.Module) :
    Frugal m (binaryHostRel art) scalarPrimitives.meaning (leafHostIn m scalarTable) := by
  intro q h s am args w wf _ live rel vals
  rcases leafHostIn_agrees m scalarTable w wf live rel.heap vals with ⟨r, src, tgt⟩ | ⟨c, fine, src, tgt⟩
  · rw [show scalarPrimitives.meaning q h w = .refuse r from src, tgt]
    exact ⟨fun _ _ _ _ no => (nomatch no), fun _ _ _ _ _ _ _ _ no => (nomatch no)⟩
  rw [show scalarPrimitives.meaning q h w = .ok (build h c).2 (build h c).1 w from src, tgt]
  rcases answerIn_related rel w fine with ⟨e, out, full⟩ | ⟨x, t, am', out, _, _, _, _, _, cost⟩
  · rw [out]
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ no => (nomatch no)⟩
    intro v h' w' r ok budget
    cases ok
    omega
  · rw [out]
    refine ⟨fun _ _ _ _ _ _ _ no => (nomatch no), ?_⟩
    intro _ _ _ _ _ _ _ _ ok reply
    cases ok
    cases reply
    omega

end FirTalos.Binary.NatHost

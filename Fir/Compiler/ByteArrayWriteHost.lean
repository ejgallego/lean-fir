module

public import Fir.Compiler.ReleasedHost

/-!
# Capacity-preserving byte array construction

The empty byte array has no observable payload. Its storage still depends
on the requested capacity, which is not recoverable from that payload.
Keep the capacity until the allocation, including when a released block is
reused. The standard container extent charges oversized requests before
any narrowing to a header word.
-/

@[expose] public section

set_option autoImplicit false

namespace Fir.Compiler.Primitives

open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.ResidentContainerLayout (byteArrayMarker)

/-- A single layout determines the block size and the capacity field. -/
def byteArrayReserveBytes (capacity : Nat) : Nat :=
  align8 (headerBytes + containerExtent capacity)

def allocateEmptyBytes (capacity : Nat) (s : MemoryState) :
    Except ConcreteError (MemoryState × Word32) :=
  liftMemory (s.allocateObject .byteArray (containerExtent capacity) false
    byteArrayMarker 0 (UInt32.ofNat capacity) 0)

private theorem allocateEmptyBytes_ok {capacity : Nat} {s t : MemoryState} {a : Word32} :
    allocateEmptyBytes capacity s = .ok (t, a) ↔
      s.allocateObject .byteArray (containerExtent capacity) false
        byteArrayMarker 0 (UInt32.ofNat capacity) 0 = .ok (t, a) := by
  unfold allocateEmptyBytes
  cases s.allocateObject .byteArray (containerExtent capacity) false
      byteArrayMarker 0 (UInt32.ofNat capacity) 0 <;> simp [liftMemory]

theorem byteArrayReserve_charge (capacity : Nat) :
    byteArrayReserveBytes capacity ≤ objectBytes (.byteArray .empty) + 2 * capacity := by
  have bound := containerExtent_le_double capacity
  simp only [byteArrayReserveBytes, align8, objectBytes]
  omega

/-- On success the capacity word is exact. The extent rejects requests that
cannot be represented, even if the low bits alone would fit. -/
theorem allocateEmptyBytes_header {capacity : Nat} {s t : MemoryState} {a : Word32}
    (valid : s.FrontierInvariant) (pos : 0 < s.heapCursor)
    (ok : allocateEmptyBytes capacity s = .ok (t, a)) :
    ∃ hdr, t.readLiveHeader a = .ok hdr ∧ hdr.kind = .byteArray ∧
      hdr.aux0 = byteArrayMarker ∧ hdr.aux1 = 0 ∧ hdr.aux2.toNat = capacity ∧
      capacity ≤ maxImmediatePayload ∧
      hdr.allocationBytes.toNat = byteArrayReserveBytes capacity ∧
      t.heapCursor = s.heapCursor + byteArrayReserveBytes capacity := by
  have block := allocateEmptyBytes_ok.mp ok
  have read := MemoryState.readLiveHeader_of_allocateObject_eq_ok _ _ _ _ _ _ _ _ _ _ block
  have extent := MemoryState.allocateObject_extent block
  have start := valid.allocateObject_address block
  obtain ⟨_, raw, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ block
  have within := (MemoryState.allocate_spec _ _ _ _ raw).endWithinAddressSpace
  rw [align8_align8] at within
  have room := align8_ge (headerBytes + containerExtent capacity)
  have lower := le_containerExtent capacity
  have word : wordModulus = UInt32.size := rfl
  refine ⟨_, read, rfl, rfl, rfl, UInt32.toNat_ofNat_of_lt' (by omega),
    containerExtent_small (by omega), UInt32.toNat_ofNat_of_lt' (by omega), ?_⟩
  rw [extent, start]
  rfl

theorem emptyBytes_fresh (tables : ClosureTables) (am : AddrMap) (size capacity : Nat) :
    Fresh tables am size (byteArrayReserveBytes capacity) (.byteArray .empty)
      (allocateEmptyBytes capacity) where
  known _ member := by simp [HeapObject.fields] at member
  made {h s t a} rel _ ok := by
    obtain ⟨hdr, read, _, _, _, count, short, total, spent⟩ :=
      allocateEmptyBytes_header rel.frontier rel.cursorPos ok
    have block := allocateEmptyBytes_ok.mp ok
    have actual := MemoryState.readLiveHeader_of_allocateObject_eq_ok _ _ _ _ _ _ _ _ _ _ block
    cases Except.ok.inj (read.symm.trans actual)
    have start := rel.frontier.allocateObject_address block
    have heap := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ read).1
    have room := align8_ge (headerBytes + containerExtent capacity)
    have lower := le_containerExtent capacity
    refine ⟨⟨rel.frontier.allocateObject block, rel.frontier.allocateObject_prefixExtension block,
      Nat.le_of_eq start.symm, heap, ⟨_, read, ?_, SpecRcRel.fresh _ _ rfl rfl rfl rfl rfl,
        rfl, rfl, rfl, Nat.zero_le _, Nat.le_trans (Nat.le_of_eq count) short, rfl, ?_, ?_⟩, spent⟩, ?_⟩
    · rw [total, start, spent]
      exact Nat.le_refl _
    · rw [count, total]
      exact Nat.le_trans (Nat.add_le_add_left lower _) room
    · intro i x impossible
      simp at impossible
    · intro hdr' read'
      cases Except.ok.inj (read'.symm.trans actual)
      refine ⟨Header.ExactWords.ofAllocateObject block, ?_, trivial⟩
      intro bad
      cases bad
  enough {h s} rel room := by
    have pos := align8_ge (headerBytes + containerExtent capacity)
    have headerPos : 0 < headerBytes := by decide
    have budget : s.AddressSpaceBudget (byteArrayReserveBytes capacity) :=
      ⟨rel.cursorPos, by unfold byteArrayReserveBytes at *; omega⟩
    obtain ⟨t, a, block⟩ := s.allocateObject_eq_ok_of_capacity .byteArray (containerExtent capacity) false
      byteArrayMarker 0 (UInt32.ofNat capacity) 0 rel.frontier.cursorAligned
      (budget.allocationCapacity (by rw [align8_align8]; exact Nat.le_refl _))
    exact ⟨(t, a), allocateEmptyBytes_ok.mpr block⟩

/-- The released-block allocator and the exhaustion witness use exactly
the size of the block that construction requests. -/
def emptyBytesReply (capacity : Nat) (s : MemoryState) (w : Nat) : TargetReply :=
  place "ByteArray.emptyWithCapacity" (byteArrayReserveBytes capacity) (allocateEmptyBytes capacity) s w

/-- The result has zero length for every capacity. The request itself pays
for the unused storage, including a capacity too large for wasm32. -/
theorem emptyBytesReply_related {tables : ClosureTables} {h : Heap .bits32}
    {s : MemoryState} {m : AddrMap} {capacity : Nat} {q : Request .bits32}
    {arg : ObservableValue .bits32} (rel : MemRel true tables h s m) (w : Nat)
    (name : q.name = ``ByteArray.emptyWithCapacity)
    (seen : q.args.mapM (Spec.observe h) = .ok #[arg])
    (asked : arg = .tagged capacity ∨ arg = .natural capacity) :
    let next := Spec.alloc h (.byteArray .empty)
    (∃ e, emptyBytesReply capacity s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes next.1 + requestBytes h q) ∨
    ∃ t a, emptyBytesReply capacity s w = .ok (.word32 a) t w none ∧ m.Extends (m.extend h.size a) ∧
      MemRel true tables next.1 t (m.extend h.size a) ∧
      SpecValueRel (m.extend h.size a) (.word32 a) next.2 ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes next.1 + requestBytes h q := by
  have cost : requestBytes h q = 2 * capacity := by
    unfold requestBytes
    rw [seen, name]
    rcases asked with rfl | rfl <;> rfl
  rw [cost]
  exact (emptyBytes_fresh tables m h.size capacity).place
    (what := "ByteArray.emptyWithCapacity") rel (byteArrayReserve_charge capacity) w

/-- Capacity-preserving host oracle for `ByteArray.emptyWithCapacity`. -/
def byteArrayEmptyHostIn (m : Spec.Module) : TargetOracle := fun f args s w =>
  if f == ``ByteArray.emptyWithCapacity then
    match m.program.findDecl? f with
    | none => .refuse "undeclared primitive"
    | some d =>
      if allLentAt d.params args && (m.metaOf f).resultMode == .owned then
        match contentsAt s d.params args with
        | some [c] =>
          match (Leaf.read c : Option Nat) with
          | some cap =>
            if (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) then
              emptyBytesReply cap s w
            else .refuse "unsupported result"
          | none => .refuse "unsupported arguments"
        | _ => .refuse "unsupported arguments"
      else .refuse "unsupported ownership"
  else .refuse "unsupported byte array op"

private theorem observe_of_nat_content {h : Heap .bits32} {v : Value .bits32}
    {c : Content} {capacity : Nat}
    (read : content h v = some c) (nat : (Leaf.read c : Option Nat) = some capacity) :
    ∃ arg : ObservableValue .bits32,
      Spec.observe h v = .ok arg ∧ (arg = .tagged capacity ∨ arg = .natural capacity) := by
  cases v with
  | erased =>
    simp [content] at read; subst read; simp [Leaf.read] at nat
  | scalar _ =>
    simp [content] at read; subst read; simp [Leaf.read] at nat
  | object r =>
    cases r with
    | tagged n p =>
      simp [content] at read; subst read
      simp [Leaf.read] at nat; subst nat
      refine ⟨.tagged n, ?_, .inl rfl⟩
      unfold Spec.observe
      cases h.size <;> rfl
    | heap l =>
      simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
      obtain ⟨cell, at_, ok⟩ := read
      split at ok
      · next liveLeaf =>
        cases ok
        have ⟨hLive, _⟩ := Bool.and_eq_true_iff.mp liveLeaf
        cases hObj : cell.object with
        | natural n =>
          rw [hObj] at nat
          simp [Leaf.read] at nat; subst nat
          refine ⟨.natural n, ?_, .inr rfl⟩
          unfold Spec.observe
          cases hSz : h.size with
          | zero =>
            have := (Array.getElem?_eq_some_iff.mp at_).1; omega
          | succ k =>
            simp [Spec.observeAt, Spec.live, Spec.need, Spec.ensure, at_, hLive, hObj,
              Bind.bind, Except.bind, pure, Except.pure]
        | _ => rw [hObj] at nat; simp [Leaf.read] at nat
      · cases ok

/-- Refinement for `byteArrayEmptyHostIn` against `leafMeaning (fn1 ByteArray.emptyWithCapacity)`. -/
theorem byteArrayEmptyHostIn_related (m : Spec.Module) {tables : ClosureTables}
    {h h' : Heap .bits32} {s : MemoryState} {am : AddrMap}
    {q : Request .bits32} {args : Array ConcreteValue} {w : Nat} {v : Value .bits32}
    (name : q.name = ``ByteArray.emptyWithCapacity)
    (wf : q.wellFormed m) (live : LiveArgs h q.args)
    (rel : MemRel true tables h s am) (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : leafMeaning (fn1 ByteArray.emptyWithCapacity) q h w = .ok v h' w none) :
    (∃ e, byteArrayEmptyHostIn m q.name args s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∨
    ∃ x t am', byteArrayEmptyHostIn m q.name args s w = .ok x t w none ∧ h.size ≤ h'.size ∧ am.Extends am' ∧
      MemRel true tables h' t am' ∧ SpecValueRel am' x v ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q := by
  obtain ⟨lent, mode, cs, c, read, ran, _, typed, rfl, rfl, _, _⟩ := leafMeaning_ok ok
  cases cs with
  | nil => simp [fn1, fn1?] at ran
  | cons c0 rest =>
    cases rest with
    | cons _ _ => simp [fn1, fn1?] at ran
    | nil =>
      simp only [fn1, fn1?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ran
      obtain ⟨cap, hCap, bOut, hEqB, hGive⟩ := ran
      have hEmpty : ByteArray.emptyWithCapacity cap = ByteArray.empty := rfl
      rw [hEmpty] at hEqB
      cases hEqB; cases hGive
      obtain ⟨_, d, found, _, params, type, _, resMode, env, bound⟩ := wf
      obtain ⟨same, lentAt⟩ := arguments_eq rel.heap (fun _ mem => LiveArgs.value live mem) bound vals
      have hArgsOne : ∃ v0, q.args = #[v0] ∧ content h v0 = some c0 := by
        cases hL : q.args.toList with
        | nil =>
          simp only [contents, hL, List.mapM_nil, Option.pure_def, Option.some.injEq] at read
          cases read
        | cons v0 tl =>
          cases tl with
          | cons v1 tl' =>
            cases h1 : content h v0 <;> cases h2 : content h v1 <;>
              cases h3 : tl'.mapM (content h) <;>
              simp [contents, hL, h1, h2, h3] at read
          | nil =>
            simp only [contents, hL, List.mapM_cons, List.mapM_nil, Option.pure_def,
              Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, List.cons.injEq] at read
            obtain ⟨y, hy, _, hNil, hyEq, _⟩ := read
            subst hyEq
            exact ⟨v0, Array.toList_inj.mp (by simpa using hL), hy⟩
      obtain ⟨v0, hArgs, hRead0⟩ := hArgsOne
      obtain ⟨arg, hObs0, hAsked⟩ := observe_of_nat_content hRead0 hCap
      have hSeen : q.args.mapM (Spec.observe h) = .ok #[arg] := by
        rw [hArgs]
        change Array.mapM (Spec.observe h) #[v0] = .ok #[arg]
        simp [hObs0, Array.mapM, Array.mapM.map, Bind.bind, Except.bind, pure, Except.pure]
      have hFits : hasType (.leaf (.byteArray .empty)) q.result = true := by
        have hEq : hasType (.leaf (.byteArray .empty)) q.result =
            (build h (Leaf.give ByteArray.empty)).2.matchesType q.result := by
          cases q.result <;> rfl
        rw [hEq]; exact typed
      have hHasType : (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) = true := by
        rw [type]; exact hFits
      have hHostEq : byteArrayEmptyHostIn m q.name args s w = emptyBytesReply cap s w := by
        unfold byteArrayEmptyHostIn
        rw [name]; simp only [beq_self_eq_true, ↓reduceIte]
        rw [← name, found]; dsimp only
        rw [← params, resMode, mode, lentAt, lent, same, read]
        simp only [show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
          Bool.and_self, ↓reduceIte, hCap, hHasType]
      rw [hHostEq]
      rcases emptyBytesReply_related rel w name hSeen hAsked with
        ⟨e, hEx, hShort⟩ | ⟨t, a, hOk, ext, mem', val', grow, cost⟩
      · exact .inl ⟨e, hEx, by simpa [Leaf.give, build] using hShort⟩
      · exact .inr ⟨.word32 a, t, am.extend h.size a, hOk,
          by simp [Leaf.give, build, Spec.alloc], ext,
          by simpa [Leaf.give, build] using mem',
          by simpa [Leaf.give, build] using val', grow,
          by simpa [Leaf.give, build] using cost⟩

/-- Invert a non-refusing `byteArrayEmptyHostIn` call to extract the decoded capacity. -/
theorem byteArrayEmptyHostIn_inv {m : Spec.Module} {f : Lean.Name}
    {args : Array ConcreteValue} {s : MemoryState} {w : Nat} {reply : TargetReply}
    (host : byteArrayEmptyHostIn m f args s w = reply)
    (nonrefuse : ∀ reason, reply ≠ .refuse reason) :
    f = ``ByteArray.emptyWithCapacity ∧
      ∃ d c cap, m.program.findDecl? f = some d ∧
        allLentAt d.params args = true ∧
        (m.metaOf f).resultMode = .owned ∧
        contentsAt s d.params args = some [c] ∧
        (Leaf.read c : Option Nat) = some cap ∧
        (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) = true ∧
        emptyBytesReply cap s w = reply := by
  unfold byteArrayEmptyHostIn at host
  by_cases hName : f = ``ByteArray.emptyWithCapacity
  · subst hName
    simp only [beq_self_eq_true, ↓reduceIte] at host
    cases hFind : m.program.findDecl? ``ByteArray.emptyWithCapacity with
    | none => rw [hFind] at host; exact (nonrefuse _ host.symm).elim
    | some d =>
      rw [hFind] at host; dsimp only at host
      by_cases hCond : (allLentAt d.params args && (m.metaOf ``ByteArray.emptyWithCapacity).resultMode == .owned) = true
      · rw [hCond] at host; simp only [↓reduceIte] at host
        obtain ⟨hLent, hModeB⟩ := Bool.and_eq_true_iff.mp hCond
        have hMode : (m.metaOf ``ByteArray.emptyWithCapacity).resultMode = .owned := by
          cases hM : (m.metaOf ``ByteArray.emptyWithCapacity).resultMode with
          | owned => rfl
          | borrowed => rw [hM] at hModeB; cases hModeB
        cases hCont : contentsAt s d.params args with
        | none => rw [hCont] at host; exact (nonrefuse _ host.symm).elim
        | some cs =>
          rw [hCont] at host
          cases cs with
          | nil => exact (nonrefuse _ host.symm).elim
          | cons c rest =>
            cases rest with
            | cons _ _ => exact (nonrefuse _ host.symm).elim
            | nil =>
              dsimp only at host
              cases hNat : (Leaf.read c : Option Nat) with
              | none => rw [hNat] at host; exact (nonrefuse _ host.symm).elim
              | some cap =>
                rw [hNat] at host; dsimp only at host
                by_cases hRes : (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) = true
                · rw [hRes] at host; simp only [↓reduceIte] at host
                  exact ⟨rfl, d, c, cap, rfl, hLent, hMode, hCont, hNat, hRes, host⟩
                · have hResF : (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) = false :=
                    Bool.eq_false_iff.mpr hRes
                  rw [hResF] at host; simp only [Bool.false_eq_true, ↓reduceIte] at host
                  exact (nonrefuse _ host.symm).elim
      · have hCondF : (allLentAt d.params args && (m.metaOf ``ByteArray.emptyWithCapacity).resultMode == .owned) = false :=
          Bool.eq_false_iff.mpr hCond
        rw [hCondF] at host; simp only [Bool.false_eq_true, ↓reduceIte] at host
        exact (nonrefuse _ host.symm).elim
  · have hNe : (f == ``ByteArray.emptyWithCapacity) = false := beq_false_of_ne hName
    rw [hNe] at host; simp only [Bool.false_eq_true, ↓reduceIte] at host
    exact (nonrefuse _ host.symm).elim

end Fir.Compiler.Primitives

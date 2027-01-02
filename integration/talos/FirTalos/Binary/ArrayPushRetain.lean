module

public import FirTalos.Binary.LinkerArrayWriteFull
public import FirTalos.Binary.ArrayPushSlots
public import FirTalos.Binary.ClosureRetain
public import FirTalos.Binary.HostedIncrement
public import FirTalos.Binary.LinkerAllocBlock
public import Fir.Compiler.ArrayWriteHost
public import Fir.Compiler.ReuseBoundary

/-!
# Retained element copying for shared `Array.push`

The host finishes construction of the new array before the binary copy loop
visits it. During that loop, the destination suffix is therefore the only
region where the concrete Wasm store may lag behind the hosted memory.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushRetain

open Lean Wasm Fir.LeanIR Fir.LeanIR.Spec Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Linking FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Binary.ArrayPushSlots
open FirTalos.ResidentArrayReads

/-- State of the shared-copy retain loop. The hosted heap carries exactly the
first `k` retains, while the related complete Wasm store already has all host
payload bytes. The concrete execution agrees with that complete store outside
the not-yet-copied destination suffix. -/
def copyRetainInv (R : Store Host → Store Unit → Prop)
    (start g : Nat)
    (base : Store Host) (initial : MemoryState)
    (tables : ClosureTables) (h0 : Spec.Heap .bits32) (am : AddrMap)
    (values : List (Spec.Value .bits32)) (words : List Word32) (source : UInt32)
    (dst : UInt32) (size : Nat) (k : Nat) (actual : Wasm.Store Unit) : Prop :=
  ∃ h raw complete,
    values.length = size ∧ words.length = size ∧
    retainsList h0 (values.take k) = .ok h ∧
    incrementMany initial (words.take k) = .ok raw ∧
    MemRel true tables h raw am ∧
    StoreView start g (replaceHeap base raw) complete ∧
    R (replaceHeap base raw) complete ∧
    complete = { actual with mem := complete.mem } ∧
    complete.mem.pages = actual.mem.pages ∧
    (∀ i, i < size → ∃ w, words[i]? = some w ∧
      actual.mem.read32 (source + UInt32.ofNat headerBytes + UInt32.ofNat (4 * i)) = UInt32.ofNat w.value) ∧
    ∀ x, ¬ deferredSlotBytes dst k size x → complete.mem.bytes x = actual.mem.bytes x

/-- A successful live-header read is enough to execute the checked reference
increment in the concrete memory model. -/
theorem incrementReference_ok_of_read {s : MemoryState} {w : Word32} {hdr : Header}
    (heap : w.classify = .heap) (read : s.readLiveHeader w = .ok hdr) :
    ∃ t, incrementReference s w 1 true = .ok t := by
  obtain ⟨_, _, _, minimum, _, inside⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts s w hdr read
  have headerBound : w.value + headerBytes ≤ s.memory.size := by omega
  unfold incrementReference
  simp only [heap, read, liftMemory, Bind.bind, Except.bind]
  by_cases tag : hdr.isPromotedTag
  · refine ⟨s, ?_⟩
    simp [tag, pure, Except.pure]
  · by_cases stable : hdr.persistent || hdr.isFrozen
    · refine ⟨s, ?_⟩
      simp [tag, stable, pure, Except.pure]
    · by_cases fits : hdr.refCount.toNat + 1 ≤ stickyRefCountThreshold
      · let next : Header := { hdr with refCount := hdr.refCount + 1 }
        obtain ⟨mem, write, _⟩ := Header.write_spec s.memory w next headerBound
        refine ⟨{ s with memory := mem }, ?_⟩
        simp only [tag, stable]
        rw [ite_eq_left fits]
        change writeLiveHeader s w next = .ok { s with memory := mem }
        unfold writeLiveHeader
        rw [write]
        rfl
      · let next : Header := { hdr with refCount := frozenRefCount }
        obtain ⟨mem, write, _⟩ := Header.write_spec s.memory w next headerBound
        refine ⟨{ s with memory := mem }, ?_⟩
        simp only [tag, stable]
        rw [ite_eq_right fits]
        change writeLiveHeader s w next = .ok { s with memory := mem }
        unfold writeLiveHeader
        rw [write]
        rfl

/-- Retaining an appended sequence first retains its prefix, then its suffix. -/
private theorem exceptBind_assoc {ε α β γ : Type} (x : Except ε α)
    (f : α → Except ε β) (g : β → Except ε γ) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := by
  cases x with
  | error e => rfl
  | ok a => cases f a with
    | error e => rfl
    | ok b => rfl

theorem retainsList_append (h : Spec.Heap .bits32) (xs ys : List (Spec.Value .bits32)) :
    retainsList h (xs ++ ys) =
      (retainsList h xs).bind (fun mid => retainsList mid ys) := by
  induction xs generalizing h with
  | nil => rfl
  | cons v vs ih =>
      change (Spec.retains h v).bind
          (fun h₁ => retainsList h₁ (vs ++ ys)) =
        ((Spec.retains h v).bind (fun h₁ => retainsList h₁ vs)).bind
          (fun mid => retainsList mid ys)
      calc
        _ = (Spec.retains h v).bind
              (fun h₁ => (retainsList h₁ vs).bind
                (fun mid => retainsList mid ys)) := by
              exact congrArg (fun f => (Spec.retains h v).bind f)
                (funext fun h₁ => ih h₁)
        _ = _ := (exceptBind_assoc (Spec.retains h v)
          (fun h₁ => retainsList h₁ vs) (fun mid => retainsList mid ys)).symm

/-- Incrementing an appended word sequence first increments its prefix, then
its suffix. -/
theorem incrementMany_append (s : MemoryState) (xs ys : List Word32) :
    incrementMany s (xs ++ ys) =
      (incrementMany s xs).bind (fun mid => incrementMany mid ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons w ws ih =>
      change (incrementReference s w 1 true).bind
          (fun s₁ => incrementMany s₁ (ws ++ ys)) =
        ((incrementReference s w 1 true).bind
          (fun s₁ => incrementMany s₁ ws)).bind
          (fun mid => incrementMany mid ys)
      calc
        _ = (incrementReference s w 1 true).bind
              (fun s₁ => (incrementMany s₁ ws).bind
                (fun mid => incrementMany mid ys)) := by
              exact congrArg (fun f => (incrementReference s w 1 true).bind f)
                (funext fun s₁ => ih s₁)
        _ = _ := (exceptBind_assoc (incrementReference s w 1 true)
          (fun s₁ => incrementMany s₁ ws) (fun mid => incrementMany mid ys)).symm

/-- Extend the concrete increment model by the same next word. -/
theorem incrementMany_prefix_succ {s raw : MemoryState} {words : List Word32} {k : Nat}
    (runPrefix : incrementMany s (words.take k) = .ok raw)
    (inside : k < words.length) {w : Word32} (word : words[k]? = some w)
    {next : MemoryState} (run : incrementReference raw w 1 true = .ok next) :
    incrementMany s (words.take (k + 1)) = .ok next := by
  have valueEq : words[k] = w := by
    have at_ := List.getElem?_eq_getElem inside
    rw [word] at at_
    exact (Option.some.inj at_).symm
  have take : words.take (k + 1) = words.take k ++ [w] := by
    calc
      words.take (k + 1) = words.take k ++ [words[k]] :=
        List.take_succ_eq_append_getElem inside
      _ = words.take k ++ [w] := by rw [valueEq]
  calc
    incrementMany s (words.take (k + 1)) =
        (incrementMany s (words.take k)).bind
          (fun mid => incrementMany mid [w]) := by
            rw [take, incrementMany_append]
    _ = .ok next := by
      rw [runPrefix]
      change incrementMany raw [w] = .ok next
      change (incrementReference raw w 1 true).bind (fun s₁ => .ok s₁) = .ok next
      rw [run]
      rfl

/-- A value in a successfully retained prefix remains a legal single retain
when its source cell was live. -/
theorem retains_ok_of_live_prefix {h0 h : Spec.Heap .bits32}
    {vs : List (Spec.Value .bits32)} {w : Word32} {v : Spec.Value .bits32}
    {am : AddrMap} (hPrefix : retainsList h0 vs = .ok h)
    (object : SpecObjectRel am w v) (alive : LiveValue h0 v) :
    ∃ h', Spec.retains h v = .ok h' := by
  cases object with
  | tagged payload bound =>
      refine ⟨h, ?_⟩
      dsimp [Spec.retains, Spec.ensure]
      rfl
  | erased =>
      refine ⟨h, ?_⟩
      dsimp [Spec.retains, Spec.ensure]
      rfl
  | heap l addr mapped isHeap =>
      have points : pointsTo (Value.object (ObjectRef.heap l) : Value .bits32) l := by
        simp [pointsTo, Value.loc?]
      obtain ⟨c, cell, cellLive⟩ := alive l points
      obtain ⟨d, cell', live', _, _, _⟩ := retainsList_preserveCell hPrefix cell
      refine ⟨h.setIfInBounds l (d.retain 1), ?_⟩
      have dLive : d.live = true := live'.trans cellLive
      have hLive : Spec.live h l = .ok d := by
        simp only [Spec.live, Spec.need, Spec.ensure, cell', dLive,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
        rfl
      simp only [Spec.retains, Spec.ensure, hLive, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
      rfl

/-- Extend a successful retained prefix by the value at its next slot. -/
theorem retainsList_prefix_succ {h0 h : Spec.Heap .bits32}
    {values : List (Spec.Value .bits32)} {k : Nat}
    (runPrefix : retainsList h0 (values.take k) = .ok h)
    (inside : k < values.length) {v : Spec.Value .bits32}
    (value : values[k]? = some v) {am : AddrMap} {w : Word32}
    (object : SpecObjectRel am w v) (alive : LiveValue h0 v) :
    ∃ h', retainsList h0 (values.take (k + 1)) = .ok h' ∧ Spec.retains h v = .ok h' := by
  obtain ⟨h', one⟩ := retains_ok_of_live_prefix runPrefix object alive
  have valueEq : values[k] = v := by
    have at_ := List.getElem?_eq_getElem inside
    rw [value] at at_
    exact (Option.some.inj at_).symm
  have take : values.take (k + 1) = values.take k ++ [v] := by
    calc
      values.take (k + 1) = values.take k ++ [values[k]] :=
        List.take_succ_eq_append_getElem inside
      _ = values.take k ++ [v] := by rw [valueEq]
  have run : retainsList h0 (values.take (k + 1)) = .ok h' := by
    calc
      retainsList h0 (values.take (k + 1)) =
          (retainsList h0 (values.take k)).bind
            (fun mid => retainsList mid [v]) := by
              rw [take, retainsList_append]
      _ = .ok h' := by
        rw [runPrefix]
        change retainsList h [v] = .ok h'
        change (Spec.retains h v).bind (fun h₁ => .ok h₁) = .ok h'
        rw [one]
        rfl
  exact ⟨h', run, one⟩

/-- The zero-iteration invariant is the complete hosted allocation, with its
destination payload deferred from the concrete Wasm store. -/
theorem inv_zero {R : Store Host → Store Unit → Prop} {start g : Nat}
    {base : Store Host} {initial : MemoryState}
    {tables : ClosureTables} {h0 : Spec.Heap .bits32} {am : AddrMap}
    {values : List (Spec.Value .bits32)} {words : List Word32} {source dst : UInt32}
    {size : Nat} {actual complete : Wasm.Store Unit}
    (hValues : values.length = size) (hWords : words.length = size)
    (hMem : MemRel true tables h0 initial am)
    (hView : StoreView start g (replaceHeap base initial) complete)
    (hR : R (replaceHeap base initial) complete)
    (hComplete : complete = { actual with mem := complete.mem })
    (hPages : complete.mem.pages = actual.mem.pages)
    (hSourceSlots : ∀ i, i < size → ∃ w, words[i]? = some w ∧
      actual.mem.read32 (source + UInt32.ofNat headerBytes + UInt32.ofNat (4 * i)) = UInt32.ofNat w.value)
    (hFrame : ∀ x, ¬ deferredSlotBytes dst 0 size x → complete.mem.bytes x = actual.mem.bytes x) :
    copyRetainInv R start g base initial tables h0 am values words source dst size 0 actual := by
  refine ⟨h0, initial, complete, hValues, hWords, ?_, ?_, hMem, hView, hR, hComplete, hPages, hSourceSlots, hFrame⟩
  · simp [retainsList]
  · simp [incrementMany]

end FirTalos.Binary.ArrayPushRetain

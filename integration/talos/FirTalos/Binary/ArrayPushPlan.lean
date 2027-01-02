module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.ArrayPushInit
public import FirTalos.Binary.RuntimeHeadroomRelease
import all FirTalos.Binary.RuntimeHeadroomRelease

/-! # Inverting the actual Array.push host

The proofs classify a reply by the successful operations of the existing
host. Both copying branches give the exact allocation equation and preserve
the allocator cursor thereafter. For exhaustion we recover the linked
allocator's failure condition, including the absence of a reusable block.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushPlan

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Resident.Reuse
open FirTalos.Binary.ArrayPushInit
open private deleteIn_cursor from FirTalos.Binary.RuntimeHeadroomRelease

variable {s t : MemoryState} {source val : Word32} {hdr : Header}
    {words : Array Word32} {excl : Bool} {world : Nat}

private theorem incrementMany_cursor {ws : List Word32}
    (ok : incrementMany s ws = .ok t) : t.heapCursor = s.heapCursor := by
  induction ws generalizing s with
  | nil => cases ok; rfl
  | cons w ws ih =>
    simp only [incrementMany, Bind.bind, Except.bind] at ok
    cases inc : incrementReference s w 1 true with
    | error err => rw [inc] at ok; cases ok
    | ok u =>
      rw [inc] at ok
      exact (ih ok).trans (incrementReference_cursor_eq inc)

private theorem consume_cursor (s : MemoryState) (source : Word32) :
    (consumeSharedHost s source).heapCursor = s.heapCursor := by
  unfold consumeSharedHost
  repeat' split
  all_goals first | rfl | exact writeLiveHeader_cursor (by assumption)

/-- Proof of the fate of the old array on the two allocating paths. -/
inductive Transfer (source : Word32) (words : Array Word32) (t : MemoryState)
    (blocks : ReleasedBlockIndex) : Bool → MemoryState → Prop where
  | exclusive {u : MemoryState} {rest : ReleasedBlockIndex} :
      deleteIn (t, blocks) source = .ok (u, rest) →
      Transfer source words t blocks true { u with released := rest }
  | shared {u : MemoryState} :
      incrementMany { t with released := blocks } words.toList = .ok u →
      Transfer source words t blocks false (consumeSharedHost u source)

theorem Transfer.cursor {blocks : ReleasedBlockIndex} (action : Transfer source words t blocks excl s) :
    s.heapCursor = t.heapCursor := by
  cases action with
  | exclusive retired =>
    have moved := deleteIn_cursor retired
    exact moved
  | shared inc =>
    have moved := incrementMany_cursor inc
    exact (consume_cursor ..).trans moved

/-- Exhaustion is possible only when the fast in-place path did not apply. -/
inductive Outcome (s : MemoryState) (source val : Word32) (words : Array Word32)
    (hdr : Header) (world : Nat) : Bool → TargetReply → Prop where
  | inPlace {t : MemoryState} :
      hdr.aux1 < hdr.aux2 → pushResidentArrayElementInPlaceRaw s source val = .ok t →
      Outcome s source val words hdr world true (.ok (.word32 source) t world none)
  | copy {excl : Bool} {t u : MemoryState} {blocks : ReleasedBlockIndex} {dst : Word32} :
      (excl = true → ¬ hdr.aux1 < hdr.aux2) →
      allocateIn (allocateResidentArray · (words.push val) (2 * (hdr.aux1.toNat + 1)))
        s.released s = .ok (t, blocks, dst) →
      Transfer source words t blocks excl u →
      Outcome s source val words hdr world excl (.ok (.word32 dst) u world none)
  | full {excl : Bool} {e : ExhaustionWitness} :
      (excl = true → ¬ hdr.aux1 < hdr.aux2) →
      (∀ limit, OutOfSpace s limit (2 * (hdr.aux1.toNat + 1))) →
      Outcome s source val words hdr world excl (.exhausted e)
  | refuse {excl : Bool} {msg : String} : Outcome s source val words hdr world excl (.refuse msg)

/-- Classify a push operation, using exactly the header and element reads
supplied by the live array relation. -/
theorem outcome {mem : Wasm.Mem} {desc : ClosureDescriptorTable}
    (free : FreeLists mem s.heapCursor s.released)
    (read : s.readLiveHeader source = .ok hdr) (kind : hdr.kind = .opaque)
    (loads : readArrayWords s source hdr.aux1.toNat = some words)
    (size : words.size = hdr.aux1.toNat) :
    Outcome s source val words hdr world excl
      (execWriteHost desc s world (.push (.word32 source) (.word32 val) excl)) := by
  have shape : arrayHeaderSizes s source = some (hdr.aux1.toNat, hdr.aux2.toNat) := by
    simp [arrayHeaderSizes, read, kind]
  have fits : (words.push val).size ≤ 2 * (hdr.aux1.toNat + 1) := by
    rw [Array.size_push, size]
    omega
  rw [execWriteHost, shape]
  dsimp only
  split
  · next room =>
    obtain ⟨rfl, lt⟩ := Bool.and_eq_true _ _ |>.mp room
    split
    · exact .inPlace (of_decide_eq_true lt) (by assumption)
    · exact .refuse
  · next noRoom =>
    have full : excl = true → ¬ hdr.aux1 < hdr.aux2 := by
      intro yes lt
      have small : hdr.aux1.toNat < hdr.aux2.toNat := lt
      exact noRoom (by simp [yes, small])
    rw [loads]
    dsimp only
    cases excl with
    | true =>
      simp only [↓reduceIte]
      split
      · next t blocks dst alloc =>
        split
        · exact .copy full alloc (.exclusive (by assumption))
        · exact .refuse
      · next e error =>
        split
        · next lack => exact .full full fun _ => outOfSpace_of_failed fits free lack error
        · exact .refuse
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, placeSharedArray]
      split
      · next t blocks dst alloc =>
        split
        · exact .copy full alloc (.shared (by assumption))
        · exact .refuse
      · next e error =>
        split
        · next lack => exact .full full fun _ => outOfSpace_of_failed fits free lack error
        · exact .refuse

end FirTalos.Binary.ArrayPushPlan

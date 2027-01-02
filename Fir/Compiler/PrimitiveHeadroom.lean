module

public import Fir.Compiler.PrimitiveTable
public import Fir.Compiler.PrimitiveString
public import Fir.Compiler.PrimitiveHost
public import Fir.Compiler.HeapHeadroom
public import Fir.Wasm.Concrete.NatShortDivision
import all Init.Prelude

@[expose] public section

set_option autoImplicit false

/-!
# A host that allocates must sometimes run out of memory

On a full 32-bit heap, any related host answering `Nat.pow 2 y` (for `y ≥ 9984`)
must exhaust memory (`pow_must_exhaust_on_full_heap`). Under the headroom-conditioned
`Contract.Frugal`, the whole-table host `leafHost` is both related and frugal
(`pow_has_frugal_host`), resolving `FIR-BUG-contract-frugal-host-allocating-primitive`.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

theorem limbs_lt {mem : LinearMemory} {base count : Nat} : ∀ {index n : Nat},
    readNaturalLimbs mem base index count = .ok n → n < UInt64.size ^ count := by
  induction count with
  | zero => intro index n ok; cases ok; decide
  | succ count ih =>
    intro index n ok
    unfold readNaturalLimbs at ok
    simp only [bind, Except.bind] at ok
    split at ok
    · cases ok
    · next limb _ =>
      split at ok
      · cases ok
      · next rest read =>
        cases ok
        have a := limb.toNat_lt_size
        have b := ih read
        rw [Nat.pow_succ']
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right a _) (by
          rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ b)

theorem limbs_exists (n : Nat) : ∃ x : Nat, (naturalLimbs x).length = n + 1 :=
  ⟨2 ^ (64 * n), by rw [NatShortDivision.limb_count, Nat.log2_two_pow]; omega⟩

/-- One live number can fill the address space after the reserved prefix. -/
theorem full_heap (tables : ClosureTables) :
    ∃ (x : Nat) (mem : MemoryState) (am : AddrMap) (a : Word32),
    (naturalLimbs x).length = 536870780 ∧ am 0 = some a ∧ a.value = 1024 ∧
    LiveMappedHeapRel tables #[{ object := .natural x }] mem am := by
  obtain ⟨x, len⟩ := limbs_exists 536870779
  have big : Impure.maxTaggedPayload < x := by
    have low := Nat.log2_le_self x
    rw [NatShortDivision.limb_count] at len
    have : Impure.maxTaggedPayload = 2147483647 := rfl
    omega
  have room : (Payload.natural x).bytes ≤ wordModulus - MemoryState.initial.heapCursor := by
    rw [Payload.bytes, naturalAllocationBytes, ite_eq_right (Nat.not_le_of_lt big), len]
    decide
  obtain ⟨t, a, ok⟩ := Payload.enough _ (HeapRel.initial (tables := tables)) room
  have start : a.value = 1024 := by
    obtain ⟨_, _, _, alloc, _, _⟩ := allocateNatural_heap_decompose _ t x a big ok
    exact MemoryState.initial_frontierInvariant.allocateObject_address alloc
  obtain ⟨h', v, m', source, _, rel, val⟩ := Payload.success _ (HeapRel.initial (tables := tables)) ok
  simp only [Payload.source, Spec.literal,
    show ¬ x ≤ WordSize.bits32.maxTaggedPayload from Nat.not_le_of_lt big, ↓reduceIte] at source
  cases source
  have map : m' 0 = some a := by
    cases val with
    | heap _ _ map _ => exact map
  refine ⟨x, t, m', a, len, map, start, rel, fun l addr map => ?_⟩
  have lt : l < 1 := rel.domainBound l addr map
  have : l = 0 := Nat.lt_one_iff.mp lt
  subst this
  exact ⟨{ object := .natural x }, rfl, rfl⟩

/-- A heap that holds the full number has no room for a number of 156 limbs. -/
theorem no_room {tables : ClosureTables} {x : Nat} {mem : MemoryState} {am : AddrMap}
    {a b : Word32} {n : Nat} (len : (naturalLimbs x).length = 536870780)
    (first : am 0 = some a) (start : a.value = 1024) (second : am 1 = some b)
    (large : UInt64.size ^ 156 ≤ n)
    (rel : HeapRel tables #[{ object := .natural x }, { object := .natural n }] mem am) : False := by
  obtain ⟨a', ma, _, ha, ra, _, _, oa⟩ := rel.live 0 { object := .natural x } rfl rfl
  obtain ⟨b', mb, _, hb, rb, _, _, ob⟩ := rel.live 1 { object := .natural n } rfl rfl
  rw [first] at ma
  rw [second] at mb
  cases ma
  cases mb
  have apart := rel.disjoint 0 1 _ _ a b ha hb (by decide) rfl rfl rfl rfl first second ra rb
  simp only [ObjectRel] at oa ob
  have sizeA := oa.2.2.1
  have sizeB := ob.2.2.1
  have pos : 0 < x := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    rw [NatShortDivision.limb_count] at len
    simp at len
  have filled : (naturalLimbs x).length - 1 < ha.aux1.toNat :=
    (Nat.pow_lt_pow_iff_right (by decide)).mp
      (Nat.lt_of_le_of_lt (naturalLimbs_pow_bounds x pos).1 (limbs_lt oa.2.2.2))
  have count : 156 < hb.aux1.toNat := by
    have lt := limbs_lt ob.2.2.2
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt large lt)
  have := b.isLt
  simp only [len, headerBytes, naturalLimbBytes, wordModulus] at *
  omega

/-- `2 ^ y`, for any declaration of `Nat.pow`. -/
def powRequest (y : Nat) (small : y ≤ WordSize.bits32.maxTaggedPayload) (params : Array Spec.Param) (attr : ExternAttrData) (publicIO : Bool) : Request .bits32 where
  name := ``Nat.pow
  params := params
  result := .tobject
  args := #[.object (.tagged 2 (by decide)), .object (.tagged y small)]
  publicIO := publicIO
  attr := attr

theorem nat_pow_leaf (x y : Nat) (hx : x ≤ WordSize.bits32.maxTaggedPayload)
    (hy : y ≤ WordSize.bits32.maxTaggedPayload) (big : ¬ x ^ y ≤ WordSize.bits32.maxTaggedPayload) :
    fn2 Nat.pow [.tagged x hx, .tagged y hy] = some (.leaf (.natural (x ^ y))) := by
  change some (Leaf.give (x ^ y)) = _
  exact congrArg some (dite_eq_right big)

theorem pow_answer {y small params attr publicIO} (large : 31 ≤ y) (h : Heap .bits32) (w : Nat) :
    scalarPrimitives.meaning (powRequest y small params attr publicIO) h w =
      .ok (.object (.heap h.size)) (h.push { object := .natural (2 ^ y) }) w := by
  have lent : allLent params (powRequest y small params attr publicIO).args = true := by
    rcases params with ⟨_ | ⟨p, _ | ⟨q, ps⟩⟩⟩ <;> simp [allLent, powRequest, Value.loc?]
  have big : ¬ 2 ^ y ≤ WordSize.bits32.maxTaggedPayload := by
    have lt : WordSize.bits32.maxTaggedPayload < 2 ^ 31 := by decide
    exact Nat.not_le.mpr (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) large))
  have fine : answerable (.leaf (.natural (2 ^ y))) = true := decide_eq_true (Nat.lt_of_not_le big)
  have read : contents h (powRequest y small params attr publicIO).args =
      some [.tagged 2 (by decide), .tagged y small] := rfl
  have run : (do (← leafTable ``Nat.pow) [.tagged 2 (by decide), .tagged y small]) =
      some (Content.leaf (.natural (2 ^ y))) := nat_pow_leaf 2 y (by decide) small big
  change leafMeaning (fun args => do (← leafTable ``Nat.pow) args) (powRequest y small params attr publicIO) h w = _
  unfold leafMeaning
  rw [read]
  rw [show allLent (powRequest y small params attr publicIO).params (powRequest y small params attr publicIO).args = true from lent]
  simp only [Option.bind_some]
  rw [run]
  simp only [fine]
  rfl

set_option exponentiation.threshold 10000 in
/-- A host that answers `Nat.pow` as Lean defines it must sometimes run out of
memory on a full 32-bit heap. -/
theorem pow_must_exhaust_on_full_heap {m : Spec.Module} {tables : ClosureTables}
    {src : ExternalOracle .bits32} {tgt : TargetOracle} {y small params attr publicIO}
    (large : 9984 ≤ y)
    (wf : (powRequest y small params attr publicIO).wellFormed m)
    (meaning : ∀ h w, src (powRequest y small params attr publicIO) h w =
      scalarPrimitives.meaning (powRequest y small params attr publicIO) h w)
    (related : OracleRel m (HeapRel tables) src tgt) :
    ∃ (h : Heap .bits32) (mem : MemoryState) (am : AddrMap) (args : Array ConcreteValue)
      (e : ExhaustionWitness),
      LiveMappedHeapRel tables h mem am ∧
      TraceRel (SpecValueRel am) args (powRequest y small params attr publicIO).args ∧
      tgt (powRequest y small params attr publicIO).name args mem 0 = .exhausted e := by
  obtain ⟨x, mem, am, a, len, first, start, rel⟩ := full_heap tables
  let args : Array ConcreteValue := #[.word32 (Word32.encodeImmediate 2 (by decide)),
    .word32 (Word32.encodeImmediate y small)]
  have values : TraceRel (SpecValueRel am) args (powRequest y small params attr publicIO).args := by
    refine ⟨rfl, fun i lt _ => ?_⟩
    have : i = 0 ∨ i = 1 := by simp [args] at lt; omega
    rcases this with rfl | rfl
    · exact .tagged 2 _
    · exact .tagged y _
  have reply := related _ _ mem am args 0 wf (by cases publicIO <;> rfl) (rel.args values) rel.1 values
  rw [meaning, pow_answer (Nat.le_trans (by decide) large)] at reply
  rcases reply with ⟨e, out⟩ | ⟨_, mem', am', ev, _, _, ext, rel', val, _⟩
  · exact ⟨#[{ object := .natural x }], mem, am, args, e, rel, values, out⟩
  · cases val with
    | heap _ b map _ =>
      exact False.elim (no_room (n := 2 ^ y) len (ext _ _ first) start map (by
        rw [show UInt64.size ^ 156 = 2 ^ (64 * 156) from (Nat.pow_mul 2 64 156).symm]
        exact Nat.pow_le_pow_right (by decide) large) rel')

/-- Under the headroom-conditioned `Contract.Frugal`, every module (including
one declaring allocating primitives such as `Nat.pow`) admits a related, frugal
host for the full `scalarPrimitives` table. -/
theorem pow_has_frugal_host (m : Spec.Module) (tables : ClosureTables) :
    ∃ src tgt,
      Hosts m scalarPrimitives (HeapRel tables) src tgt ∧
      Frugal m (HeapRel tables) src tgt :=
  ⟨_, _, scalar_hosts (tables := tables) m, scalar_frugal (tables := tables) m⟩

end Fir.Compiler.Primitives

module

public import FirTalos.Binary.ExternalOracleBridge

/-!
# Typed scalar lanes

A lane relation can identify a scalar by its type. Typed source results rule
out another scalar with the same raw bits in a different lane.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords

open Lean Fir.LeanIR Fir.LeanIR.Spec
open Fir.Compiler.Primitives
open Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap

private theorem scalar_rel_lane {am : AddrMap} {c : ConcreteValue}
    {y : Spec.ScalarValue .bits32}
    (rel : SpecValueRel am c (.scalar y)) : c = lane y := by
  cases rel <;> rfl

private def concreteLaneBits : ConcreteValue → Nat
  | .word32 word => word.value
  | .word64 value => value.toNat
  | .float32 bits => bits.toNat
  | .float64 bits => bits.toNat

private theorem lane_bits (x : Spec.ScalarValue .bits32) :
    concreteLaneBits (lane x) = x.bits := by
  cases x <;> simp [concreteLaneBits, lane, Spec.ScalarValue.bits,
    Word32.ofUInt8_value, Word32.ofUInt16_value, Word32.ofUInt32_value]
  rfl

private theorem scalar_ext {x y : Spec.ScalarValue .bits32}
    (types : x.type = y.type) (bits : x.bits = y.bits) : x = y := by
  cases x <;> cases y <;> simp [Spec.ScalarValue.type] at types
  all_goals
    first
    | exact congrArg Spec.ScalarValue.uint8
        (UInt8.toNat_inj.mp (by simpa [Spec.ScalarValue.bits] using bits))
    | exact congrArg Spec.ScalarValue.uint16
        (UInt16.toNat_inj.mp (by simpa [Spec.ScalarValue.bits] using bits))
    | exact congrArg Spec.ScalarValue.uint32
        (UInt32.toNat_inj.mp (by simpa [Spec.ScalarValue.bits] using bits))
    | exact congrArg Spec.ScalarValue.uint64
        (UInt64.toNat_inj.mp (by simpa [Spec.ScalarValue.bits] using bits))
    | exact congrArg Spec.ScalarValue.usize
        (BitVec.eq_of_toNat_eq (by simpa [Spec.ScalarValue.bits] using bits))
    | exact congrArg Spec.ScalarValue.float32
        (UInt32.toNat_inj.mp (by simpa [Spec.ScalarValue.bits] using bits))
    | exact congrArg Spec.ScalarValue.float
        (UInt64.toNat_inj.mp (by simpa [Spec.ScalarValue.bits] using bits))

private theorem lane_injective {x y : Spec.ScalarValue .bits32}
    (types : x.type = y.type) (equal : lane x = lane y) : x = y := by
  apply scalar_ext types
  have bits := congrArg concreteLaneBits equal
  simpa only [lane_bits] using bits

theorem scalar_of_lane {x : Spec.ScalarValue .bits32} {v : Spec.Value .bits32} {am : AddrMap}
    (typed : v.matchesType (.scalar x.type) = true)
    (rel : SpecValueRel am (lane x) v) : v = .scalar x := by
  cases v with
  | object obj =>
      cases obj <;> cases x <;> contradiction
  | erased =>
      cases x <;> contradiction
  | scalar y =>
      have types : x.type = y.type := by
        cases x <;> cases y <;> first
        | rfl
        | contradiction
      have equal : lane x = lane y := scalar_rel_lane rel
      have same := lane_injective types equal
      cases same
      rfl

private theorem observeScalarList (h : Spec.Heap .bits32) :
    ∀ (vs : List (Spec.Value .bits32)),
      (∀ v ∈ vs, ∃ x, v = .scalar x) →
      ∃ xs, vs.mapM (Spec.observe h) = .ok xs
  | [], _ => ⟨[], rfl⟩
  | v :: vs, all => by
      obtain ⟨x, hv⟩ := all v (by simp)
      subst v
      obtain ⟨xs, rest⟩ := observeScalarList h vs (fun u mem => all u (by simp [mem]))
      refine ⟨.scalar x :: xs, ?_⟩
      simp [Spec.observe, Spec.observeAt, rest, Bind.bind, Except.bind]
      rfl

theorem observe_scalars {args : Array (Spec.Value .bits32)}
    (scalars : ∀ v ∈ args, ∃ x, v = .scalar x) (h : Spec.Heap .bits32) :
    ∃ xs, args.mapM (Spec.observe h) = .ok xs := by
  have listScalars : ∀ v ∈ args.toList, ∃ x, v = .scalar x := by
    intro v mem
    exact scalars v (Array.mem_toList_iff.mp mem)
  obtain ⟨xs, observed⟩ := observeScalarList h args.toList listScalars
  refine ⟨xs.toArray, ?_⟩
  rw [Array.mapM_eq_mapM_toList, observed]
  simp

end FirTalos.Binary.ExternalWords

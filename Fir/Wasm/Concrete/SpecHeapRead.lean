module

public import Fir.Wasm.Concrete.SpecHeapAlloc
public import Fir.Wasm.Concrete.SpecHeapOwned

/-!
# Payload reads from live Wasm32 objects

The relation on a live cell supplies each check of the production decoder.
In particular a heap box preserves its actual kind and all its bits, even
for floating point values.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR Fir.Compiler

variable {tables : ClosureTables} {s : MemoryState} {m : AddrMap}
  {a : Word32} {c : Spec.HeapCell .bits32} {h : Spec.Heap .bits32}
  {l : Spec.Location}

private theorem HeapRel.payload (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c) :
    a.classify = .heap ∧ ∃ hdr, s.readLiveHeader a = .ok hdr ∧ ObjectRel tables s m a hdr c := by
  cases val with
  | heap _ _ map heap =>
    obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
    obtain ⟨hdr, read, _, _, obj⟩ := rel.at_live atCell alive map
    exact ⟨heap, hdr, read, obj⟩

theorem HeapRel.read_string (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    {str : String} (string : c.object = .string str) :
    readStringPayload s a = .ok (stringUtf8Bytes str) := by
  obtain ⟨heap, hdr, read, obj⟩ := rel.payload val live
  simp only [ObjectRel, string] at obj
  obtain ⟨kind, mark, len, _, u, v, fit, data⟩ := obj
  have bytes := readStringBytes_of_byteAt s.memory a.value 0 (stringUtf8Bytes str) data
  simp [readStringPayload, heap, read, liftMemory, bind, Except.bind, kind, mark,
    u, v, len, fit, bytes, show (ObjectKind.string == .string) = true from rfl]

theorem HeapRel.read_natural (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    {n : Nat} (nat : c.object = .natural n) : readNatural s a = .ok n := by
  obtain ⟨heap, hdr, read, obj⟩ := rel.payload val live
  simp only [ObjectRel, nat] at obj
  obtain ⟨kind, mark, _, limbs⟩ := obj
  simp [readNatural, heap, read, liftMemory, bind, Except.bind, kind, mark, limbs,
    show (ObjectKind.natural == .natural) = true from rfl]

theorem HeapRel.read_integer (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    {n : Int} (int : c.object = .integer n) : readInteger s a = .ok n := by
  obtain ⟨heap, hdr, read, obj⟩ := rel.payload val live
  simp only [ObjectRel, int] at obj
  obtain ⟨kind, mark, sign, zero, pos, size, limbs⟩ := obj
  cases n <;>
    simp [readInteger, heap, read, liftMemory, bind, Except.bind, kind, mark, sign,
      zero, pos, size, limbs, integerMagnitude, integerSign, integerOfSignMagnitude,
      pure, Except.pure, show (ObjectKind.integer == .integer) = true from rfl] <;> rfl

theorem HeapRel.read_box (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    {x : Spec.ScalarValue .bits32} (box : c.object = .boxed x) (expected : BoxedScalarKind) :
    readBoxedScalar s expected a = .ok (boxInput x) := by
  obtain ⟨heap, hdr, read, obj⟩ := rel.payload val live
  simp only [ObjectRel, box] at obj
  obtain ⟨kind, code, width, u, v, size, p, payload, bits⟩ := obj
  have eq := UInt64.toNat_inj.mp (bits.trans (boxInput_bits x).symm)
  rw [eq] at payload
  rw [← boxInput_kind] at code width
  simp [readBoxedScalar, heap, read, liftMemory, bind, Except.bind, kind, readHeapBoxedScalar,
    code, width, u, v, size, payload, pure, Except.pure,
    show (ObjectKind.boxed == .boxed) = true from rfl]

/-- Unboxing uses the requested kind for a tagged immediate. Heap reads
decode the stored kind. The source check must succeed in either case. -/
theorem HeapRel.unbox (rel : HeapRel tables h s m)
    {v : Spec.Value .bits32} {ty : ScalarType} {x : Spec.ScalarValue .bits32}
    (val : SpecValueRel m (.word32 a) v) (ok : Spec.unbox h v ty = .ok x) :
    readBoxedScalar s (scalarKind ty) a = .ok (boxInput x) := by
  cases val with
  | tagged p bound =>
    by_cases tag : ty.boxIsTagged .bits32 && decide (p < 256 ^ ty.byteWidth .bits32)
    · simp only [Spec.unbox, Spec.ensure, tag, ↓reduceIte, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at ok
      subst x
      have small := (Bool.and_eq_true _ _).mp tag |>.1
      rw [readBoxedScalar, classify_encodeImmediate_bits32]
      cases ty <;> first | cases small | skip
      all_goals
        simp [scalarKind, BoxedScalarKind.allowsTaggedRepresentation, Spec.ScalarValue.ofBits,
          decode_encodeImmediate_bits32, BoxedScalar.ofPayload, boxInput, pure, Except.pure]
    · simp [Spec.unbox, Spec.ensure, tag, bind, Except.bind] at ok
  | heap l a map heap =>
    cases live : Spec.live h l with
    | error err => simp [Spec.unbox, live, bind, Except.bind] at ok
    | ok c =>
      cases obj : c.object <;> simp only [Spec.unbox, live, bind, Except.bind, obj] at ok
      case boxed y =>
        by_cases same : y.type == ty
        · simp [Spec.ensure, same, pure, Except.pure] at ok
          subst x
          exact rel.read_box (.heap l a map heap) live obj _
        · simp [Spec.ensure, same] at ok
      all_goals cases ok
  | _ => cases ok

end Fir.Wasm.Concrete.SpecHeap

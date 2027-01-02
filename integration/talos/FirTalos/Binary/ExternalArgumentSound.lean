module

public import FirTalos.Binary.ExternalArgumentBounds

/-!
# Physical bounds from external parameter types

A well-formed request has already bound its arguments to the declared
parameters. The proof follows this binding and the corresponding concrete
value relation at the same index.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalOracleBridge

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Wasm.Concrete

def DeclaredBounds (mod : Spec.Module) (limit : Name → Option Nat) : Prop :=
  ∀ n d, mod.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    ∀ k, limit n = some k → ∀ p ∈ d.params,
      (ImpureType.ofExpr? p.type = some (.scalar .uint8) ∧ 256 ≤ k) ∨
      (ImpureType.ofExpr? p.type = some (.scalar .uint16) ∧ 65536 ≤ k)

private theorem checked_scalar {t : ScalarType} {v w : Spec.Value .bits32}
    (checked : Spec.checkedValue v (.scalar t) = .ok w) :
    v.matchesType (.scalar t) = true := by
  change (do
    Spec.ensure .fir (v.matchesType (.scalar t))
    pure v) = .ok w at checked
  cases h : v.matchesType (.scalar t) with
  | false => simp [Spec.ensure, h] at checked
  | true => rfl

private theorem rel_u8_lane {am : AddrMap} {concrete : ConcreteValue}
    {v : Spec.Value .bits32} (rel : SpecValueRel am concrete v)
    (typed : v.matchesType (.scalar .uint8) = true) :
    ∃ x, concrete = .word32 (Word32.ofUInt8 x) := by
  cases rel with
  | uint8 x => exact ⟨x, rfl⟩
  | _ => cases typed

private theorem rel_u16_lane {am : AddrMap} {concrete : ConcreteValue}
    {v : Spec.Value .bits32} (rel : SpecValueRel am concrete v)
    (typed : v.matchesType (.scalar .uint16) = true) :
    ∃ x, concrete = .word32 (Word32.ofUInt16 x) := by
  cases rel with
  | uint16 x => exact ⟨x, rfl⟩
  | _ => cases typed

theorem boundedArgs_valid {m : Spec.Module} {limit : Name → Option Nat}
    (narrow : DeclaredBounds m limit) :
    ValidGuard m (boundedArgs limit) := by
  intro q am args wellFormed related
  obtain ⟨notPanic, d, found, isExtern, paramsEq, _resultType,
    _public, _mode, env, bound⟩ := wellFormed
  cases hLimit : limit q.name with
  | none => simp [boundedArgs, hLimit]
  | some k =>
      have narrowDecl := narrow q.name d found q.attr isExtern k hLimit
      have bindTyped := Spec.RC.bindParams_typed bound
      have paramSize : q.params.size = q.args.size := bindTyped.1
      have argsSize : args.size = q.args.size := related.1
      simp only [boundedArgs, hLimit]
      apply Array.all_eq_true'.2
      intro concrete concreteMem
      obtain ⟨i, iBound, concreteEq⟩ := Array.mem_iff_getElem.mp concreteMem
      have sourceBound : i < q.args.size := by omega
      have paramBound : i < q.params.size := by omega
      let p := q.params[i]'paramBound
      let v := q.args[i]'sourceBound
      have pMem : p ∈ d.params := by
        rw [← paramsEq]
        exact Array.getElem_mem paramBound
      have zipped : (p, v) ∈ q.params.toList.zip q.args.toList := by
        apply List.mem_iff_getElem.mpr
        refine ⟨i, ?_, ?_⟩
        · rw [List.length_zip, Array.length_toList, Array.length_toList]
          omega
        · simp [List.getElem_zip, p, v, Array.getElem_toList]
      obtain ⟨t, checkedValue, typeEq, checked⟩ := bindTyped.2 (p, v) zipped
      have narrowParam := narrowDecl p pMem
      have relatedAt : SpecValueRel am concrete v := by
        rw [← concreteEq]
        exact related.2 i iBound sourceBound
      rcases narrowParam with ⟨declared, kBound⟩ | ⟨declared, kBound⟩
      · have tEq : t = .scalar .uint8 := Option.some.inj (typeEq.symm.trans declared)
        subst t
        have typed : v.matchesType (.scalar .uint8) = true := checked_scalar checked
        obtain ⟨x, concreteEq'⟩ := rel_u8_lane relatedAt typed
        rw [concreteEq']
        have xBound : x.toNat < 256 := by simpa using x.toNat_lt
        have hlt : x.toNat < k := by omega
        simp [Word32.ofUInt8_value, hlt]
      · have tEq : t = .scalar .uint16 := Option.some.inj (typeEq.symm.trans declared)
        subst t
        have typed : v.matchesType (.scalar .uint16) = true := checked_scalar checked
        obtain ⟨x, concreteEq'⟩ := rel_u16_lane relatedAt typed
        rw [concreteEq']
        have xBound : x.toNat < 65536 := by simpa using x.toNat_lt
        have hlt : x.toNat < k := by omega
        simp [Word32.ofUInt16_value, hlt]

end FirTalos.Binary.ExternalOracleBridge

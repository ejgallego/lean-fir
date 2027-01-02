module

public import Fir.Wasm.RuntimeOpLaws
public import Fir.Wasm.ValidateLaws
meta import Lean
import Fir.LeanIR.CoreBodies

/-! # The equality test of instructions and functions is equality -/

@[expose] public section

namespace Fir.Wasm
open Lean

local instance : LawfulBEq FVarId :=
  Fir.LeanIR.CoreBodies.fvarId_lawfulBEq

private meta def mkSameConstructorProp (declName indName : Name) : MetaM Unit := do
  let ConstantInfo.inductInfo info ← getConstInfo indName | unreachable!
  let indTy := mkConst indName []
  Meta.withLocalDecl `motive .implicit
      (mkForall `a .default indTy (mkForall `b .default indTy (mkSort .zero))) fun motive => do
    let altTypes ← info.ctors.toArray.mapIdxM fun i ctorName => do
      let ctor := mkConst ctorName []
      let ctorType ← Meta.inferType ctor
      Meta.forallTelescope ctorType fun zs1 _ =>
      Meta.forallTelescope ctorType fun zs2 _ => do
        let e := mkApp2 motive (mkAppN ctor zs1) (mkAppN ctor zs2)
        let e ← Meta.mkForallFVars (zs1 ++ zs2) e
        return (Name.mkSimple s!"alt{i+1}", e)
    Meta.withLocalDeclsDND altTypes fun alts =>
    Meta.withLocalDeclD `a indTy fun a =>
    Meta.withLocalDeclD `b indTy fun b => do
      let ca := mkApp (mkConst (indName ++ `ctorIdx) []) a
      let cb := mkApp (mkConst (indName ++ `ctorIdx) []) b
      Meta.withLocalDeclD `h (← Meta.mkEq ca cb) fun h => do
        let motive1 ← Meta.mkLambdaFVars #[a]
          (mkForall `_ .default (← Meta.mkEq cb ca) (mkApp2 motive a b))
        let alts1 ← info.ctors.toArray.mapIdxM fun i ctorName => do
          let ctor := mkConst ctorName []
          let ctorType ← Meta.inferType ctor
          Meta.forallTelescope ctorType fun zs1 _ => do
            let app1 := mkAppN ctor zs1
            let heq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) cb (mkRawNatLit i)
            Meta.withLocalDeclD `hb heq fun hb => do
              let motive2 ← Meta.mkLambdaFVars #[b] (mkApp2 motive app1 b)
              let alt ← Meta.forallTelescope ctorType fun zs2 _ =>
                Meta.mkLambdaFVars zs2 (mkAppN alts[i]! (zs1 ++ zs2))
              let elim := mkAppN (mkConst (ctorName ++ `elim) [.zero])
                #[motive2, b, hb, alt]
              Meta.mkLambdaFVars (zs1.push hb) elim
        let body := mkAppN (mkConst (mkCasesOnName indName) [.zero])
          (#[motive1, a] ++ alts1 ++ #[← Meta.mkEqSymm h])
        let e ← Meta.mkLambdaFVars (#[motive, a, b, h] ++ alts) body
        Lean.addDecl (.thmDecl {
          name := declName
          levelParams := []
          type := ← Meta.inferType e
          value := e
        })

run_meta mkSameConstructorProp `Fir.Wasm.Instruction.sameConstructor ``Instruction

private theorem Instruction.sameLeaf_eq {a b : Instruction} (h : a.sameLeaf b = true) : a = b := by
  have idx : a.ctorIdx = b.ctorIdx := by
    unfold sameLeaf at h
    split at h <;> first | rfl | exact eq_of_beq h | cases h
  revert h
  apply Instruction.sameConstructor (motive := fun a b => a.sameLeaf b = true → a = b) a b idx
  all_goals
    intros
    first
      | rfl
      | (next h => cases h; done)
      | (next h => rw [eq_of_beq (h : (_ == _) = true)]; done)
      | (next h =>
          have h := (Bool.and_eq_true _ _).mp (h : (_ == _ && _ == _) = true)
          rw [eq_of_beq h.1, eq_of_beq h.2])

private theorem Instruction.sameLeaf_self (a : Instruction) :
    (∃ l p, a = .block l p) ∨ (∃ l p, a = .loop l p) ∨ (∃ p q, a = .ifElse p q) ∨ a.sameLeaf a = true := by
  cases a <;> first
    | exact .inr (.inr (.inr rfl))
    | (refine .inr (.inr (.inr ?_)); simp [sameLeaf]; done)
    | simp

mutual
private theorem Instruction.same_eq : ∀ {a b : Instruction}, a.same b = true → a = b
  | a, b, h => by
    unfold same at h
    split at h
    · obtain ⟨l, p⟩ := (Bool.and_eq_true _ _).mp h
      rw [eq_of_beq l, sameCode_eq p]
    · obtain ⟨l, p⟩ := (Bool.and_eq_true _ _).mp h
      rw [eq_of_beq l, sameCode_eq p]
    · obtain ⟨p, q⟩ := (Bool.and_eq_true _ _).mp h
      rw [sameCode_eq p, sameCode_eq q]
    · exact sameLeaf_eq h

private theorem Instruction.sameCode_eq : ∀ {p q : List Instruction}, sameCode p q = true → p = q
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp (h : (x.same y && sameCode xs ys) = true)
    rw [same_eq a, sameCode_eq b]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
end

mutual
private theorem Instruction.same_self (a : Instruction) : a.same a = true := by
  rcases sameLeaf_self a with ⟨l, p, e⟩ | ⟨l, p, e⟩ | ⟨p, q, e⟩ | leaf
  · have : sizeOf p < sizeOf a := by rw [e]; simp; omega
    rw [e]; simp [same, sameCode_self p]
  · have : sizeOf p < sizeOf a := by rw [e]; simp; omega
    rw [e]; simp [same, sameCode_self p]
  · have : sizeOf p < sizeOf a := by rw [e]; simp; omega
    have : sizeOf q < sizeOf a := by rw [e]; simp; omega
    rw [e]; simp [same, sameCode_self p, sameCode_self q]
  · unfold same
    split <;> first | exact leaf | cases leaf
termination_by sizeOf a

private theorem Instruction.sameCode_self (p : List Instruction) : sameCode p p = true := by
  match p with
  | [] => rfl
  | x :: xs => simp [sameCode, same_self x, sameCode_self xs]
termination_by sizeOf p
end

instance : LawfulBEq Instruction where
  eq_of_beq := Instruction.same_eq
  rfl := Instruction.same_self _

deriving instance ReflBEq, LawfulBEq for Function
end Fir.Wasm

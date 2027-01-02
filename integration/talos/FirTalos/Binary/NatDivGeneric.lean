import FirTalos.Binary.NatDivFresh

/-! # Adaptation and operand dispatch in both generic division workers -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivGeneric
open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Linking FirTalos.Linking.NatDecision FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open private instructions_append_inv from FirTalos.Binary.LinkerNatArith
open private instructions_ifElse_cons_ok from FirTalos.Binary.LinkerNatMulDiv
open private genericDivBody divMultiLimbBody divSingleLimbBody leftParam rightParam
  leftCountLocal rightCountLocal comparisonLocal validateInputs naturalCount compareValues
  returnImmediate divReturnFreshLeft from Fir.Wasm.Emit.ResidentNatArithmetic

structure Core (sm : Fir.Wasm.Module) (n : Wasm.Module) (g : Nat) extends Makers sm n g where
  read : NatDecisionCoreInstalled sm n

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {g start : Nat} {q : Bool}

def prefixCode (q : Bool) (vn nc cmp big : Nat) : Program :=
  [.localGet 0, .call vn, .localGet 1, .call vn, .localGet 0, .call nc, .localSet 2] ++
  (if q then [] else [.localGet 1, .const 1, .eq, .iff 0 0 (NatDivFresh.copy big) []]) ++
  [.localGet 0, .const 0, .localGet 1, .const 0, .call cmp, .localSet 5,
   .localGet 5, .const 1, .eq, .iff 0 0 (if q then [.const 1, .ret] else NatDivFresh.copy big) [],
   .localGet 5, .eqz, .iff 0 0 [.const (if q then 3 else 1), .ret] [],
   .localGet 1, .call nc, .localSet 3, .localGet 3, .const 1, .eq]

def before (q : Bool) :=
  validateInputs ++ naturalCount leftParam leftCountLocal ++
  (if q then [] else [.localGet rightParam, .i32Const .tobject 1, .i32Eq,
    .ifElse (divReturnFreshLeft "copyZero") []]) ++
  compareValues leftParam rightParam comparisonLocal ++
  [.localGet comparisonLocal, .i32Const .uint32 1, .i32Eq,
   .ifElse (if q then returnImmediate 1 else divReturnFreshLeft "copyLt") [],
   .localGet comparisonLocal, .i32Eqz,
   .ifElse (returnImmediate (if q then 3 else 1)) []] ++
  naturalCount rightParam rightCountLocal ++
  [.localGet rightCountLocal, .i32Const .uint32 1, .i32Eq]

def pre (H : Core sm n g) (q : Bool) :=
  prefixCode q H.read.validateNaturalIdx H.read.naturalCountIdx H.read.compareIdx H.big

set_option maxHeartbeats 600000 in
private theorem before_ok (H : Core sm n g) (q : Bool) :
    instructions sm (worker q) [] (before q) = .ok (pre H q) := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have h0 : findFVar? loc leftParam = some 0 := by unfold loc; cases q <;> decide
  have h1 : findFVar? loc rightParam = some 1 := by unfold loc; cases q <;> decide
  have h2 : findFVar? loc leftCountLocal = some 2 := by unfold loc; cases q <;> decide
  have h3 : findFVar? loc rightCountLocal = some 3 := by unfold loc; cases q <;> decide
  have h5 : findFVar? loc comparisonLocal = some 5 := by unfold loc; cases q <;> decide
  unfold loc at h0 h1 h2 h3 h5
  have zero := NatDivFresh.adapted sm q [none] H.bigAt "copyZero" (by decide)
  have lt := NatDivFresh.adapted sm q [none] H.bigAt "copyLt" (by decide)
  cases q <;> simp only [before,validateInputs,naturalCount,compareValues,returnImmediate,
    Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append,instructions,instruction,
    h0,h1,h2,h3,h5,H.read.validateNaturalAt,H.read.naturalCountAt,H.read.compareAt,
    zero,lt,Bind.bind, Except.bind, pure, Except.pure] <;> rfl

theorem adapted (H : Core sm n g) {code : Program}
    (ad : instructions sm (worker q) [] (worker q).body = .ok code) :
    ∃ single multi tail, instructions sm (worker q) [none] (divSingleLimbBody q) = .ok single ∧
      instructions sm (worker q) [none] (divMultiLimbBody q) = .ok multi ∧
      code = pre H q ++ (.iff 0 0 single multi :: tail) := by
  have eq : (worker q).body = before q ++
      [.ifElse (divSingleLimbBody q) (divMultiLimbBody q), .unreachable] := by
    have generic : (worker q).body = genericDivBody q := by cases q <;> rfl
    rw [generic]
    simp only [before,genericDivBody,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq] at ad
  obtain ⟨p,t,hp,ht,rfl⟩ := instructions_append_inv ad
  rw [before_ok H q] at hp
  cases hp
  obtain ⟨s,m,t',hs,hm,_,rfl⟩ := instructions_ifElse_cons_ok ht
  exact ⟨s,m,t',hs,hm,rfl⟩

end FirTalos.Binary.NatDivGeneric

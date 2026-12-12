import FirBlueprint.Targets.MixedArithmeticRead
import FirBlueprint.Targets.NumericFaultExport
import FirBlueprint.Targets.NatFragmentShift

/-! Compute the failing binding directly from the sum and the remaining number of 40-byte allocations. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.MixedArithmetic

variable {ctx : Fir.Wasm.Context} {a b : Nat} {rt : RuntimeState}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts}

open NumericFault

def blocked (id : FVarId) (cursor bytes completed : Nat) : Stop :=
  ⟨id,cursor,bytes,completed,.addressSpaceExhausted (cursor+bytes)⟩

def next (id : FVarId) (completed cursor bytes : Nat) (k : Nat → Option Stop) : Option Stop :=
  if cursor + bytes ≤ wordModulus then k (cursor+bytes) else some (blocked id cursor bytes completed)

theorem scanStep {id u v : FVarId} {op : Test} {env : Env} {r : NumericBody.Result}
    (made : one? prog rt env (step id op u v) = some r)
    (c : Nat) (price : r.bytes ≤ wordModulus)
    (tail : LCNF.Code .impure) :
    first? prog rt env c (.let (step id op u v) tail) =
      next id rt.trace.size c r.bytes (fun d => first? prog r.runtime (bind env id r.value) d tail) := by
  rw [first?]
  simp only [made,Option.bind_eq_bind,Option.bind_some,next]
  simp [step,requestError,NumericFault.small _ _ price,blocked]

def site? : Nat → Option FVarId
  | 0 => some total
  | 1 => some pos
  | 2 => some neg
  | 3 => some twice
  | 4 => some out
  | _ => none

def pressure (z cursor : Nat) : Option Stop :=
  if z = 0 then none else
    let paid := (wordModulus - cursor) / 40
    (site? ((if z ≤ 2147483647 then 2 else 0) + paid)).map
      (fun id => blocked id (cursor + 40 * paid) 40 ((if z ≤ 2147483647 then 2 else 0) + paid))

theorem prices (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    let p := if a+b ≤ 2147483647 then 0 else 40
    let n := if a+b = 0 then 0 else 40
    (s1 a b).bytes = p ∧ (s2 a b).bytes = p ∧ (s3 a b).bytes = n ∧
    (s4 a b).bytes = n ∧ (s5 a b).bytes = n := by
  have first : (s1 a b).bytes = price (↑(a+b)) := charge .plus ha hb
  have atInt (rt : RuntimeState) (test : Test) (args : Array Value) (z : Int) :
      (issueInt rt test args z).bytes = Signed.bytes z := by rw [int_eq]
  dsimp only
  rw [first,s2,atInt,s3,atInt,s4,atInt,s5,atInt,bounded (by omega) (by omega),
    bounded (by omega) (by omega),bounded (by omega) (by omega)]
  unfold price
  split_ifs <;> simp_all <;> omega


def chain (cursor p n : Nat) : Option Stop :=
  next total 0 cursor p fun c =>
  next pos 1 c p fun d =>
  next neg 2 d n fun e =>
  next twice 3 e n fun f =>
  next out 4 f n fun _ => none

theorem charges (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) (c : Nat) :
    first? prog {} (inputs a b) c body =
      chain c (if a+b ≤ 2147483647 then 0 else 40) (if a+b = 0 then 0 else 40) := by
  obtain ⟨i,j,k,l,m⟩ := calls ha hb
  obtain ⟨u,v,w,x,y⟩ := prices ha hb
  have p : (if a+b ≤ 2147483647 then 0 else 40) ≤ wordModulus := by split <;> decide
  have n : (if a+b = 0 then 0 else 40) ≤ wordModulus := by split <;> decide
  have r1 := Nat.le_trans u.le p
  have r2 := Nat.le_trans v.le p
  have r3 := Nat.le_trans w.le n
  have r4 := Nat.le_trans x.le n
  have r5 := Nat.le_trans y.le n
  simp only [e1,e2,e3,e4] at j k l m
  simp only [body,a2,a3,a4,a5,scanStep i _ r1,scanStep j _ r2,scanStep k _ r3,
    scanStep l _ r4,scanStep m _ r5,chain,u,v,w,x,y]
  rfl

theorem site_none {n : Nat} (h : 5 ≤ n) : site? n = none := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]; rfl

theorem scan (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) {cursor : Nat}
    (valid : cursor ≤ wordModulus) :
    first? prog {} (inputs a b) cursor body = pressure (a+b) cursor := by
  rw [charges ha hb]
  by_cases zero : a+b = 0
  · simp [chain,next,pressure,zero,valid]
  simp only [pressure,zero,↓reduceIte,chain,next]
  by_cases small : a+b ≤ 2147483647
  · simp only [small,↓reduceIte,Nat.add_zero,valid]
    split_ifs
    · rw [site_none (by omega)]; rfl
    · rw [show (wordModulus - cursor) / 40 = 2 by omega]; rfl
    · rw [show (wordModulus - cursor) / 40 = 1 by omega]; rfl
    · rw [show (wordModulus - cursor) / 40 = 0 by omega]; rfl
  · simp only [small,↓reduceIte,Nat.zero_add]
    split_ifs
    · rw [site_none (by omega)]; rfl
    · rw [show (wordModulus - cursor) / 40 = 4 by omega]; rfl
    · rw [show (wordModulus - cursor) / 40 = 3 by omega]; rfl
    · rw [show (wordModulus - cursor) / 40 = 2 by omega]; rfl
    · rw [show (wordModulus - cursor) / 40 = 1 by omega]; rfl
    · rw [show (wordModulus - cursor) / 40 = 0 by omega]; rfl

end FirBlueprint.Targets.MixedArithmetic

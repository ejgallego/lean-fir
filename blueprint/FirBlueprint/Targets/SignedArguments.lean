import FirBlueprint.Targets.SignedRead
import FirBlueprint.Targets.NatFragmentUniversal

/-! The compiler's existing request relation supplies all physical
arguments. No result-kind or parameter-kind assumption is needed
for the handler equation. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.Signed

variable {rt : RuntimeState} {req : ExternalRequest} {res : ExternalResponse}
  {val : Value} {z : Int} {n : Nat} {payload : UInt64}


variable {w : RefinementWitness} {creq : ConcreteExternalRequest}
  {before : ConcreteRuntimeState} {op : Op}

inductive Lanes (w : RefinementWitness) : List LaneValue → List Value → Prop
  | nil : Lanes w [] []
  | cons (repr : ValueRel w kind lane v) (tail : Lanes w lanes vs) :
      Lanes w (lane :: lanes) (v :: vs)

theorem lanesOfIndex {lanes : List LaneValue} {vs : List Value}
    (size : lanes.length = vs.length)
    (matchesAt : ∀ (i : Nat) lane v, lanes[i]? = some lane → vs[i]? = some v →
      ∃ kind, ValueRel w kind lane v) : Lanes w lanes vs := by
  induction vs generalizing lanes with
  | nil => simp at size; subst lanes; exact .nil
  | cons v vs ih =>
    cases lanes with
    | nil => simp at size
    | cons l ls =>
      obtain ⟨_, repr⟩ := matchesAt 0 l v rfl rfl
      exact .cons repr (ih (by simpa using size) fun i => matchesAt (i+1))

theorem lanes (related : ConcreteExternalRequestRel w creq req) :
    Lanes w creq.args.toList req.args.toList := by
  apply lanesOfIndex (by simpa using related.argsSize)
  intro i lane v physical semantic
  have bound : i < creq.paramKinds.size := by
    rw [related.paramKindsSize]
    simpa using (List.getElem?_eq_some_iff.mp semantic).choose
  exact ⟨_, related.arguments i _ lane v (Array.getElem?_eq_getElem bound)
    (by simpa using physical) (by simpa using semantic)⟩

def Op.physical (op : Op) (creq : ConcreteExternalRequest)
    (before : ConcreteRuntimeState) : Except ConcreteError Int :=
  op.calc (decodeNaturalLane before.heap) (read before.heap)
    (fun expected => .source (.arityMismatch expected creq.args.size)) creq.args.toList

theorem physical_eq (rel : ConcreteRuntimeRel before w rt)
    (related : ConcreteExternalRequestRel w creq req)
    (input : Inputs rt op req.args.toList z) : op.physical creq before = .ok z := by
  have paired := lanes related
  unfold Op.physical
  generalize req.args.toList = xs at input paired
  generalize creq.args.toList = ys at paired ⊢
  cases input with
  | ofNat x =>
    cases paired with
    | cons repr tail =>
      cases tail
      have ok := decodeNaturalLane_refines rel.heap (NatFragment.Provider.widen x repr) x
      simp [Op.calc, ok, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | neg x =>
    cases paired with
    | cons repr tail =>
      cases tail
      simp [Op.calc, read_refines rel.heap repr x, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | add x y | sub x y =>
    cases paired with
    | cons a rest =>
      cases rest with
      | cons b tail =>
        cases tail
        simp [Op.calc, read_refines rel.heap a x, read_refines rel.heap b y,
          Bind.bind, Except.bind, Pure.pure, Except.pure]

end FirBlueprint.Targets.Signed

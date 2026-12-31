module

public import FirTalos.Binary.LinkerPlan
import all Fir.Wasm.Emit.ResidentLinker
import all Fir.Wasm.Emit.ResidentCallSite

/-! # A function before and after the linker's steps -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker
open Lean Fir.Wasm.Emit
open Fir.Wasm (Instruction Function CallTarget RuntimeOp AbiKind)
open Fir.Wasm.Emit.ResidentLinker (rewriteFunctionBatch RewritePlan rewriteInstructionsBatch
  rewriteInstructionBatch)
open Fir.Wasm.Emit.ResidentCallSite (RefinementState.function RefinementState.mk)
open Fir.Wasm.Emit.ResidentCallSite (RefinementState refineFunctionLocalsOnce)

/-- What the code sees of the locals: names, and value types without kinds. -/
def slots (xs : Array (FVarId × AbiKind)) : List (FVarId × Fir.Wasm.ValueType) :=
  xs.toList.map fun x => (x.1, x.2.valueType)

/-- The linker replaces calls in the body and puts scratch locals behind the locals. -/
structure Kept (c : Code) (f g : Function) : Prop where
  name : g.name = f.name
  params : g.params = f.params
  results : g.results = f.results
  locals : ∃ extra, slots g.locals = slots f.locals ++ extra
  body : g.body = subst c f.body
  /-- Calls of this function stay. -/
  stays : c (.declaration f.name) = [.call (.declaration f.name)]

theorem Kept.refl (f : Function) : Kept keep f f := ⟨rfl, rfl, rfl, ⟨[], by simp⟩, (subst_keep _).symm, rfl⟩

theorem keep_then (c : Code) : andThen keep c = c := by
  funext t; simp only [andThen, keep, subst_single, substOne]

theorem Kept.trans {c d : Code} {f g h : Function} (a : Kept c f g) (b : Kept d g h) : Kept (andThen c d) f h := by
  obtain ⟨x, hx⟩ := a.locals
  obtain ⟨y, hy⟩ := b.locals
  exact ⟨b.name.trans a.name, b.params.trans a.params, b.results.trans a.results,
    ⟨x ++ y, by rw [hy, hx, List.append_assoc]⟩, by rw [b.body, a.body, subst_subst],
    by rw [andThen, a.stays, subst_single, substOne, ← a.name, b.stays]⟩

theorem refines_valueType {a b : AbiKind} (h : a.refines b = true) : a.valueType = b.valueType := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

/-- Narrowing changes kinds only. -/
private theorem refineOnce (rw_ : Array ResidentCallSite.Rewrite) (s : RefinementState) :
    let g := RefinementState.function (refineFunctionLocalsOnce rw_ s)
    let f := RefinementState.function s
    g.name = f.name ∧ g.params = f.params ∧ g.results = f.results ∧ g.body = f.body ∧ slots g.locals = slots f.locals := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp only [refineFunctionLocalsOnce, slots, Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro entry _
  simp only [Function.comp]
  split
  · next kind first =>
    split
    · have mem := Array.mem_of_getElem? first
      obtain ⟨cand, _, some_⟩ := Array.mem_filterMap.mp mem
      split at some_
      · next cond =>
        cases some_
        simp only [Bool.and_eq_true] at cond
        rw [refines_valueType cond.2]
      · cases some_
    · rfl
  · rfl

private theorem refineLoop (rw_ : Array ResidentCallSite.Rewrite) (fuel : Nat) (s : RefinementState) :
    let g := RefinementState.function (ResidentCallSite.refineFunctionLocals.loop rw_ fuel s)
    let f := RefinementState.function s
    g.name = f.name ∧ g.params = f.params ∧ g.results = f.results ∧ g.body = f.body ∧ slots g.locals = slots f.locals := by
  induction fuel generalizing s with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ fuel ih =>
    rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
    dsimp only
    split
    · exact refineOnce rw_ s
    · obtain ⟨a, b, c, d, e⟩ := ih (refineFunctionLocalsOnce rw_ s)
      obtain ⟨a', b', c', d', e'⟩ := refineOnce rw_ s
      exact ⟨a.trans a', b.trans b', c.trans c', d.trans d', e.trans e'⟩

theorem refineLocals_keeps (rw_ : Array ResidentCallSite.Rewrite) (f : Function) :
    Kept keep f (ResidentCallSite.refineFunctionLocals rw_ f) := by
  unfold ResidentCallSite.refineFunctionLocals
  extract_lets start
  obtain ⟨a, b, c, d, e⟩ := refineLoop rw_ (f.locals.size * (rw_.size + 1)) start
  exact ⟨a, b, c, ⟨[], by rw [List.append_nil]; exact e⟩, by rw [subst_keep]; exact d, rfl⟩

theorem reserveLocals_keeps {rw_ : Array ResidentCallSite.Rewrite} {f g : Function}
    (h : ResidentCallSite.reserveLocals rw_ f = .ok g) : Kept keep f g := by
  unfold ResidentCallSite.reserveLocals at h
  obtain ⟨req, _, h⟩ := bind_ok h
  cases h
  exact ⟨rfl, rfl, rfl, ⟨slots req, by simp [slots]⟩, (subst_keep _).symm, rfl⟩

theorem rewriteFunctionBatch_keeps {plan : RewritePlan} {f g : Function}
    (stays : planCode plan (.declaration f.name) = [.call (.declaration f.name)]) (h : rewriteFunctionBatch plan f = .ok g) :
    Kept (planCode plan) f g := by
  unfold rewriteFunctionBatch at h
  obtain ⟨f₁, reserved, h⟩ := bind_ok h
  have k₁ : Kept keep f f₁ := by
    rw [← keep_then keep]
    cases e : ResidentCallSite.reserveLocals _ (ResidentCallSite.refineFunctionLocals _ f) with
    | error => rw [e] at reserved; cases reserved
    | ok =>
      rw [e] at reserved; cases reserved
      exact (refineLocals_keeps _ f).trans (reserveLocals_keeps e)
  split at h
  · next none_ =>
    cases h
    have : planCode plan = keep := by
      funext t
      simp only [planCode, rewriteInstructionBatch, keep]
      exact Std.HashMap.getD_of_isEmpty none_
    rw [this]
    obtain ⟨a, b, c, d, e, _⟩ := k₁
    exact ⟨a, b, c, d, e, rfl⟩
  · cases h
    rw [← keep_then (planCode plan)]
    exact Kept.trans (d := planCode plan) k₁ ⟨rfl, rfl, rfl, ⟨[], by simp⟩, batch_subst plan _,
      by rw [k₁.name]; exact stays⟩
end FirTalos.Linker

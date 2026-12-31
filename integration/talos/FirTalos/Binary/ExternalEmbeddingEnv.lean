module

public import FirTalos.Binary.ExternalEmbedding
public import Batteries.Tactic.OpenPrivate
import all Fir.LeanIR.Spec.Ownership.Params

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name FVarId)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler

open Fir.LeanIR.Spec.RC (bindList bind_eq)

/-- Related optional values, including agreement on whether a lookup succeeds. -/
def OptionRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some x, some y => R x y
  | _, _ => False

theorem V.checked {ρ : Renaming} {v w : Val}
    (rel : V ρ v w) (ty : ImpureType) :
    Both (V ρ) (checkedValue v ty) (checkedValue w ty) := by
  have matchSame : v.matchesType ty = w.matchesType ty := by
    cases rel <;> rfl
  have erasedSame : (v.loc?.isNone && v.matchesType .tobject) =
      (w.loc?.isNone && w.matchesType .tobject) := by
    cases rel <;> rfl
  by_cases special : ty == .erased || ty == .void
  · cases erased : (v.loc?.isNone && v.matchesType .tobject)
    · have erased' : (w.loc?.isNone && w.matchesType .tobject) = false := by
        rw [← erasedSame, erased]
      simp [checkedValue, special, erased, erased', ensure, Functor.map, Except.map]
      exact .error .invalid
    · have erased' : (w.loc?.isNone && w.matchesType .tobject) = true := by
        rw [← erasedSame, erased]
      simp [checkedValue, special, erased, erased', ensure, Functor.map, Except.map]
      exact .ok .erased
  · cases matched : v.matchesType ty
    · have matched' : w.matchesType ty = false := by rw [← matchSame, matched]
      simp [checkedValue, special, matched, matched', ensure, Functor.map, Except.map]
      exact .error .invalid
    · have matched' : w.matchesType ty = true := by rw [← matchSame, matched]
      simp [checkedValue, special, matched, matched', ensure, Functor.map, Except.map]
      exact .ok rel

theorem Pairs.lookup {α β : Type} {R : β → β → Prop}
    {xs : List (α × β)} {ys : List (α × β)}
    (rel : Pairs (fun x y : α × β => x.1 = y.1 ∧ R x.2 y.2) xs ys)
    [BEq α] (key : α) :
    OptionRel R (xs.lookup key) (ys.lookup key) := by
  induction rel with
  | nil => simp [OptionRel, List.lookup]
  | @cons x y xs ys head tail ih =>
      obtain ⟨keyEq, valueRel⟩ := head
      cases h : key == x.1 with
      | false =>
          have h' : (key == y.1) = false := by rw [← keyEq]; exact h
          simp only [List.lookup, h, h']
          exact ih
      | true =>
          have h' : (key == y.1) = true := by rw [← keyEq]; exact h
          simp only [List.lookup, h, h', OptionRel]
          exact valueRel

theorem Pairs.needLookup {α β : Type} {R : β → β → Prop}
    {xs : List (α × β)} {ys : List (α × β)}
    (rel : Pairs (fun x y : α × β => x.1 = y.1 ∧ R x.2 y.2) xs ys)
    [BEq α] (key : α) :
    Both R (need (xs.lookup key)) (need (ys.lookup key)) := by
  have look := rel.lookup key
  cases h : xs.lookup key with
  | none =>
      cases k : ys.lookup key with
      | none => exact .error .invalid
      | some y => simp [OptionRel, h, k] at look
  | some x =>
      cases k : ys.lookup key with
      | none => simp [OptionRel, h, k] at look
      | some y =>
          have valueRel : R x y := by simpa [OptionRel, h, k] using look
          exact .ok valueRel

private theorem tracePairs {α β : Type} {R : α → β → Prop}
    {xs : Array α} {ys : Array β} (rel : TraceRel R xs ys) :
    Pairs R xs.toList ys.toList := by
  obtain ⟨size, each⟩ := rel
  obtain ⟨xs⟩ := xs
  obtain ⟨ys⟩ := ys
  simp only [List.size_toArray, List.getElem_toArray] at size each
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons y ys => simp at size
  | cons x xs ih =>
      cases ys with
      | nil => simp at size
      | cons y ys =>
          exact .cons (by simpa using each 0 (by simp) (by simp))
            (ih ys (by simpa using size) (fun i hx hy =>
              each (i + 1) (by simpa using Nat.succ_lt_succ hx)
                (by simpa using Nat.succ_lt_succ hy)))

private theorem traceOfPairs {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (rel : Pairs R xs ys) :
    TraceRel R xs.toArray ys.toArray := by
  induction rel with
  | nil => simp [TraceRel]
  | @cons x y xs ys head tail ih =>
      constructor
      · have len : xs.length = ys.length := by simpa using ih.1
        simpa using congrArg Nat.succ len
      · intro i hx hy
        cases i with
        | zero => simpa using head
        | succ i =>
            have hx' : i < xs.toArray.size := by simpa using hx
            have hy' : i < ys.toArray.size := by simpa using hy
            simpa using ih.2 i hx' hy'

private theorem mapM_pairs {α β δ : Type} {R : β → δ → Prop}
    {xs : List α} {f : α → Exec β} {g : α → Exec δ}
    (each : ∀ x ∈ xs, Both R (f x) (g x)) :
    Both (Pairs R) (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact .ok .nil
  | cons x xs ih =>
      have head := each x (by simp)
      have rest : ∀ y ∈ xs, Both R (f y) (g y) := fun y mem => each y (by simp [mem])
      have tail := ih rest
      rw [List.mapM_cons, List.mapM_cons]
      exact head.bind fun a b h =>
        tail.bind fun as bs hs =>
          .ok (Pairs.cons h hs)

private theorem mapM_trace {α γ δ : Type} {R : γ → δ → Prop}
    (xs : Array α) {f : α → Exec γ} {g : α → Exec δ}
    (each : ∀ x ∈ xs, Both R (f x) (g x)) :
    Both (TraceRel R) (xs.mapM f) (xs.mapM g) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  have listRel := mapM_pairs (xs := xs.toList)
    (f := f) (g := g) (fun x mem => each x (by simpa using mem))
  exact listRel.bind fun as bs rel => .ok (traceOfPairs rel)

theorem Scopes.get {ρ : Renaming} {s t : Sc}
    (rel : Scopes ρ s t) (x : FVarId) :
    Both (V ρ) (s.get x) (t.get x) := by
  simpa [Scope.get] using rel.env.needLookup x

theorem Scopes.arg {ρ : Renaming} {s t : Sc}
    (rel : Scopes ρ s t) (arg : Arg) :
    Both (V ρ) (s.arg arg) (t.arg arg) := by
  cases arg with
  | erased => exact .ok .erased
  | fvar x => exact rel.get x
  | type _ h => cases h

theorem Scopes.args {ρ : Renaming} {s t : Sc}
    (rel : Scopes ρ s t) (xs : Array Arg) :
    Both (Vs ρ) (xs.mapM s.arg) (xs.mapM t.arg) :=
  mapM_trace xs (fun arg _ => rel.arg arg)

theorem env_args {ρ : Renaming} {e f : Spec.Env .bits32}
    (rel : Envs ρ e f) (ps : Array Spec.Param) :
    Both (Vs ρ)
      (ps.mapM fun p => need (e.lookup p.fvarId))
      (ps.mapM fun p => need (f.lookup p.fvarId)) :=
  mapM_trace ps (fun p _ => rel.needLookup p.fvarId)

private theorem bindList_related {ρ : Renaming} {e f : Spec.Env .bits32}
    (base : Envs ρ e f) {ps : List Spec.Param} {vs ws : List Val}
    (vals : Pairs (V ρ) vs ws) :
    Both (Envs ρ) (bindList e ps vs) (bindList f ps ws) := by
  induction ps generalizing e f vs ws with
  | nil =>
      simp only [bindList]
      exact .ok base
  | cons p ps ih =>
      cases vals with
      | nil => exact .error .invalid
      | @cons x y xs ys value vals =>
          change Both (Envs ρ)
            (do let ty ← need (ImpureType.ofExpr? p.type)
                bindList ((p.fvarId, ← checkedValue x ty) :: e) ps xs)
            (do let ty ← need (ImpureType.ofExpr? p.type)
                bindList ((p.fvarId, ← checkedValue y ty) :: f) ps ys)
          have type := Both.refl (need (ImpureType.ofExpr? p.type))
          exact type.bind fun ty ty' tyEq => by
            subst ty'
            exact (V.checked value ty).bind fun a b related => by
              have base' : Envs ρ ((p.fvarId, a) :: e) ((p.fvarId, b) :: f) :=
                Pairs.cons (show p.fvarId = p.fvarId ∧ V ρ a b from ⟨rfl, related⟩) base
              exact ih base' vals

theorem bind_related {ρ : Renaming} {e f : Spec.Env .bits32}
    (base : Envs ρ e f) {ps : Array Spec.Param}
    {vs ws : Array Val} (vals : Vs ρ vs ws) :
    Both (Envs ρ) (bindParams e ps vs) (bindParams f ps ws) := by
  have len : vs.size = ws.size := vals.1
  by_cases psEq : ps.size = vs.size
  · have psEq' : ps.size = ws.size := by omega
    rw [bind_eq e psEq, bind_eq f psEq']
    exact bindList_related base (tracePairs vals)
  · have leftFalse : (ps.size == vs.size) = false := beq_eq_false_iff_ne.mpr psEq
    have rightNe : ps.size ≠ ws.size := by omega
    have rightFalse : (ps.size == ws.size) = false := beq_eq_false_iff_ne.mpr rightNe
    simp [bindParams, leftFalse, rightFalse, ensure, Bind.bind, Except.bind]
    exact .error .invalid

theorem Globals.lookup {ρ : Renaming} {g h : List (Name × Val)}
    (rel : Globals ρ g h) (name : Name) :
    OptionRel (V ρ) (g.lookup name) (h.lookup name) :=
  Pairs.lookup rel name

end FirTalos.Binary.ExternalEmbedding

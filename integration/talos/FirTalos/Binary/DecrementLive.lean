module

public import FirTalos.Binary.DecrementLiteral
public import FirTalos.TailCallRefinementSim
import all Fir.Wasm.Validate

/-!
# Code that the validator reaches

`At` says that the validator reaches a position with an operand stack. It checks
nothing about types in code that cannot be reached. `Jumps` compares the jumps that
it finds with the labels of the adapter.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm
open Lean (FVarId)

theorem drop_get {α : Type} {p : List α} {n : Nat} {i : α} (h : p[n]? = some i) : p.drop n = i :: p.drop (n + 1) := by
  obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons low

theorem drop_gets {p : List Instruction} {s : Nat} (as : List FVarId)
    (h : ∀ (j : Nat) a, as[j]? = some a → p[s + j]? = some (.localGet a)) :
    p.drop s = as.map Instruction.localGet ++ p.drop (s + as.length) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [drop_get (n := s) (h 0 a rfl), ih (s := s + 1) fun j b e => by
      rw [show s + 1 + j = s + (j + 1) by omega]; exact h (j + 1) b (by simpa using e)]
    rw [List.map_cons, List.cons_append, List.length_cons, show s + 1 + as.length = s + (as.length + 1) by omega]

/-- The context resolves names as the module and the function do. -/
structure Sees (m : Module) (f : Function) (ctx : CheckContext) : Prop where
  local_ : ∀ {x : FVarId} {k : AbiKind}, findLocalKind? (slots f) x = some k → ctx.localKind? x = some k
  call : ∀ t, ctx.callSignature? t = m.callSignature? t

/-- The validator reaches position `n` of `p` with a stack, and then finds only
jumps from `out` and an end only if `done`. -/
def At (ctx : CheckContext) (out : List FVarId) (done : Bool) (p : List Instruction) (n : Nat) : Prop :=
  ∃ stack flow, checkInstructions ctx (some stack) (p.drop n) = .ok flow ∧ (∀ x ∈ flow.branches, x ∈ out) ∧
    (flow.fallthrough.isSome = true → done = true)

variable {ctx : CheckContext} {out : List FVarId} {done : Bool} {p : List Instruction} {n : Nat}

/-- One instruction further. -/
theorem At.next (h : At ctx out done p n) {i : Instruction} (at_ : p[n]? = some i) :
    ∃ stack x, checkInstruction ctx (some stack) i = .ok x ∧ (∀ b ∈ x.branches, b ∈ out) ∧
      (x.fallthrough.isSome = true → At ctx out done p (n + 1)) := by
  obtain ⟨stack, flow, ok, sub, fin⟩ := h
  rw [drop_get at_] at ok
  obtain ⟨x, y, one, rest, e1, e2⟩ := check_cons ok
  rw [e2] at sub
  refine ⟨stack, x, one, fun b mem => sub b (List.mem_append_left _ mem), fun live => ?_⟩
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.mp live
  rw [e] at rest
  exact ⟨s, y, rest, fun b mem => sub b (List.mem_append_right _ mem), fun f => fin (e1 ▸ f)⟩

theorem At.simple (h : At ctx out done p n) {i : Instruction} (at_ : p[n]? = some i) (simple : i.hasSimpleFallthrough) :
    At ctx out done p (n + 1) := by
  obtain ⟨_, x, one, _, next⟩ := h.next at_
  exact next (by rw [(simple_flow simple one).1]; rfl)

theorem At.gets {as : List FVarId} (h : At ctx out done p n)
    (gets : ∀ (j : Nat) a, as[j]? = some a → p[n + j]? = some (.localGet a)) : At ctx out done p (n + as.length) := by
  have : ∀ k, k ≤ as.length → At ctx out done p (n + k) := by
    intro k
    induction k with
    | zero => exact fun _ => h
    | succ k ih => exact fun low => (ih (by omega)).simple (gets k _ (List.getElem?_eq_getElem (by omega))) trivial
  exact this _ (Nat.le_refl _)

/-- The jump targets that code may reach, as labels of the adapter. -/
def Jumps (labels : LabelContext) (out : List FVarId) (B : Nat → Prop) : Prop :=
  ∀ x ∈ out, ∀ l, findLabel? labels x = some l → B l

theorem jumps_inside {labels : LabelContext} {out inner : List FVarId} {B : Nat → Prop} {c : Prop} {l : FVarId}
    (jumps : Jumps labels out B) (sub : ∀ x ∈ inner.filter (·.name != l.name), x ∈ out)
    (caught : inner.any (·.name == l.name) = true → c) : Jumps (some l :: labels) inner (under c B) := by
  intro x mem k index
  simp only [findLabel?] at index
  split at index
  · next e =>
    cases index
    exact caught (List.any_eq_true.mpr ⟨x, mem, by rw [beq_iff_eq] at e ⊢; exact e.symm⟩)
  · next ne =>
    obtain ⟨k, at_, rfl⟩ := Option.map_eq_some_iff.mp index
    exact jumps x (sub x (List.mem_filter.mpr ⟨mem, by rw [bne_iff_ne]; exact fun e => ne (beq_iff_eq.mpr e.symm)⟩)) k at_

theorem jumps_if {labels : LabelContext} {out inner : List FVarId} {B : Nat → Prop} {c : Prop}
    (jumps : Jumps labels out B) (sub : ∀ x ∈ inner, x ∈ out) : Jumps (none :: labels) inner (under c B) := by
  intro x mem k index
  simp only [findLabel?] at index
  obtain ⟨k, at_, rfl⟩ := Option.map_eq_some_iff.mp index
  exact jumps x (sub x mem) k at_

theorem at_start {stack : OperandStack} {flow : Flow} (ok : checkInstructions ctx (some stack) p = .ok flow) :
    At ctx flow.branches flow.fallthrough.isSome p 0 := ⟨stack, flow, ok, fun _ h => h, fun h => h⟩

theorem Sees.labels {m : Module} {f : Function} (h : Sees m f ctx) (labels : List LabelTarget) :
    Sees m f { ctx with labels } := ⟨h.local_, h.call⟩

theorem block_live {b : FVarId} {q : List Instruction} {stack : OperandStack} {x : Flow} {m : Module} {f : Function}
    (sees : Sees m f ctx) (h : checkInstruction ctx (some stack) (.block b q) = .ok x) :
    ∃ (ctx' : CheckContext) (y : Flow), Sees m f ctx' ∧ At ctx' y.branches y.fallthrough.isSome q 0 ∧
      x.fallthrough.isSome = (y.fallthrough.isSome || y.branches.any (·.name == b.name)) ∧
      x.branches = y.branches.filter (·.name != b.name) := by
  rw [checkInstruction] at h
  cases inner : checkInstructions { ctx with labels := { fvarId := b, stack? := some stack } :: ctx.labels } (some stack) q with
  | error e => simp only [inner, bind, Except.bind] at h; cases h
  | ok y =>
    refine ⟨_, y, sees.labels _, at_start inner, ?_⟩
    simp only [inner, bind, Except.bind, pure, Except.pure] at h
    cases f : y.fallthrough <;> simp only [f] at h
    · cases h
      cases y.branches.any (·.name == b.name) <;> simp
    · split at h
      · cases h; simp
      · cases h

theorem loop_live {b : FVarId} {q : List Instruction} {stack : OperandStack} {x : Flow} {m : Module} {f : Function}
    (sees : Sees m f ctx) (h : checkInstruction ctx (some stack) (.loop b q) = .ok x) :
    ∃ (ctx' : CheckContext) (y : Flow), Sees m f ctx' ∧ At ctx' y.branches y.fallthrough.isSome q 0 ∧
      x.fallthrough.isSome = y.fallthrough.isSome ∧ x.branches = y.branches.filter (·.name != b.name) := by
  rw [checkInstruction] at h
  cases inner : checkInstructions { ctx with labels := { fvarId := b, stack? := some stack } :: ctx.labels } (some stack) q with
  | error e => simp only [inner, bind, Except.bind] at h; cases h
  | ok y =>
    refine ⟨_, y, sees.labels _, at_start inner, ?_⟩
    simp only [inner, bind, Except.bind, pure, Except.pure] at h
    cases f : y.fallthrough <;> simp only [f] at h
    · cases h; simp
    · split at h
      · cases h; simp
      · cases h

theorem if_live {q q' : List Instruction} {stack : OperandStack} {x : Flow}
    (h : checkInstruction ctx (some stack) (.ifElse q q') = .ok x) :
    ∃ (y z : Flow), At ctx y.branches y.fallthrough.isSome q 0 ∧ At ctx z.branches z.fallthrough.isSome q' 0 ∧
      x.fallthrough.isSome = (y.fallthrough.isSome || z.fallthrough.isSome) ∧ x.branches = y.branches ++ z.branches := by
  obtain ⟨s, y, z, live, a, b, c, e⟩ := ifElse_flow h
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp (live.trans rfl)
  exact ⟨y, z, at_start a, at_start b, c, e⟩

/-! ## The stack around a call -/

theorem compatible {a b : AbiKind} (h : a.leanCompatible b = true) :
    a.valueType = b.valueType ∧ (a = .usize ↔ b = .usize) := by
  cases a <;> cases b <;> first | exact absurd h (by decide) | exact ⟨rfl, by simp⟩

/-- The last kinds on the stack fit the expected ones. -/
theorem pop_ok {name : Lean.Name} {below top expected rest : OperandStack} (size : top.length = expected.length)
    (h : popKinds name (below ++ top) expected = .ok rest) :
    rest = below ∧ ∀ (j : Nat) a, top[j]? = some a → ∃ b, expected[j]? = some b ∧ a.leanCompatible b = true := by
  have len : (below ++ top).length - expected.length = below.length := by rw [List.length_append]; omega
  unfold popKinds at h
  simp only [bind, Except.bind, pure, Except.pure, len, List.take_left', List.drop_left'] at h
  split at h
  · cases h
  split at h
  · next ok =>
    cases h
    refine ⟨rfl, fun j a at_ => ?_⟩
    have low := (List.getElem?_eq_some_iff.mp at_).1
    have at' : expected[j]? = some expected[j] := List.getElem?_eq_getElem (by omega)
    refine ⟨_, at', ?_⟩
    unfold stackMatches at ok
    rw [Bool.and_eq_true, List.all_eq_true] at ok
    exact ok.2 (a, expected[j]) (List.mem_of_getElem? (i := j) (by rw [List.getElem?_zip_eq_some]; exact ⟨at_, at'⟩))
  · cases h

theorem pushes {ctx : CheckContext} (as : List FVarId) {stack : OperandStack} {p : List Instruction} {flow : Flow}
    (h : checkInstructions ctx (some stack) (as.map Instruction.localGet ++ p) = .ok flow) :
    ∃ (ks : List AbiKind) (flow' : Flow), ks.length = as.length ∧
      (∀ (j : Nat) a, as[j]? = some a → ∃ k, ks[j]? = some k ∧ ctx.localKind? a = some k) ∧
      checkInstructions ctx (some (stack ++ ks)) p = .ok flow' := by
  induction as generalizing stack flow with
  | nil => exact ⟨[], flow, rfl, fun j a at_ => (nomatch at_), by rw [List.append_nil]; exact h⟩
  | cons a as ih =>
    obtain ⟨x, y, one, rest, _⟩ := check_cons h
    rw [checkInstruction] at one
    cases kind : ctx.localKind? a with
    | none => simp only [kind] at one; cases one
    | some k =>
      simp only [kind] at one
      cases one
      obtain ⟨ks, flow', len, kinds, ok⟩ := ih rest
      refine ⟨k :: ks, flow', by simp [len], fun j b at_ => ?_, by rw [List.append_assoc] at ok; exact ok⟩
      cases j with
      | zero => cases at_; exact ⟨k, rfl, kind⟩
      | succ j => exact kinds j b at_

end FirTalos.DecrementPass

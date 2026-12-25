import FirTalos.Binary.DecrementRules

/-!
# Typing of the calls that the analysis reads

`typed_of_check` proves `CallsTyped` from the test `typedFunction`. The module
validator checks more, but only for code that can be reached.
-/

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentCallSite
open Lean (FVarId)
open private LocalFacts RefinementState RefinementState.function RefinementState.facts from Fir.Wasm.Emit.ResidentCallSite

/-! ## Locals with a shape are words -/

theorem Within.trans {a b c : List Instruction} (h : Within a b) (h' : Within b c) : Within a c := by
  induction h' with
  | self => exact h
  | block _ at_ ih => exact ih.block at_
  | loop _ at_ ih => exact ih.loop at_
  | yes _ at_ ih => exact ih.yes at_
  | no _ at_ ih => exact ih.no at_

theorem within_equal {t : CallTarget} {L : LocalKinds} {F : LocalFacts} {r : ConditionalResultRefinement} {x : FVarId}
    {p q : List Instruction} (h : Within p q) (eq : hits t L F r p x = writes p x) : hits t L F r q x = writes q x := by
  induction h with
  | self => exact eq
  | block _ at_ ih => exact equal_block ih at_
  | loop _ at_ ih => exact equal_loop ih at_
  | yes _ at_ ih => exact (equal_if ih at_).1
  | no _ at_ ih => exact (equal_if ih at_).2

theorem written_at {x : FVarId} (p : List Instruction) (h : 0 < writes p x) :
    ∃ (q : List Instruction) (n : Nat), Within p q ∧ q[n]? = some (Instruction.localSet x) := by
  rw [writes_sum] at h
  obtain ⟨n, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h)
  cases at_ : p[n]? with
  | none => rw [at_] at h; exact absurd rfl h
  | some e =>
    rw [at_] at h
    simp only [Option.map_some, Option.getD_some] at h
    by_cases set : setHere x e = 0
    · rw [set, Nat.zero_add] at h
      have smaller := List.sizeOf_lt_of_mem (List.mem_of_getElem? at_)
      cases e <;> simp only [inner] at h <;> try exact absurd rfl h
      case block l b =>
        obtain ⟨q, k, a, c⟩ := written_at b (Nat.pos_iff_ne_zero.mpr h)
        exact ⟨q, k, (Within.self.block at_).trans a, c⟩
      case loop l b =>
        obtain ⟨q, k, a, c⟩ := written_at b (Nat.pos_iff_ne_zero.mpr h)
        exact ⟨q, k, (Within.self.loop at_).trans a, c⟩
      case ifElse b b' =>
        by_cases zero : writes b x = 0
        · rw [zero, Nat.zero_add] at h
          obtain ⟨q, k, a, c⟩ := written_at b' (Nat.pos_iff_ne_zero.mpr h)
          exact ⟨q, k, (Within.self.no at_).trans a, c⟩
        · obtain ⟨q, k, a, c⟩ := written_at b (Nat.pos_iff_ne_zero.mpr zero)
          exact ⟨q, k, (Within.self.yes at_).trans a, c⟩
    · exact ⟨p, n, .self, by rw [at_, setHere_eq.mp set]⟩
termination_by sizeOf p
decreasing_by
  all_goals
    simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec, Instruction.ifElse.sizeOf_spec] at smaller
    omega

variable {rewrites : Array Rewrite} {f : Function}

/-- A local that has a shape after the analysis is an `i32` of Wasm. -/
theorem shape_word (none : NoPositive rewrites) (named : Named rewrites) (typed : CallsTyped rewrites f)
    (distinct : Distinct f) {i : Nat} {s : Shape} (h : shapeAt rewrites f i = some s) :
    (kindAt f i).map abiKind = some .i32 := by
  unfold shapeAt at h
  cases at_ : (slots f)[i]? with
  | none => rw [at_] at h; cases h
  | some y =>
    obtain ⟨x, k⟩ := y
    rw [at_, Option.bind_some] at h
    have kind : kindAt f i = some k := by unfold kindAt; rw [at_]; rfl
    rw [kind, Option.map_some]
    split at h
    · next fact =>
      obtain a | ⟨V, w, r, a, b, c1, c2, c3, c4, eq, pos⟩ := (last_rounds f).gives none (first_sane f) fact
      · obtain ⟨j, at'⟩ := List.getElem?_of_mem (intrinsic_iff.mp a).1
        have := (at_index distinct at').2
        rw [(at_index distinct at_).2] at this
        cases this
        rfl
      · rw [a.refined.body] at eq pos
        obtain ⟨q, n, within, set⟩ := written_at _ pos
        obtain ⟨name, e⟩ := named w c1 r c2
        obtain ⟨c, rfl, call, args⟩ := equal_set e (within_equal within eq) set
        obtain ⟨s', as, rfl, len, gets⟩ := match_gets args
        rw [(typed within w c1 r c2 call set len fun j a e => (gets j a e).1).1 k (at_index distinct at_).2]
    · cases h

/-! ## The test -/

/-- The local kinds around a call of the target of `w` at position `n`. -/
def typedCall (f : Function) (w : Rewrite) (n : Nat) (q : List Instruction) : Bool :=
  match w.target, q[n]?, q[n + 1]? with
  | .declaration a, some (.call (.declaration b)), some (.localSet x) =>
    a != b || ((findLocalKind? (slots f) x).all (fun k => abiKind k == .i32) && usizeVar f x == usizeResult w &&
      ((List.range n).any (fun j => match q[j]? with | some (.localGet _) => false | _ => true) ||
        (List.range n).all fun j => match q[j]? with | some (.localGet a) => usizeVar f a == usizeParam w j | _ => true))
  | _, _, _ => true

def typedHere (rewrites : Array Rewrite) (f : Function) (q : List Instruction) : Bool :=
  rewrites.toList.all fun w => w.conditionalResultRefinement?.all fun r => typedCall f w r.argumentKinds.size q

mutual
def typedInstruction (rewrites : Array Rewrite) (f : Function) : Instruction → Bool
  | .block _ b | .loop _ b => typedCode rewrites f b
  | .ifElse b b' => typedCode rewrites f b && typedCode rewrites f b'
  | _ => true
def typedCode (rewrites : Array Rewrite) (f : Function) : List Instruction → Bool
  | [] => true
  | i :: p => typedHere rewrites f (i :: p) && typedInstruction rewrites f i && typedCode rewrites f p
end

/-- The calls that the analysis reads agree with the signatures of the rules. -/
def typedFunction (rewrites : Array Rewrite) (f : Function) : Bool := typedCode rewrites f f.body

theorem code_at {p : List Instruction} (h : typedCode rewrites f p = true) {n : Nat} {i : Instruction}
    (at_ : p[n]? = some i) : typedHere rewrites f (p.drop n) = true ∧ typedInstruction rewrites f i = true := by
  induction p generalizing n with
  | nil => cases at_
  | cons j p ih =>
    simp only [typedCode, Bool.and_eq_true] at h
    cases n with
    | zero => cases at_; exact h.1
    | succ n => exact ih h.2 at_

theorem code_within {p q : List Instruction} (h : typedCode rewrites f p = true) (within : Within p q) :
    typedCode rewrites f q = true := by
  induction within with
  | self => exact h
  | block _ at_ ih => simpa only [typedInstruction] using (code_at ih at_).2
  | loop _ at_ ih => simpa only [typedInstruction] using (code_at ih at_).2
  | yes _ at_ ih =>
    have := (code_at ih at_).2
    simp only [typedInstruction, Bool.and_eq_true] at this
    exact this.1
  | no _ at_ ih =>
    have := (code_at ih at_).2
    simp only [typedInstruction, Bool.and_eq_true] at this
    exact this.2

theorem typed_of_check (named : Named rewrites) (h : typedFunction rewrites f = true) : CallsTyped rewrites f := by
  intro p within w mem r some_ s as x call set len gets
  obtain ⟨name, target⟩ := named w mem r some_
  obtain ⟨i, at_⟩ : ∃ i, p[s]? = some i := by
    have := (List.getElem?_eq_some_iff.mp call).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have here := (code_at (code_within h within) at_).1
  simp only [typedHere, List.all_eq_true, Array.mem_toList_iff] at here
  have here := here w mem
  rw [some_, Option.all_some] at here
  rw [target] at call
  simp only [typedCall, target, List.getElem?_drop, call, ← Nat.add_assoc, set, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at here
  obtain ⟨⟨word, result⟩, args⟩ := here
  have get : ∀ j, j < r.argumentKinds.size → ∃ a, as[j]? = some a ∧ p[s + j]? = some (.localGet a) := fun j low =>
    ⟨_, List.getElem?_eq_getElem (by omega), gets j _ (List.getElem?_eq_getElem (by omega))⟩
  refine ⟨fun k e => ?_, result, fun j a e => ?_⟩
  · rw [e, Option.all_some] at word
    exact eq_of_beq word
  · rw [Bool.or_eq_true] at args
    obtain args | args := args
    · obtain ⟨j, low, no⟩ := List.any_eq_true.mp args
      obtain ⟨a, _, e⟩ := get j (List.mem_range.mp low)
      rw [e] at no
      cases no
    · have low : j < r.argumentKinds.size := by have := (List.getElem?_eq_some_iff.mp e).1; omega
      have := List.all_eq_true.mp args j (List.mem_range.mpr low)
      rw [gets j a e] at this
      exact eq_of_beq this

end FirTalos.DecrementPass

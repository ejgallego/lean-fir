module

public import FirTalos.Binary.HelperStays
public import FirTalos.Binary.TailStable
import all FirTalos.Binary.TailStable
import all Fir.Wasm.Emit.ResidentCache

/-!
# A helper that calls itself at its end

`Settled` asks that a helper has no call of itself at its end, and then no step of the linker changes it. The function that
marks a graph has such a call when a closure captures an object. Until the linker's last pass it stays as it was installed
(`Firm`). The last pass turns the call into a loop, and after that the function is `Settled`. `Ship` relates the installed
function to what is in the module at any point of the run.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.HelperStays
open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (regl reglOne bind_ok PlanResult planCode batch_subst planTargets_defined)
open Fir.Wasm.Emit.TailCall (zeroValue)
open Fir.Wasm.Emit.TailCall (parameterAssignments localInitializations)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall rewriteInstructions rewriteInstruction
  freshLoopLabel functionBodyFallsThrough)
open Fir.Wasm.Emit.TailCall (restartInstructions)
open private tail_stable Ends Last restart_zero from FirTalos.Binary.TailStable
open Fir.Wasm.Emit.ResidentLinker (rewriteFunctionBatch RewritePlan RewritePlan.callSiteRewrites
  helperTailCalls)

/-! ## The relation -/

/-- `g` is `f` as the linker ships it: as it is, or after the last pass. The kinds of the locals can change before the last
pass, and that pass reads them, so the function in between is named. -/
def Ship (f g : Function) : Prop := Same f g ∨ ∃ f', Same f f' ∧ Same (TailCall.rewriteFunction f').1 g

theorem Ship.refl (f : Function) : Ship f f := .inl (.refl f)

theorem Ship.same {f g h : Function} (ship : Ship f g) (more : Same g h) : Ship f h := by
  rcases ship with same | ⟨f', one, two⟩
  · exact .inl (same.trans more)
  · exact .inr ⟨f', one, two.trans more⟩

theorem Ship.first {f g h : Function} (same : Same f g) (ship : Ship g h) : Ship f h := by
  rcases ship with more | ⟨f', one, two⟩
  · exact .inl (same.trans more)
  · exact .inr ⟨f', same.trans one, two⟩

theorem Ship.name {f g : Function} (ship : Ship f g) : g.name = f.name := by
  rcases ship with same | ⟨f', one, two⟩
  · exact same.name
  · exact (two.name.trans (TailCall.rewriteFunction_preservesHeader f').1).trans one.name

/-! ## What the last pass keeps -/

/-- The instructions that the last pass puts in the place of a call. -/
def Restarts : Instruction → Prop
  | .localSet _ | .i32Const .. | .i64Const .. | .f64Const _ | .f32ReinterpretI32 _ | .br _ | .ret => True
  | _ => False

/-- A property of code that is read through blocks, and that the instructions of a restart have. -/
structure Through (Q : List Instruction → Prop) (Q1 : Instruction → Prop) : Prop where
  nil : Q []
  cons : ∀ {i p}, Q1 i → Q p → Q (i :: p)
  parts : ∀ {i p}, Q (i :: p) → Q1 i ∧ Q p
  block : ∀ {l b}, Q1 (.block l b) ↔ Q b
  loop : ∀ {l b}, Q1 (.loop l b) ↔ Q b
  ifElse : ∀ {a b}, Q1 (.ifElse a b) ↔ Q a ∧ Q b
  plain : ∀ {i}, Restarts i → Q1 i

section
variable {Q : List Instruction → Prop} {Q1 : Instruction → Prop}

theorem Through.append (t : Through Q Q1) {p q : List Instruction} (a : Q p) (b : Q q) : Q (p ++ q) := by
  induction p with
  | nil => exact b
  | cons i p ih => exact t.cons (t.parts a).1 (ih (t.parts a).2)

theorem Through.all (t : Through Q Q1) {p : List Instruction} (all : ∀ i ∈ p, Restarts i) : Q p := by
  induction p with
  | nil => exact t.nil
  | cons i p ih => exact t.cons (t.plain (all i (by simp))) (ih fun j mem => all j (by simp [mem]))

theorem restart_plain (f : Function) (l : FVarId) : ∀ i ∈ restartInstructions f l, Restarts i := by
  intro i mem
  simp only [restartInstructions, parameterAssignments, localInitializations, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_singleton] at mem
  rcases mem with ((⟨x, _, rfl⟩ | ⟨⟨x, k⟩, _, mem⟩) | rfl)
  · trivial
  · split at mem
    · simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with zero | rfl
      · rcases restart_zero _ _ zero with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl) <;> trivial
      · trivial
    · contradiction
  · trivial

mutual
theorem Through.rewrite (t : Through Q Q1) (f : Function) (l : FVarId) {r : List Instruction} (restart : Q r) :
    ∀ p, Q p → Q (rewriteInstructions f l r p).1
  | p, h => by
    rw [rewriteInstructions.eq_def]
    split
    · split
      · exact restart
      · exact h
    · split
      · exact restart
      · exact h
    · next i p _ _ =>
      have both := t.parts h
      exact t.cons (t.rewriteOne f l restart i both.1) (t.rewrite f l restart p both.2)
    · exact t.nil
termination_by p => sizeOf p
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  omega
theorem Through.rewriteOne (t : Through Q Q1) (f : Function) (l : FVarId) {r : List Instruction} (restart : Q r) :
    ∀ i, Q1 i → Q1 (rewriteInstruction f l r i).1
  | i, h => by
    rw [rewriteInstruction.eq_def]
    split
    · exact t.block.mpr (t.rewrite f l restart _ (t.block.mp h))
    · exact t.loop.mpr (t.rewrite f l restart _ (t.loop.mp h))
    · exact t.ifElse.mpr ⟨t.rewrite f l restart _ (t.ifElse.mp h).1, t.rewrite f l restart _ (t.ifElse.mp h).2⟩
    · exact h
termination_by i => sizeOf i
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  omega
end

/-- The last pass keeps the property for the code of a function. -/
theorem Through.rewritten (t : Through Q Q1) (f : Function) (h : Q f.body) : Q (TailCall.rewriteFunction f).1.body := by
  unfold TailCall.rewriteFunction
  split
  · exact h
  · have body := t.rewrite f (freshLoopLabel f) (t.all (restart_plain f (freshLoopLabel f))) f.body h
    dsimp only
    refine t.cons (t.loop.mpr ?_) t.nil
    split
    · exact t.append body (t.cons (t.plain trivial) t.nil)
    · exact body
end

theorem calls_through (P : Name → Prop) (W : RuntimeOp → Prop) : Through (Calls P · W) (CallsOne P · W) where
  nil := by rw [Calls]; trivial
  cons a b := by rw [Calls]; exact ⟨a, b⟩
  parts h := by rw [Calls] at h; exact h
  block := by intro l b; rw [CallsOne]
  loop := by intro l b; rw [CallsOne]
  ifElse := by intro a b; rw [CallsOne]
  plain {i} h := by show CallsOne P _ W; cases i <;> first | exact h.elim | (rw [CallsOne] <;> simp)

theorem still_through : Through Still (fun i => ∀ ρ, reglOne ρ i = i) where
  nil := Still.nil
  cons := Still.cons
  parts h := ⟨fun ρ => by have := h ρ; rw [regl] at this; exact (List.cons.inj this).1,
    fun ρ => by have := h ρ; rw [regl] at this; exact (List.cons.inj this).2⟩
  block := ⟨fun h ρ => by have := h ρ; rw [reglOne] at this; exact (Instruction.block.inj this).2, fun h ρ => by rw [reglOne, h]⟩
  loop := ⟨fun h ρ => by have := h ρ; rw [reglOne] at this; exact (Instruction.loop.inj this).2, fun h ρ => by rw [reglOne, h]⟩
  ifElse := ⟨fun h => ⟨fun ρ => by have := h ρ; rw [reglOne] at this; exact (Instruction.ifElse.inj this).1,
    fun ρ => by have := h ρ; rw [reglOne] at this; exact (Instruction.ifElse.inj this).2⟩, fun h ρ => by rw [reglOne, h.1, h.2]⟩
  plain {i} h := fun ρ => by cases i <;> first | exact h.elim | (rw [reglOne] <;> simp)

/-- The code ends in a conditional. -/
def Closes (p : List Instruction) : Prop := ∃ xs a b, p = xs ++ [.ifElse a b]

/-- After the last pass a helper that ends in a conditional does not call itself at its end any more. -/
theorem tail_settled {f : Function} (firm : Firm f) (closes : Closes f.body) : Settled (TailCall.rewriteFunction f).1 where
  name := by rw [(TailCall.rewriteFunction_preservesHeader f).1]; exact firm.name
  calls := (calls_through _ _).rewritten f firm.calls
  tail := by
    obtain ⟨xs, a, b, eq⟩ := closes
    exact tail_stable f ⟨xs, .ifElse a b, eq, trivial⟩

theorem Ship.still {f g : Function} (ship : Ship f g) (still : Still f.body) : Still g.body := by
  rcases ship with same | ⟨f', one, two⟩
  · rw [same.body]; exact still
  · rw [two.body]; exact still_through.rewritten f' (by rw [one.body]; exact still)

/-! ## A plan -/

section
open FirTalos.Linker (Code subst substOne)

/-- `plan_one` for a helper that may call itself at its end. -/
theorem plan_firm {steps : Array ResidentLinker.Step} {m n p : Fir.Wasm.Module} {plan : RewritePlan} (r : PlanResult steps m n p plan)
    {g : Function} (at_ : g ∈ m.functions) (firm : Firm g) (calls : Calls (fun n => ∃ g ∈ m.functions, g.name = n) g.body) :
    ∃ h ∈ n.functions, Same g h := by
  obtain ⟨out, mapped, eq⟩ := r.functions
  have one : ∀ h, rewriteFunctionBatch plan g = .ok h → Same g h := by
    intro h ok
    unfold rewriteFunctionBatch at ok
    obtain ⟨x, first, ok⟩ := bind_ok ok
    have refined := refine_same (RewritePlan.callSiteRewrites plan) g
    have first := FirTalos.Binary.CompiledAbi.mapError_ok first
    cases reserve_firm (by rw [r.sites]; exact sites_outside _ _) (refined.firm firm) first
    split at ok
    · cases ok; exact refined
    · cases ok
      refine refined.trans ⟨rfl, rfl, rfl, rfl, ?_⟩
      dsimp only
      rw [batch_subst]
      refine subst_fixed (P := fun n => ∃ g ∈ m.functions, g.name = n) ?_ _ (by rw [refined.body]; exact calls)
      rintro n ⟨k, at_, rfl⟩
      rcases r.code (.declaration k.name) with keep | ⟨i, _, target, _⟩
      · exact keep
      · exact absurd (Array.mem_of_getElem? target) (planTargets_defined at_)
  obtain ⟨h, at_, ok⟩ := mapM_image mapped g at_
  exact ⟨h, by rw [eq]; exact Array.mem_append_left _ at_, one h ok⟩
end

/-! ## Through the run -/

/-- A helper that may call itself at its end, in a module that has it and the functions that it calls. -/
structure Carried (a : Array Function) (f : Function) : Prop where
  firm : Firm f
  closes : Closes f.body
  here : ∃ g ∈ a, Ship f g
  calls : Calls (fun n => ∃ g ∈ a, g.name = n) f.body

/-- A part of the linker that keeps names, keeps helpers, and makes of a helper that calls itself at its end what ships. -/
theorem Carried.next {a b : Array Function} {f : Function} (c : Carried a f) (names : ∀ g ∈ a, ∃ h ∈ b, h.name = g.name)
    (firm : ∀ g ∈ a, Firm g → Calls (fun n => ∃ k ∈ a, k.name = n) g.body → ∃ h ∈ b, Ship g h)
    (settled : ∀ g ∈ a, Settled g → Calls (fun n => ∃ k ∈ a, k.name = n) g.body → ∃ h ∈ b, Same g h) : Carried b f where
  firm := c.firm
  closes := c.closes
  calls := c.calls.imp (fun n ⟨g, mem, name⟩ => let ⟨h, there, same⟩ := names g mem; ⟨h, there, same.trans name⟩) _
  here := by
    obtain ⟨g, mem, same | ⟨f', one, two⟩⟩ := c.here
    · obtain ⟨h, there, ship⟩ := firm g mem (same.firm c.firm) (by rw [same.body]; exact c.calls)
      exact ⟨h, there, ship.first same⟩
    · have ok : Settled (TailCall.rewriteFunction f').1 := tail_settled (one.firm c.firm) (by rw [one.body]; exact c.closes)
      obtain ⟨h, there, more⟩ := settled g mem (two.settled ok) (by
        rw [two.body]
        exact (calls_through _ _).rewritten f' (by rw [one.body]; exact c.calls))
      exact ⟨h, there, .inr ⟨f', one, two.trans more⟩⟩

theorem Carried.plan {steps : Array ResidentLinker.Step} {m n p : Fir.Wasm.Module} {plan : RewritePlan} (r : PlanResult steps m n p plan)
    {f : Function} (c : Carried m.functions f) (names : ∀ g ∈ m.functions, ∃ h ∈ n.functions, h.name = g.name) : Carried n.functions f :=
  c.next names (fun _ mem firm calls => let ⟨h, there, same⟩ := plan_firm r mem firm calls; ⟨h, there, .inl same⟩)
    (fun _ mem settled calls => plan_one r mem settled calls)

theorem Carried.track {W : RuntimeOp → Prop} {a b : Array Function} {f : Function} (c : Carried a f) (t : Track W a b) : Carried b f :=
  c.next
    (fun g mem => by
      obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
      obtain ⟨h, there, link⟩ := t i g at_
      exact ⟨h, Array.mem_of_getElem? there, link.name⟩)
    (fun g mem firm _ => by
      obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
      obtain ⟨h, there, same⟩ := t.firm at_ firm
      exact ⟨h, Array.mem_of_getElem? there, .inl same⟩)
    (fun g mem settled _ => t.stay g mem settled)

/-- The last pass makes the second form of `Ship`, or leaves the function when it stands before the helpers. -/
theorem Carried.tails {m : Fir.Wasm.Module} {f : Function} (c : Carried m.functions f) (n : Nat) : Carried (helperTailCalls n m).functions f :=
  c.next
    (fun g mem => by
      obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
      refine ⟨(helperTailCalls n m).functions[i]'(by simpa [helperTailCalls] using lt), Array.getElem_mem _, ?_⟩
      simp only [helperTailCalls, Array.getElem_mapIdx]
      split
      · rfl
      · exact (TailCall.rewriteFunction_preservesHeader _).1)
    (fun g mem _ _ => by
      obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
      by_cases small : i < n
      · exact ⟨m.functions[i], Array.mem_iff_getElem.mpr ⟨i, by simpa [helperTailCalls] using lt, by simp [helperTailCalls, small]⟩, .refl _⟩
      · exact ⟨_, Array.mem_iff_getElem.mpr ⟨i, by simpa [helperTailCalls] using lt,
          by simp only [helperTailCalls, Array.getElem_mapIdx, small, ite_false]⟩, .inr ⟨_, .refl _, .refl _⟩⟩)
    (fun g mem settled _ => tails_stay n m g mem settled)

/-! ## The function that marks a graph -/

section
open private opaqueBody from Fir.Wasm.Emit.ResidentCache
open Fir.Wasm.Emit.ResidentCache (markPersistentName markPersistentFunction descriptorBody
  ownedBody liveBody alignedBody canonicalFreedBody markSlots markCaptureChild
  descriptorOwnedFields equalsConst trapWhenTrue requireTrue)

/-- The instructions of the marker, besides blocks. It calls itself and the function that reads the frontier. -/
def MarkerCode : Instruction → Prop
  | .call (.declaration n) => n = markPersistentName ∨ n = ResidentAllocator.frontierName
  | .localGet _ | .localSet _ | .i32Const .. | .i32And | .i32Add | .i32Load .. | .i32Store .. | .i32LtU | .i32Eq | .ret
  | .unreachable | .br _ => True
  | _ => False

macro "through" t:ident leaf:ident : tactic => `(tactic| repeat' first
  | assumption
  | exact Through.nil $t
  | refine Through.cons $t ?_ ?_
  | refine (Through.ifElse $t).mpr ⟨?_, ?_⟩
  | refine (Through.loop $t).mpr ?_
  | exact $leaf _ (.inl rfl)
  | exact $leaf _ (.inr rfl)
  | exact $leaf _ trivial)

variable {Q : List Instruction → Prop} {Q1 : Instruction → Prop}

theorem fields_through (t : Through Q Q1) (leaf : ∀ i, MarkerCode i → Q1 i) (d : Array AbiKind) {rest : List Instruction} (last : Q rest) :
    Q (descriptorOwnedFields d ++ rest) := by
  unfold descriptorOwnedFields
  generalize d.toList.zipIdx = xs
  induction xs with
  | nil => exact last
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc]
    dsimp only
    split
    · simp only [markCaptureChild, List.cons_append, List.nil_append]
      through t leaf
    · exact ih

theorem slots_through (t : Through Q Q1) (leaf : ∀ i, MarkerCode i → Q1 i) (l : FVarId) : Q (markSlots l) := by
  unfold markSlots
  through t leaf

theorem descriptors_through (t : Through Q Q1) (leaf : ∀ i, MarkerCode i → Q1 i) (ds : Array (Array AbiKind)) :
    ∀ (k i : Nat), ds.size - i = k → ∀ p, descriptorBody ds i = .ok p → Q p := by
  intro k
  induction k with
  | zero =>
    intro i left p ok
    rw [descriptorBody] at ok
    split at ok
    · omega
    · cases ok
      through t leaf
  | succ k ih =>
    intro i left p ok
    rw [descriptorBody] at ok
    split at ok
    · simp only [Bind.bind, Except.bind] at ok
      split at ok
      · cases ok
      · cases more : descriptorBody ds (i + 1) with
        | error e => simp [more] at ok
        | ok rest =>
          simp only [more, pure, Except.pure, Except.ok.injEq] at ok
          subst ok
          have rest := ih (i + 1) (by omega) rest more
          have own := fields_through t leaf ds[i] (rest := [.ret]) (by through t leaf)
          simp only [equalsConst, List.cons_append, List.nil_append]
          through t leaf
    · cases ok
      through t leaf

theorem freed_through (t : Through Q Q1) (leaf : ∀ i, MarkerCode i → Q1 i) : Q canonicalFreedBody := by
  unfold canonicalFreedBody
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [requireTrue, trapWhenTrue, equalsConst, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.append_nil]
  through t leaf

/-- A property that the instructions of the marker have holds of its code. -/
theorem marker_through (t : Through Q Q1) (leaf : ∀ i, MarkerCode i → Q1 i) {ds : Array (Array AbiKind)} {f : Function}
    (made : markPersistentFunction ds = .ok f) : Q f.body := by
  unfold markPersistentFunction at made
  simp only [Bind.bind, Except.bind] at made
  split at made
  · cases made
  split at made
  · cases made
  next aligned alignedOk =>
  cases made
  unfold alignedBody at alignedOk
  cases lived : liveBody ds with
  | error e => simp [lived, Bind.bind, Except.bind] at alignedOk
  | ok live =>
    simp only [lived, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at alignedOk
    subst alignedOk
    unfold liveBody at lived
    cases owned : ownedBody ds with
    | error e => simp [owned, Bind.bind, Except.bind] at lived
    | ok own =>
      simp only [owned, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at lived
      subst lived
      unfold ownedBody at owned
      cases shaped : descriptorBody ds 0 with
      | error e => simp [shaped, Bind.bind, Except.bind] at owned
      | ok closure =>
        simp only [shaped, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at owned
        subst owned
        have closure := descriptors_through t leaf ds _ 0 rfl closure shaped
        have slots := slots_through t leaf
        have freed := freed_through t leaf
        simp only [opaqueBody, requireTrue, trapWhenTrue, equalsConst, List.cons_append, List.nil_append]
        through t leaf

theorem marker_name {ds : Array (Array AbiKind)} {f : Function} (made : markPersistentFunction ds = .ok f) : f.name = markPersistentName := by
  unfold markPersistentFunction at made
  simp only [Bind.bind, Except.bind] at made
  split at made
  · cases made
  split at made
  · cases made
  cases made
  rfl

/-- The marker calls itself and the function that reads the frontier. -/
theorem marker_calls {ds : Array (Array AbiKind)} {f : Function} (made : markPersistentFunction ds = .ok f) :
    Calls (fun n => n = markPersistentName ∨ n = ResidentAllocator.frontierName) f.body :=
  marker_through (calls_through _ _) (fun i h => by
    show CallsOne _ i
    cases i with
    | call t => cases t <;> first | exact h.elim | (rw [CallsOne]; exact h)
    | _ => first | exact h.elim | (rw [CallsOne] <;> simp)) made

/-- The marker uses no global. -/
theorem marker_still {ds : Array (Array AbiKind)} {f : Function} (made : markPersistentFunction ds = .ok f) : Still f.body :=
  marker_through still_through (fun i h ρ => by cases i <;> first | exact h.elim | (rw [reglOne] <;> simp)) made

theorem marker_firm {ds : Array (Array AbiKind)} {f : Function} (made : markPersistentFunction ds = .ok f) : Firm f where
  name := by rw [marker_name made]; decide_names
  calls := (marker_calls made).imp (fun n h => by rcases h with rfl | rfl <;> decide_names) _

theorem marker_closes {ds : Array (Array AbiKind)} {f : Function} (made : markPersistentFunction ds = .ok f) : Closes f.body := by
  unfold markPersistentFunction at made
  simp only [Bind.bind, Except.bind] at made
  split at made
  · cases made
  split at made
  · cases made
  cases made
  exact ⟨[_, _, _], _, _, rfl⟩

/-- The marker that is made for `ds` is in the module, in a form in which it ships. -/
def MarkerShips (out : Fir.Wasm.Module) (ds : Array (Array AbiKind)) : Prop :=
  ∃ fm e, markPersistentFunction ds = .ok fm ∧ e ∈ out.functions ∧ Ship fm e
end

end FirTalos.Binary.HelperStays

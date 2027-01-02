module

public import FirTalos.Binary.DecrementFacts

/-!
# The facts are kept by each step

`held`: if each body is `Good`, and declared locals and parameters get values of
their shapes, then all locals have their shapes at each time of a run.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Wasm FirTalos.Correctness FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.SilentRuns
open FirTalos.Binary.Endless Fir.Compiler

section Steps

variable {σ : Type} {m : Module} {env : HostEnv σ} {I : Store σ → Prop} {φ : Nat → Option Shape} {d : Nat → Prop}
  {B : Nat → Prop} {n : Prop} {A K : List Nat} {ls ls' : Locals} {st st' : Store σ} {p : Program}

/-- What a step inside a function does. -/
structure Next (m : Module) (env : HostEnv σ) (I : Store σ → Prop) (φ : Nat → Option Shape) (d : Nat → Prop) (B : Nat → Prop)
    (n : Prop) (A : List Nat)
    (ls ls' : Locals) (p : Program) : Prop where
  slots : Slots φ ls'
  same : ∀ a ∈ A, ls'.get a = ls.get a
  ready : ∃ K, Known K ls' ∧ Ready m env I φ d B n A K ls' p

theorem Next.quiet {K' : List Nat} (slots : Slots φ ls) (known : Known K ls) (sub : K' ⊆ K)
    (params : ls'.params = ls.params) (locals : ls'.locals = ls.locals) (ready : Ready m env I φ d B n A K' ls' p) :
    Next m env I φ d B n A ls ls' p := by
  have same : ∀ a, ls'.get a = ls.get a := fun a => by simp only [Locals.get, params, locals]
  refine ⟨fun i s h => ?_, fun a _ => same a, K', (known.sub sub).same fun a _ => same a, ready⟩
  rw [same]
  exact slots i s h

/-- A group starts with nothing on the stack. -/
theorem Ready.begin (h : Ready m env I φ d B n A K ls p) : (∃ (_ : Good m env I φ d B n A K p), ∀ K' as k i q,
      p = as.map Instruction.localGet ++ .call k :: .localSet i :: q → Group m env I φ K as k i → i ∉ A → i ∉ K' →
      K' ⊆ K → Good m env I φ d B n A K' q → False) ∨
    (∃ K' done todo vs below k i q, p = List.map Instruction.localGet todo ++ .call k :: .localSet i :: q ∧
      Group m env I φ K (done ++ todo) k i ∧ i ∉ A ∧ i ∉ K' ∧ K' ⊆ K ∧ Good m env I φ d B n A K' q ∧
      done.map ls.get = List.map some vs ∧ ls.values = vs.reverse ++ below) ∨
    ∃ i q K' v below, p = .localSet i :: q ∧ ls.values = v :: below ∧ i ∉ A ∧ i ∉ K' ∧ K' ⊆ K ∧
      ((∀ s, φ i = some s → s.Fits v) ∧ Good m env I φ d B n A K' q ∨
        Positive v ∧ (φ i = none ∨ d i) ∧ Good m env I φ d B n A (i :: K') q) := by
  cases h with
  | good g =>
    by_cases c : ∃ K' as k i q, p = List.map Instruction.localGet as ++ .call k :: .localSet i :: q ∧
        Group m env I φ K as k i ∧ i ∉ A ∧ i ∉ K' ∧ K' ⊆ K ∧ Good m env I φ d B n A K' q
    · obtain ⟨K', as, k, i, q, e, a, b, c, f, g⟩ := c
      exact .inr (.inl ⟨K', [], as, [], ls.values, k, i, q, e, a, b, c, f, g, rfl, rfl⟩)
    · exact .inl ⟨g, fun K' as k i q e a b c' f g => c ⟨K', as, k, i, q, e, a, b, c', f, g⟩⟩
  | args a b c e f g h => exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, a, b, c, e, f, g, h⟩)
  | result a b c e f g => exact .inr (.inr ⟨_, _, _, _, _, rfl, a, c, e, f, .inl ⟨b, g⟩⟩)
  | value a b c e f g h => exact .inr (.inr ⟨_, _, _, _, _, rfl, a, e, f, g, .inr ⟨b, c, h⟩⟩)

theorem Ready.flat {i : Instruction} (h : Ready m env I φ d B n A K ls (i :: p)) (slots : Slots φ ls)
    (known : Known K ls) (yes : hostedAtomic i = true) (step : execOne 1 m st ls i env = .Fallthrough st' ls')
    (writes : ∀ j v vs s, i = .localSet j → ls.values = v :: vs → d j → φ j = some s → s.Fits v) :
    Next m env I φ d B n A ls ls' p := by
  have put : ∀ {j v vs K'}, i = .localSet j → ls.values = v :: vs → (∀ s, φ j = some s → s.Fits v) → j ∉ A →
      j ∉ K' → K' ⊆ K → (Good m env I φ d B n A K' p ∨ Positive v ∧ Good m env I φ d B n A (j :: K') p) →
      Next m env I φ d B n A ls ls' p := by
    intro j v vs K' e values fits out out' sub good
    obtain ⟨other, _⟩ | ⟨j', v', vs', e', values', set⟩ := flat_locals yes step
    · exact absurd e (other j)
    cases e.symm.trans e'
    cases values.symm.trans values'
    obtain ⟨a, b, c, at_⟩ := written set slots known fits out out' sub
    refine ⟨a, b, ?_⟩
    obtain good | ⟨pos, good⟩ := good
    · exact ⟨K', c, .good good⟩
    · refine ⟨j :: K', fun a mem => ?_, .good good⟩
      obtain rfl | mem := List.mem_cons.mp mem
      · exact ⟨v, at_, pos⟩
      · exact c a mem
  obtain ⟨good, no⟩ | ⟨K', done, todo, vs, below, k, j, q, e, group, out, out', sub, good, vals, stack⟩ |
    ⟨j, q, K', v, below, e, values, out, out', sub, good⟩ := h.begin
  · generalize whole : i :: p = w at good
    cases good with
    | nil => cases whole
    | stop => cases whole; rw [execOne.eq_def] at step; cases step
    | flat _ other good =>
      cases whole
      obtain ⟨_, a, b⟩ | ⟨j, _, _, e, _⟩ := flat_locals yes step
      · exact .quiet slots known (fun _ h => h) a b (.good good)
      · exact absurd e (other j)
    | call | br | ret | block | loop | iff => cases whole; cases yes
    | set ok out out' sub good =>
      cases whole
      obtain ⟨other, _⟩ | ⟨j, v, vs, e, values, _⟩ := flat_locals yes step
      · exact absurd rfl (other _)
      · cases e
        exact put rfl values (fun s h => ok.elim (fun n => by rw [n] at h; cases h) fun x => writes _ v vs s rfl values x h)
          out out' sub (.inl good)
    | literal lit ok out out' sub good =>
      cases whole
      obtain ⟨c, rfl, odd, pos⟩ | ⟨k, _, _, rfl, _⟩ := lit
      · rw [execOne.eq_def] at step
        cases step
        exact .quiet slots known (fun _ h => h) rfl rfl (.value rfl ⟨c, rfl, odd, pos⟩ ok out out' sub good)
      · cases yes
    | group a b c e f => exact (no _ _ _ _ _ whole a b c e f).elim
  · cases todo with
    | nil => cases e; cases yes
    | cons a todo =>
      cases e
      rw [execOne.eq_def] at step
      dsimp only at step
      split at step
      · next v read =>
        cases step
        refine .quiet slots known (fun _ h => h) rfl rfl
          (.args (done := done ++ [a]) (vs := vs ++ [v]) (below := below) (by simpa using group) out out' sub good ?_ ?_)
        · have read' : ls.get a = some v := read
          rw [List.map_append, List.map_append]
          exact congrArg₂ (· ++ ·) vals (by simpa using read')
        · simp [stack]
      · cases step
  · cases e
    obtain ⟨fits, good⟩ | ⟨pos, ok, good⟩ := good
    · exact put rfl values fits out out' sub (.inl good)
    · exact put rfl values (fun s h => ok.elim (fun n => by rw [n] at h; cases h) fun x => writes _ v below s rfl values x h)
        out out' sub (.inr ⟨pos, good⟩)

theorem Ready.host {k : Nat} {imp : ImportDecl} {h : HostFn σ} {vs : List Value}
    (r : Ready m env I φ d B n A K ls (.call k :: p)) (slots : Slots φ ls) (known : Known K ls)
    (found : m.imports[k]? = some imp) (host : env.funcs[k]? = some h) (inv : I st)
    (ret : h.invoke st (ls.values.take imp.params.length).reverse = .Return vs st') :
    Next m env I φ d B n A ls { ls with values := vs.take imp.results.length ++ ls.values.drop imp.params.length } p := by
  obtain ⟨good, no⟩ | ⟨K', done, todo, vs', below, k', j, q, e, group, out, out', sub, good, vals, stack⟩ |
    ⟨j, q, K', v, below, e, _⟩ := r.begin
  · generalize whole : Instruction.call k :: p = w at good
    cases good with
    | nil | br | stop | ret | set | block | loop | iff => cases whole
    | flat f _ _ => cases whole; exact f.elim
    | call good => cases whole; exact .quiet slots known (fun _ h => h) rfl rfl (.good good)
    | literal lit ok out out' sub good =>
      cases whole
      obtain ⟨c, e, _⟩ | ⟨k, imp', h', e, a, b, none, one, sound⟩ := lit
      · cases e
      · cases e
        cases found.symm.trans a
        cases host.symm.trans b
        rw [none] at ret
        obtain ⟨v, rest, rfl, pos⟩ := sound _ _ _ inv (by simpa using ret)
        refine .quiet slots known (fun _ h => h) rfl rfl
          (.value (v := v) (below := ls.values.drop imp.params.length) ?_ pos ok out out' sub good)
        rw [one]; rfl
    | group a b c e f => exact (no _ _ _ _ _ whole a b c e f).elim
  · cases todo with
    | cons => cases e
    | nil =>
      cases e
      obtain ⟨imp', h', a, b, arity, one, sound⟩ := group
      cases found.symm.trans a
      cases host.symm.trans b
      rw [List.append_nil] at arity sound
      have len : vs'.length = imp.params.length := by
        rw [arity]; simpa using (congrArg List.length vals).symm
      have args : (ls.values.take imp.params.length).reverse = vs' := by
        rw [stack, ← len, ← List.length_reverse, List.take_left, List.reverse_reverse]
      rw [args] at ret
      obtain ⟨v, rest, rfl, fits⟩ := sound ls _ _ _ _ inv slots known vals ret
      refine .quiet slots known (fun _ h => h) rfl rfl
        (.result (v := v) (below := ls.values.drop imp.params.length) ?_ fits out out' sub good)
      rw [one]; rfl
  · cases e

/-- A call of a function of the module is not in a group. -/
theorem Ready.enter {k : Nat} (r : Ready m env I φ d B n A K ls (.call k :: p)) (none : m.imports[k]? = none) :
    Good m env I φ d B n A K p := by
  obtain ⟨good, no⟩ | ⟨K', done, todo, vs', below, k', j, q, e, group, _⟩ | ⟨j, q, K', v, below, e, _⟩ := r.begin
  · generalize whole : Instruction.call k :: p = w at good
    cases good with
    | nil | br | stop | ret | set | block | loop | iff => cases whole
    | flat f _ _ => cases whole; exact f.elim
    | call good => cases whole; exact good
    | literal lit =>
      cases whole
      obtain ⟨c, e, _⟩ | ⟨k, imp', h', e, a, _⟩ := lit
      · cases e
      · cases e; rw [none] at a; cases a
    | group a b c e f => exact (no _ _ _ _ _ whole a b c e f).elim
  · cases todo with
    | cons => cases e
    | nil => cases e; obtain ⟨_, _, a, _⟩ := group; rw [none] at a; cases a
  · cases e

theorem Ready.block {a r : Nat} {b : Program} (h : Ready m env I φ d B n A K ls (.block a r b :: p)) :
    ∃ (live : Prop) (K' : List Nat), K' ⊆ K ∧ Good m env I φ d (under live B) live (K' ++ A) [] b ∧
      (live → Good m env I φ d B n A K' p) := by
  obtain ⟨good, no⟩ | ⟨_, _, todo, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ := h.begin
  · generalize whole : Instruction.block a r b :: p = w at good
    cases good with
    | nil | br | stop | ret | set | loop | iff | call => cases whole
    | flat f _ _ => cases whole; exact f.elim
    | block sub x y => cases whole; exact ⟨_, _, sub, x, y⟩
    | literal lit => cases whole; obtain ⟨c, e, _⟩ | ⟨k, imp', h', e, a, _⟩ := lit <;> cases e
    | group a b c e f => exact (no _ _ _ _ _ whole a b c e f).elim
  · cases todo <;> cases e
  · cases e

theorem Ready.loop {a r : Nat} {b : Program} (h : Ready m env I φ d B n A K ls (.loop a r b :: p)) :
    ∃ (live : Prop) (K' : List Nat), K' ⊆ K ∧ Good m env I φ d (under True B) live (K' ++ A) [] b ∧
      (live → Good m env I φ d B n A K' p) := by
  obtain ⟨good, no⟩ | ⟨_, _, todo, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ := h.begin
  · generalize whole : Instruction.loop a r b :: p = w at good
    cases good with
    | nil | br | stop | ret | set | block | iff | call => cases whole
    | flat f _ _ => cases whole; exact f.elim
    | loop sub x y => cases whole; exact ⟨_, _, sub, x, y⟩
    | literal lit => cases whole; obtain ⟨c, e, _⟩ | ⟨k, imp', h', e, a, _⟩ := lit <;> cases e
    | group a b c e f => exact (no _ _ _ _ _ whole a b c e f).elim
  · cases todo <;> cases e
  · cases e

theorem Ready.iff {a r : Nat} {b c : Program} (h : Ready m env I φ d B n A K ls (.iff a r b c :: p)) :
    ∃ (live : Prop) (K' : List Nat), K' ⊆ K ∧ Good m env I φ d (under live B) live (K' ++ A) [] b ∧
      Good m env I φ d (under live B) live (K' ++ A) [] c ∧ (live → Good m env I φ d B n A K' p) := by
  obtain ⟨good, no⟩ | ⟨_, _, todo, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ := h.begin
  · generalize whole : Instruction.iff a r b c :: p = w at good
    cases good with
    | nil | br | stop | ret | set | block | loop | call => cases whole
    | flat f _ _ => cases whole; exact f.elim
    | iff sub x y z => cases whole; exact ⟨_, _, sub, x, y, z⟩
    | literal lit => cases whole; obtain ⟨c, e, _⟩ | ⟨k, imp', h', e, a, _⟩ := lit <;> cases e
    | group a b c e f => exact (no _ _ _ _ _ whole a b c e f).elim
  · cases todo <;> cases e
  · cases e

/-- The end of the code is reached. -/
theorem Ready.nil (h : Ready m env I φ d B n A K ls []) : n := by
  obtain ⟨good, no⟩ | ⟨_, _, todo, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ := h.begin
  · generalize whole : ([] : Program) = w at good
    cases good with
    | nil h => exact h
    | group a b c e f => exact (no _ _ _ _ _ whole a b c e f).elim
    | _ => cases whole
  · cases todo <;> cases e
  · cases e

/-- A jump happens. -/
theorem Ready.br {l : Nat} (h : Ready m env I φ d B n A K ls (.br l :: p)) : B l := by
  obtain ⟨good, no⟩ | ⟨_, _, todo, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ := h.begin
  · generalize whole : Instruction.br l :: p = w at good
    cases good with
    | br h => cases whole; exact h
    | flat f _ _ => cases whole; exact f.elim
    | literal lit => cases whole; obtain ⟨c, e, _⟩ | ⟨k, imp', h', e, a, _⟩ := lit <;> cases e
    | group a b c e f => exact (no _ _ _ _ _ whole a b c e f).elim
    | _ => cases whole
  · cases todo <;> cases e
  · cases e

end Steps

/-! ## Along a run -/

section Run

variable {σ E Q F : Type} {m : Module} {env : HostEnv σ} {I : Store σ → Prop} {φ : F → Nat → Option Shape} {d : F → Nat → Prop}
  {fns : Nat → Option F}

/-- The static premise: each body is good, and locals with a shape start as zero. -/
def Bodies (m : Module) (env : HostEnv σ) (I : Store σ → Prop) (φ : F → Nat → Option Shape) (d : F → Nat → Prop)
    (fns : Nat → Option F) : Prop :=
  ∀ {j g w}, fns j = some g → m.funcs[j]? = some w → Good m env I (φ g) (d g) (fun _ => False) True [] [] w.body ∧
    ∀ i s, φ g i = some s → w.params.length ≤ i → w.locals[i - w.params.length]? = some .i32

/-- These arguments of a call have the shapes of the parameters. -/
def ArgsFit (ψ : Nat → Option Shape) (n : Nat) (stack : List Value) : Prop :=
  n ≤ stack.length ∧ ∀ i s, ψ i = some s → i < n → ∀ v, (stack.take n).reverse[i]? = some v → s.Fits v

/-- The premise about the run: writes to declared locals, and arguments. -/
structure Declared (m : Module) (φ : F → Nat → Option Shape) (d : F → Nat → Prop) (fns : Nat → Option F)
    (step : Step σ E Q) (start : StructuredWasmState σ) (f₀ : F) : Prop where
  writes : ∀ {t s f fs ls i p v vs shape}, atTime step start t = .inr s → Active fns m step start f₀ t (f :: fs) →
    s.control = .running ls (.localSet i :: p) → ls.values = v :: vs → d f i → φ f i = some shape → shape.Fits v
  calls : ∀ {t s f fs ls k p g w}, atTime step start t = .inr s → Active fns m step start f₀ t (f :: fs) →
    s.control = .running ls (.call k :: p) → m.imports[k]? = none → fns (k - m.imports.length) = some g →
    m.funcs[k - m.imports.length]? = some w → ArgsFit (φ g) w.params.length ls.values

theorem slots_enter {ψ : Nat → Option Shape} {w : Function} {stack : List Value}
    (zeros : ∀ i s, ψ i = some s → w.params.length ≤ i → w.locals[i - w.params.length]? = some .i32)
    (args : ArgsFit ψ w.params.length stack) :
    Slots ψ (w.toLocals (stack.take w.numParams).reverse) := by
  intro i s h
  obtain ⟨enough, fits⟩ := args
  have len : ((stack.take w.params.length).reverse).length = w.params.length := by
    rw [List.length_reverse, List.length_take]; omega
  simp only [Function.toLocals, Function.numParams, Locals.get, len, List.length_map]
  by_cases low : i < w.params.length
  · rw [ite_eq_left low]
    have : i < ((stack.take w.params.length).reverse).length := by omega
    exact ⟨_, List.getElem?_eq_getElem this, fits i s h low _ (List.getElem?_eq_getElem this)⟩
  · have zero := zeros i s h (by omega)
    have := (List.getElem?_eq_some_iff.mp zero).1
    rw [ite_eq_right low, ite_eq_left (by omega), List.getElem?_map, zero]
    exact ⟨_, rfl, s.fits_zero⟩

theorem Slots.values {ψ : Nat → Option Shape} {ls : Locals} (h : Slots ψ ls) (vs : List Value) :
    Slots ψ { ls with values := vs } := h

theorem Known.values {K : List Nat} {ls : Locals} (h : Known K ls) (vs : List Value) :
    Known K { ls with values := vs } := h

theorem Below.values {fs : List F} {ls : Locals} {B : Nat → Prop} {n : Prop} {A : List Nat} {fr : List StructuredWasmFrame}
    (h : Below m env I φ d fs ls B n A fr) (vs : List Value) : Below m env I φ d fs { ls with values := vs } B n A fr :=
  h.same fun _ _ => rfl

theorem known_nil (ls : Locals) : Known [] ls := fun _ h => absurd h List.not_mem_nil

/-- One step keeps the facts. -/
theorem Held.step (bodies : Bodies m env I φ d fns) {fs gs : List F} {a b : StructuredWasmState σ}
    (held : Held m env I φ d fs a) (inv : I a.store) (moved : Moved m env a b) (moves : Moves fns m a b fs gs)
    (writes : ∀ {f fs' ls i p v vs s}, fs = f :: fs' → a.control = .running ls (.localSet i :: p) →
      ls.values = v :: vs → d f i → φ f i = some s → s.Fits v)
    (calls : ∀ {f fs' ls k p g w}, fs = f :: fs' → a.control = .running ls (.call k :: p) → m.imports[k]? = none →
      fns (k - m.imports.length) = some g → m.funcs[k - m.imports.length]? = some w →
      ArgsFit (φ g) w.params.length ls.values) : Held m env I φ d gs b := by
  cases held with
  | halted => cases moved
  | returning below =>
    cases moved with
    | retTop => exact .halted
    | retLabel =>
      cases below with
      | label _ _ rest =>
        cases moves with
        | stay => exact .returning rest
        | enter e => cases e
        | leave e => simp [callDepth] at e
    | retLoop =>
      cases below with
      | loop _ _ _ rest =>
        cases moves with
        | stay => exact .returning rest
        | enter e => cases e
        | leave e => simp [callDepth] at e
    | retCall =>
      cases below with
      | call good known slots rest =>
        cases moves with
        | stay e => simp [callDepth] at e
        | enter e => cases e
        | leave => exact .running (slots.values _) (rest.values _) (known.values _) (.good good)
  | breaking slots below may =>
    cases moved with
    | breakLabel =>
      cases below with
      | label good known rest =>
        cases moves with
        | stay => exact .running (slots.values _) (rest.values _) (known.values _) (.good (good may))
        | enter e => cases e
        | leave e => simp [callDepth] at e
    | outLabel =>
      cases below with
      | label _ _ rest =>
        cases moves with
        | stay => exact .breaking slots rest may
        | enter e => cases e
        | leave e => simp [callDepth] at e
    | again =>
      cases below with
      | loop body good known rest =>
        cases moves with
        | stay => exact .running (slots.values _) ((Below.loop body good known rest).values _) (known_nil _) (.good body)
        | enter e => cases e
        | leave e => simp [callDepth] at e
    | outLoop =>
      cases below with
      | loop _ _ _ rest =>
        cases moves with
        | stay => exact .breaking slots rest may
        | enter e => cases e
        | leave e => simp [callDepth] at e
  | running slots below known ready =>
    cases moved with
    | flat yes e =>
      cases moves with
      | stay =>
        obtain ⟨slots', same, K, known', ready'⟩ := ready.flat slots known yes e
          fun j v vs s eq values x h => writes rfl (by rw [eq]) values x h
        exact .running slots' (below.same same) known' ready'
      | enter eq => cases eq; cases yes
      | leave e => simp at e
    | host found host ret =>
      cases moves with
      | stay =>
        obtain ⟨slots', same, K, known', ready'⟩ := ready.host slots known found host inv ret
        exact .running slots' (below.same same) known' ready'
      | enter e none => cases e; rw [none] at found; cases found
      | leave e => simp at e
    | enter none func =>
      cases moves with
      | stay e => simp [callDepth] at e
      | enter e none' found _ =>
        cases e
        obtain ⟨good, zeros⟩ := bodies found func
        exact .running (slots_enter zeros (calls rfl rfl none found func)) (.call (ready.enter none) known slots below)
          (known_nil _) (.good good)
      | leave e => simp [callDepth] at e; omega
    | block =>
      cases moves with
      | stay =>
        obtain ⟨_, K', sub, body, rest⟩ := ready.block
        exact .running slots (.label rest (known.sub sub) below) (known_nil _) (.good body)
      | enter e => cases e
      | leave e => simp [callDepth] at e
    | loop =>
      cases moves with
      | stay =>
        obtain ⟨_, K', sub, body, rest⟩ := ready.loop
        exact .running slots (.loop body rest (known.sub sub) below) (known_nil _) (.good body)
      | enter e => cases e
      | leave e => simp [callDepth] at e
    | yes =>
      cases moves with
      | stay =>
        obtain ⟨_, K', sub, body, _, rest⟩ := ready.iff
        exact .running (slots.values _) (.label rest ((known.sub sub).values _) (below.values _)) (known_nil _) (.good body)
      | enter e => cases e
      | leave e => simp [callDepth] at e
    | no =>
      cases moves with
      | stay =>
        obtain ⟨_, K', sub, _, body, rest⟩ := ready.iff
        exact .running (slots.values _) (.label rest ((known.sub sub).values _) (below.values _)) (known_nil _) (.good body)
      | enter e => cases e
      | leave e => simp [callDepth] at e
    | br =>
      cases moves with
      | stay => exact .breaking slots below ready.br
      | enter e => cases e
      | leave e => simp at e
    | ret =>
      cases moves with
      | stay => exact .returning below
      | enter e => cases e
      | leave e => simp at e
    | endTop => exact .halted
    | endLabel =>
      cases below with
      | label good known rest =>
        cases moves with
        | stay => exact .running (slots.values _) (rest.values _) (known.values _) (.good (good ready.nil))
        | enter e => cases e
        | leave e => simp [callDepth] at e
    | endLoop =>
      cases below with
      | loop _ good known rest =>
        cases moves with
        | stay => exact .running (slots.values _) (rest.values _) (known.values _) (.good (good ready.nil))
        | enter e => cases e
        | leave e => simp [callDepth] at e
    | endCall =>
      cases below with
      | call good known slots rest =>
        cases moves with
        | stay e => simp [callDepth] at e
        | enter e => cases e
        | leave => exact .running (slots.values _) (rest.values _) (known.values _) (.good good)

variable {trace : Store σ → Array E} {terminal : Store σ → List Value → Behavior E Q ExhaustionWitness}
  {classify : Nat → Store σ → Behavior E Q ExhaustionWitness}

/-- At each time of a run, the facts hold for all active functions. -/
theorem held (bodies : Bodies m env I φ d fns) {f₀ : F} {st : Store σ} {ls : Locals} {p : Program}
    (declared : Declared m φ d fns (targetStepWithTerminal hostedAtomic trace terminal classify m env)
      ⟨st, .running ls p, []⟩ f₀)
    (always : ∀ t a, atTime (targetStepWithTerminal hostedAtomic trace terminal classify m env) ⟨st, .running ls p, []⟩ t =
      .inr a → I a.store) (good : Good m env I (φ f₀) (d f₀) (fun _ => False) True [] [] p)
    (slots : Slots (φ f₀) ls) {t : Nat} {fs : List F}
    (active : Active fns m (targetStepWithTerminal hostedAtomic trace terminal classify m env)
      ⟨st, .running ls p, []⟩ f₀ t fs) :
    ∀ {a}, atTime (targetStepWithTerminal hostedAtomic trace terminal classify m env) ⟨st, .running ls p, []⟩ t =
      .inr a → Held m env I φ d fs a := by
  induction active with
  | start => intro a h; cases h; exact .running slots .nil (known_nil _) (.good good)
  | step active now next moves ih =>
    intro b h
    cases next.symm.trans h
    rw [atTime_succ, now] at next
    exact (ih now).step bodies (always _ _ now) (moved next) moves
      (fun e c values x s => declared.writes now (e ▸ active) c values x s)
      (fun e c none found func => declared.calls now (e ▸ active) c none found func)

/-- The locals of the running function have their shapes. -/
theorem slots_hold (bodies : Bodies m env I φ d fns) {f₀ : F} {st : Store σ} {ls : Locals} {p : Program}
    (declared : Declared m φ d fns (targetStepWithTerminal hostedAtomic trace terminal classify m env)
      ⟨st, .running ls p, []⟩ f₀)
    (always : ∀ t a, atTime (targetStepWithTerminal hostedAtomic trace terminal classify m env) ⟨st, .running ls p, []⟩ t =
      .inr a → I a.store) (good : Good m env I (φ f₀) (d f₀) (fun _ => False) True [] [] p)
    (slots : Slots (φ f₀) ls) {t : Nat} {f : F}
    {fs : List F} (active : Active fns m (targetStepWithTerminal hostedAtomic trace terminal classify m env)
      ⟨st, .running ls p, []⟩ f₀ t (f :: fs)) {a : StructuredWasmState σ} {ls' : Locals} {q : Program}
    (now : atTime (targetStepWithTerminal hostedAtomic trace terminal classify m env) ⟨st, .running ls p, []⟩ t = .inr a)
    (at_ : a.control = .running ls' q) : Slots (φ f) ls' := by
  have h := held bodies declared always good slots active now
  cases h with
  | running slots => cases at_; exact slots
  | breaking | returning | halted => cases at_

end Run

end FirTalos.DecrementPass

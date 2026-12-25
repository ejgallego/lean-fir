import FirTalos.Binary.DecrementRounds

/-!
# The premise for `tagged`

`tagged_kinds` gives the premise `TaggedKinds` of the pass theorem for the kinds
that the linker finds. Its premises are:
- `RuleSound`: a contract for the host function of each rule of the registry;
- `CallsTyped`: arguments and results of these calls have the declared kinds;
- `SmallRun`: locals and parameters that the compiler declared as `tagged` get
  small numbers. The simulation of the source program gives this one.
-/

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentCallSite FirTalos.Correctness FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.SilentRuns Fir.Compiler
open Lean (FVarId)
open private callArgumentsMatch LocalFacts positiveNaturalLiteral literalFactAt hasFact refinementFact? factConditionAt refineFunctionLocalsOnce
  RefinementState RefinementState.function RefinementState.facts from Fir.Wasm.Emit.ResidentCallSite

def shapeOf (usize : Bool) : Shape := if usize then .range else .small

def usizeVar (f : Function) (x : FVarId) : Bool := findLocalKind? (slots f) x == some .usize

def usizeParam (w : Rewrite) (j : Nat) : Bool := w.signature.params[j]? == some .usize

def usizeResult (w : Rewrite) : Bool := w.signature.results[0]? == some .usize

/-- This value satisfies what the rule asks of argument number `j`. -/
structure ArgMeets (w : Rewrite) (r : ConditionalResultRefinement) (j : Nat) (v : Wasm.Value) : Prop where
  kind : r.argumentKinds[j]? = some (some .tagged) → Shape.small.Fits v
  range : factConditionAt r.argumentFacts j = some .fitsTaggedNat → (shapeOf (usizeParam w j)).Fits v
  positive : factConditionAt r.argumentFacts j = some .positiveTaggedNat → Positive v

/-- The contract of a rule: its target is a host function, and if the arguments
meet the conditions and the call returns, then the result is small. -/
def RuleSound {σ : Type} (m : Module) (mod : Wasm.Module) (env : Wasm.HostEnv σ) (I : Wasm.Store σ → Prop) (w : Rewrite)
    (r : ConditionalResultRefinement) : Prop :=
  ∀ k, callIndex? m w.target = some k → ∃ imp h, mod.imports[k]? = some imp ∧ env.funcs[k]? = some h ∧
    imp.params.length = r.argumentKinds.size ∧ imp.results.length = 1 ∧ ∀ st args vs st',
      I st → args.length = r.argumentKinds.size → (∀ (j : Nat) v, args[j]? = some v → ArgMeets w r j v) →
      h.invoke st args = .Return vs st' → ∃ v rest, vs = v :: rest ∧ (shapeOf (usizeResult w)).Fits v

/-- The rules that give small numbers have declarations as targets. -/
def Named (rewrites : Array Rewrite) : Prop :=
  ∀ w ∈ rewrites, ∀ r, w.conditionalResultRefinement? = some r → ∃ name, w.target = .declaration name

/-- Calls of rule targets agree with the signature about `usize`, and the result
goes to an `i32` of Wasm. `typed_of_check` proves this from a test. -/
def CallsTyped (rewrites : Array Rewrite) (f : Function) : Prop :=
  ∀ {p : List Instruction}, Within f.body p → ∀ w ∈ rewrites, ∀ r, w.conditionalResultRefinement? = some r →
    ∀ {s : Nat} {as : List FVarId} {x : FVarId}, p[s + r.argumentKinds.size]? = some (.call w.target) →
      p[s + r.argumentKinds.size + 1]? = some (.localSet x) → as.length = r.argumentKinds.size →
      (∀ (j : Nat) a, as[j]? = some a → p[s + j]? = some (.localGet a)) →
      (∀ k, findLocalKind? (slots f) x = some k → abiKind k = .i32) ∧
        usizeVar f x = usizeResult w ∧ ∀ (j : Nat) a, as[j]? = some a → usizeVar f a = usizeParam w j

/-- The names of the parameters and locals are different. -/
def Distinct (f : Function) : Prop := ((slots f).map Prod.fst).Nodup

theorem distinct_of_valid {m : Module} {f : Function} (h : validateFunction m f = .ok ()) : Distinct f := by
  have := localNamesNodup_of_validateFunction m f h
  rw [Array.toList_append] at this
  refine List.Nodup.of_map (f := fun x : FVarId => x.name) ?_
  rw [List.map_map]
  exact this

/-- The small locals after the analysis, by index. -/
noncomputable def shapeAt (rewrites : Array Rewrite) (f : Function) (i : Nat) : Option Shape :=
  open Classical in
  (slots f)[i]?.bind fun y => if (y.1, ValueFact.fitsTaggedNat) ∈ RefinementState.facts (lastState rewrites f) then
    some (shapeOf (usizeVar f y.1)) else none

variable {rewrites : Array Rewrite} {f : Function}

theorem index_at {α : Type} {l : List (FVarId × α)} {x : FVarId} {i : Nat} (h : findFVar? l x = some i) :
    ∃ k, l[i]? = some (x, k) := by
  induction l generalizing i with
  | nil => cases h
  | cons y l ih =>
    simp only [findFVar?] at h
    split at h
    · next e => cases h; exact ⟨y.2, by rw [← var_eq e]; rfl⟩
    · cases found : findFVar? l x with
      | none => rw [found] at h; cases h
      | some j => rw [found] at h; cases h; exact ih found

theorem at_index {l : LocalKinds} (distinct : (l.map Prod.fst).Nodup) {x : FVarId} {k : AbiKind} {i : Nat}
    (h : l[i]? = some (x, k)) : findFVar? l x = some i ∧ findLocalKind? l x = some k := by
  induction l generalizing i with
  | nil => cases h
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    cases i with
    | zero =>
      cases h
      simp only [findFVar?, findLocalKind?]
      exact ⟨ite_eq_left (var_refl x), ite_eq_left (var_refl x)⟩
    | succ i =>
      have mem := List.mem_of_getElem? (show l[i]? = some (x, k) from h)
      have ne : ¬ (y.1.name == x.name) = true := fun e => distinct.1 (var_eq (x := y.1) (y := x) e ▸ List.mem_map_of_mem mem)
      obtain ⟨a, b⟩ := ih distinct.2 h
      simp only [findFVar?, findLocalKind?]
      exact ⟨by rw [ite_eq_right ne, a]; rfl, by rw [ite_eq_right ne, b]⟩

theorem shape_some {x : FVarId} {i : Nat} (index : findFVar? (slots f) x = some i)
    (fact : (x, ValueFact.fitsTaggedNat) ∈ RefinementState.facts (lastState rewrites f)) :
    shapeAt rewrites f i = some (shapeOf (usizeVar f x)) := by
  obtain ⟨k, at_⟩ := index_at index
  simp only [shapeAt, at_, Option.bind_some]
  exact ite_eq_left fact

theorem shape_none {x : FVarId} {i : Nat} (index : findFVar? (slots f) x = some i)
    (fact : (x, ValueFact.fitsTaggedNat) ∉ RefinementState.facts (lastState rewrites f)) :
    shapeAt rewrites f i = none := by
  obtain ⟨k, at_⟩ := index_at index
  simp only [shapeAt, at_, Option.bind_some]
  exact ite_eq_right fact

/-! ## A `usize` local stays one -/

theorem usize_once (S : RefinementState) {i : Nat} {x : FVarId}
    (h : (slots (RefinementState.function S))[i]? = some (x, .usize)) :
    (slots (RefinementState.function (refineFunctionLocalsOnce rewrites S)))[i]? = some (x, .usize) := by
  simp only [slots, refineFunctionLocalsOnce, Array.toList_map] at h ⊢
  rw [List.getElem?_append] at h ⊢
  split at h
  · next low => rw [ite_eq_left low]; exact h
  · next low =>
    rw [ite_eq_right low, List.getElem?_map, h]
    simp only [Option.map_some]
    split
    · next kind first =>
      split
      · have mem := Array.mem_of_getElem? first
        rw [Array.mem_filterMap] at mem
        obtain ⟨_, _, ok⟩ := mem
        split at ok
        · next yes =>
          cases ok
          simp only [Bool.and_eq_true] at yes
          have := yes.2
          revert this
          generalize ConditionalResultRefinement.kind _ = k
          cases k <;> intro h <;> first | rfl | exact absurd h (by decide)
        · cases ok
      · rfl
    · rfl

theorem usize_kept {S T : RefinementState} (h : Rounds rewrites S T) {i : Nat} {x : FVarId}
    (at_ : (slots (RefinementState.function S))[i]? = some (x, .usize)) :
    (slots (RefinementState.function T))[i]? = some (x, .usize) := by
  induction h with
  | start => exact at_
  | step _ ih => exact usize_once _ ih

/-- A local that has kind `tagged` after some rounds is not declared as `usize`. -/
theorem tagged_not_usize (distinct : Distinct f) {T : RefinementState} (h : Rounds rewrites (firstState f) T) {x : FVarId}
    (mem : (x, AbiKind.tagged) ∈ slots (RefinementState.function T)) : usizeVar f x = false := by
  cases e : usizeVar f x with
  | false => rfl
  | true =>
    have kind : findLocalKind? (slots f) x = some .usize := by
      unfold usizeVar at e
      cases k : findLocalKind? (slots f) x with
      | none => rw [k] at e; cases e
      | some k' => rw [k] at e; exact congrArg some (kind_beq e)
    have : ∃ i : Nat, (slots f)[i]? = some (x, AbiKind.usize) := by
      clear distinct h mem e
      generalize slots f = l at kind
      induction l with
      | nil => cases kind
      | cons y l ih =>
        simp only [findLocalKind?] at kind
        split at kind
        · next e =>
          have e : y.1 = x := var_eq e
          have k : y.2 = .usize := Option.some.inj kind
          exact ⟨0, by rw [← e, ← k]; rfl⟩
        · obtain ⟨i, h⟩ := ih kind; exact ⟨i + 1, h⟩
    obtain ⟨i, at_⟩ := this
    have later := usize_kept h (S := firstState f) at_
    have distinct' : ((slots (RefinementState.function T)).map Prod.fst).Nodup := by
      have names : (slots (RefinementState.function T)).map Prod.fst = (slots f).map Prod.fst := by
        have r := h.refined
        have := congrArg (List.map Prod.fst) r.locals
        simp only [List.map_map] at this
        simp only [slots, List.map_append, r.params]
        exact congrArg _ this
      rw [names]; exact distinct
    obtain ⟨j, at'⟩ := List.getElem?_of_mem mem
    have a := (at_index distinct' later).2
    have b := (at_index distinct' at').2
    rw [a] at b
    cases b

/-! ## The rules justify the code -/

/-- The rule for `x`, with the state in which it was used. -/
def Chosen (rewrites : Array Rewrite) (f : Function) (x : FVarId) (L : LocalKinds) (F : LocalFacts) (t : CallTarget)
    (r : ConditionalResultRefinement) : Prop :=
  ∃ V w, Rounds rewrites (firstState f) V ∧ Rounds rewrites V (lastState rewrites f) ∧ Gives rewrites V x w r ∧
    L = slots (RefinementState.function V) ∧ F = RefinementState.facts V ∧ t = w.target

theorem kind_mem {l : LocalKinds} {x : FVarId} {k : AbiKind} (h : findLocalKind? l x = some k) : (x, k) ∈ l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    simp only [findLocalKind?] at h
    split at h
    · next e =>
      have e : y.1 = x := var_eq e
      have k' : y.2 = k := Option.some.inj h
      rw [← e, ← k']; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem justified {σ : Type} {m : Module} {mod : Wasm.Module} {env : Wasm.HostEnv σ} {I : Wasm.Store σ → Prop} (none : NoPositive rewrites)
    (named : Named rewrites) (sound : ∀ w ∈ rewrites, ∀ r, w.conditionalResultRefinement? = some r → RuleSound m mod env I w r)
    (typed : CallsTyped rewrites f) (distinct : Distinct f)
    (literal : ∀ {i labels w}, positiveNaturalLiteral i = true → FirTalos.instruction m f labels i = .ok w → Literal mod env I w) :
    Justified m f mod env I (shapeAt rewrites f) (fun i => kindAt f i = some .tagged)
      (fun x => (x, ValueFact.fitsTaggedNat) ∉ RefinementState.facts (lastState rewrites f) ∨ (x, AbiKind.tagged) ∈ slots f)
      (Chosen rewrites f) where
  free := by
    intro x i index h
    refine h.imp (shape_none index) fun mem => ?_
    obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨a, _⟩ := at_index distinct at_
    rw [index] at a
    cases a
    simp only [kindAt, at_]; rfl
  pick := by
    intro x i index h
    rw [not_or, not_not] at h
    obtain a | ⟨V, w, r, a, b, c⟩ := (last_rounds f).gives none (first_sane f) h.1
    · exact absurd (intrinsic_iff.mp a).1 h.2
    · exact ⟨_, _, _, r, V, w, a, b, c, rfl, rfl, rfl⟩
  named := by
    rintro x L F t r ⟨V, w, _, _, ⟨a, b, _⟩, _, _, rfl⟩
    exact named w a r b
  literal := literal
  group := by
    rintro x L F t r p s as is K k i ⟨V, w, a, b, ⟨c1, c2, c3, _⟩, rfl, rfl, rfl⟩ within call set len gets indices known target index
    obtain ⟨imp, h, e1, e2, e3, e4, e5⟩ := sound w c1 r c2 k target
    obtain ⟨_, t1, t2⟩ := typed within w c1 r c2 call set len fun j a e => (gets j a e).1
    have size : is.length = as.length := by simpa using (congrArg List.length indices).symm
    refine ⟨imp, h, e1, e2, by omega, e4, fun ls st args vs st' inv slots_ known_ vals ret => ?_⟩
    have size' : args.length = is.length := by simpa using (congrArg List.length vals).symm
    have sane := a.sane none (first_sane f)
    obtain ⟨v, rest, rfl, fits⟩ := e5 st args vs st' inv (by omega) (fun j v at_ => by
      have low : j < as.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
      have arg : as[j]? = some as[j] := List.getElem?_eq_getElem low
      obtain ⟨_, ok1, ok2⟩ := gets j _ arg
      have ind : findFVar? (slots f) as[j] = is[j]? := by
        have := congrArg (·[j]?) indices
        simp only [List.getElem?_map, arg, Option.map_some] at this
        cases h : is[j]? with
        | none => rw [h] at this; cases this
        | some n => rw [h] at this; exact Option.some.inj this
      obtain ⟨n, ind'⟩ : ∃ n, is[j]? = some n := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [ind'] at ind
      have val : ls.get n = some v := by
        have := congrArg (·[j]?) vals
        simp only [List.getElem?_map, ind', at_, Option.map_some] at this
        exact Option.some.inj this
      have fact : (as[j], ValueFact.fitsTaggedNat) ∈ RefinementState.facts V → (shapeOf (usizeVar f as[j])).Fits v := by
        intro mem
        obtain ⟨v', get, fits⟩ := slots_ n _ (shape_some ind (b.keep mem))
        rw [val] at get
        cases get
        exact fits
      refine ⟨fun kind => ?_, fun e => ?_, fun e => ?_⟩
      · have mem := kind_mem (ok1 _ kind)
        have := fact (sane.tagged _ mem)
        rw [tagged_not_usize distinct a mem] at this
        exact this
      · obtain h | h := ok2 _ e
        · rw [← t2 j _ arg]; exact fact (has_iff.mp h)
        · simp only [literalFactAt] at h; cases h
      · obtain h | h := ok2 _ e
        · exact absurd (has_iff.mp h) (sane.positive _)
        · obtain ⟨v', get, pos⟩ := known_ n (known j _ n arg ind h)
          rw [val] at get
          cases get
          exact pos) ret
    refine ⟨v, rest, rfl, fun s h => ?_⟩
    by_cases mem : (x, ValueFact.fitsTaggedNat) ∈ RefinementState.facts (lastState rewrites f)
    · rw [shape_some index mem] at h
      cases h
      rw [t1]
      exact fits
    · rw [shape_none index mem] at h
      cases h

end FirTalos.DecrementPass

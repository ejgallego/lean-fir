module

public import Fir.LeanIR.CoreBodies
public import Fir.Compiler.HeapPartialApply
public import Fir.Wasm.LoweredCalls
public import FirTalos.Binary.RoutedOperationSet
public import FirTalos.HostedLocalKinds
public import FirTalos.Hosting
import all Fir.LeanIR.Spec.HeapWF

/-!
# The descriptor of a related closure fits its function

The heap relation says that a closure has a descriptor which the module packs for its function. This file reads the
code that lowering emits. A source partial application packs the kinds of its arguments, and a row of a closure
application or of an apply function packs a prefix of the parameter kinds. Both fit the parameters of a declaration of the program.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ClosureShapes

open Lean (FVarId Name)
open Lean.Compiler
open Fir.Wasm Fir.LeanIR
open FirTalos.Linker (targets targetsOne)

/-- Each kind of the descriptor is the kind of its parameter, or another kind of the same object family. So a slot is
erased exactly if the parameter is. -/
def KindsFit (ks params : Array AbiKind) : Prop :=
  ∀ (i : Nat) k, ks[i]? = some k → ∃ p, params[i]? = some p ∧ k.leanCompatible p = true

theorem KindsFit.size {ks params : Array AbiKind} (fit : KindsFit ks params) : ks.size ≤ params.size := by
  by_cases empty : ks.size = 0
  · omega
  · obtain ⟨p, at_, _⟩ := fit (ks.size - 1) _ (Array.getElem?_eq_getElem (by omega))
    have := (Array.getElem?_eq_some_iff.mp at_).1
    omega

theorem KindsFit.erased {ks params : Array AbiKind} (fit : KindsFit ks params) {i : Nat} {k p : AbiKind}
    (atKind : ks[i]? = some k) (atParam : params[i]? = some p) : k = .erased ↔ p = .erased := by
  obtain ⟨p', at_, compatible⟩ := fit i k atKind
  cases Option.some.inj (at_.symm.trans atParam)
  cases k <;> cases p <;> first | (cases compatible; done) | simp

/-- The projection of a related closure has a kind that the slot refines. -/
theorem KindsFit.refines {ks params : Array AbiKind} (fit : KindsFit ks params) {i : Nat} {k p : AbiKind}
    (atKind : ks[i]? = some k) (atParam : params[i]? = some p) : k.refines (closureProjectionKind p) = true := by
  obtain ⟨p', at_, compatible⟩ := fit i k atKind
  cases Option.some.inj (at_.symm.trans atParam)
  cases k <;> cases p <;> first | rfl | cases compatible

/-- Every descriptor in the tables fits the function that packs it. -/
def TablesFit (program : ImpureProgram) (tables : Fir.Wasm.Concrete.SpecHeap.ClosureTables) : Prop :=
  ∀ {f ks d}, program.findDecl? f = some d → (f, ks) ∈ tables.shapes →
    ∃ params, declarationParameterKinds? program d = some params ∧ KindsFit ks params

/-- The hosts accept the closures of a program: the restriction of the guard to certain tables is no stronger than
`TablesFit`. -/
class Serves (program : ImpureProgram) (hosting : FirTalos.Concrete.Hosting) : Prop where
  accepts : ∀ {tables}, TablesFit program tables → hosting.Fits tables

instance {program : ImpureProgram} : Serves program .frontier := ⟨fun _ => trivial⟩
instance {program : ImpureProgram} : Serves program (.lists .open) := ⟨fun _ => trivial⟩
instance {program : ImpureProgram} : Serves program (.lists .strict) := ⟨fun _ => trivial⟩
instance {program : ImpureProgram} : Serves program (.lists (.strictIn (TablesFit program))) := ⟨id⟩
instance {program : ImpureProgram} {b : Bool} : Serves program (.ofBool b) := ⟨fun _ => by cases b <;> trivial⟩

/-- `ks` is a descriptor for a proper prefix of the `arity` parameters of a declaration named `f`. -/
def Shape (program : ImpureProgram) (f : Name) (arity : Nat) (ks : Array AbiKind) : Prop :=
  ∃ d ∈ program.decls, d.name = f ∧ ∃ params, declarationParameterKinds? program d = some params ∧
    params.size = arity ∧ ks.size < arity ∧ KindsFit ks params

/-- What a call outside a closure row satisfies. A partial application packs a descriptor that fits. The two closure
operations occur in rows only. -/
def Good (program : ImpureProgram) : CallTarget → Prop
  | .runtime (.partialApply f arity _ ks _) => Shape program f arity ks
  | .runtime (.closureMatches ..) | .runtime (.closureProj ..) => False
  | _ => True

/-- Does the row emit a projection for capture `i`? It does unless the parameter is erased. -/
def projects (params : Array AbiKind) (i : Nat) : Bool :=
  match params[i]? with
  | some .erased => false
  | _ => true

/-- A row for `fixed` captures of `f` has `n` projections. -/
def Projections (program : ImpureProgram) (f : Name) (fixed n : Nat) : Prop :=
  ∃ d ∈ program.decls, d.name = f ∧ ∃ params, declarationParameterKinds? program d = some params ∧
    n = (List.range fixed).countP (projects params)

/-- The kinds of a projection in a row. -/
def ProjectedKind (k : AbiKind) : Prop := k ≠ .erased ∧ k ≠ .reuseToken

/-- The code of the captures, with `n` projections and no other call. -/
inductive Loads : Nat → List Instruction → Prop
  | nil : Loads 0 []
  | const {n k v c} : Loads n c → Loads n (.i32Const k v :: c)
  | get {n x c} : Loads n c → Loads n (.localGet x :: c)
  | proj {n f arity fixed i k c} : ProjectedKind k → Loads n c → Loads (n + 1) (.call (.runtime (.closureProj f arity fixed i k)) :: c)

theorem Loads.append {n k : Nat} {a b : List Instruction} (ha : Loads n a) (hb : Loads k b) : Loads (n + k) (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | const _ ih => exact .const ih
  | get _ ih => exact .get ih
  | proj kind _ ih => rw [Nat.add_right_comm]; exact .proj kind ih

/-- **The calls of lowered code.** They are good, and a test of a closure is followed directly by its branch. The branch
that it takes on a match begins with the projections. -/
inductive Packs (program : ImpureProgram) : List Instruction → Prop
  | nil : Packs program []
  | quiet {i c} : targetsOne i = [] → (∀ l b, i ≠ .block l b) → (∀ l b, i ≠ .loop l b) → (∀ a b, i ≠ .ifElse a b) →
      Packs program c → Packs program (i :: c)
  | called {t c} : Good program t → Packs program c → Packs program (.call t :: c)
  | inBlock {l b c} : Packs program b → Packs program c → Packs program (.block l b :: c)
  | inLoop {l b c} : Packs program b → Packs program c → Packs program (.loop l b :: c)
  | branch {a b c} : Packs program a → Packs program b → Packs program c → Packs program (.ifElse a b :: c)
  | row {f arity fixed n loads body other c} : Projections program f fixed n → Loads n loads → Packs program body →
      Packs program other → Packs program c →
      Packs program (.call (.runtime (.closureMatches f arity fixed)) :: .ifElse (loads ++ body) other :: c)

variable {program : ImpureProgram} {a b : List Instruction} {i : Instruction}

namespace Packs

theorem append (ha : Packs program a) (hb : Packs program b) : Packs program (a ++ b) := by
  induction ha with
  | nil => exact hb
  | quiet h1 h2 h3 h4 _ ih => exact .quiet h1 h2 h3 h4 ih
  | called h _ ih => exact .called h ih
  | inBlock h _ _ ih => exact .inBlock h ih
  | inLoop h _ _ ih => exact .inLoop h ih
  | branch h h' _ _ _ ih => exact .branch h h' ih
  | row h1 h2 h3 h4 _ _ _ ih => exact .row h1 h2 h3 h4 ih

theorem cons (hi : Packs program [i]) (hb : Packs program b) : Packs program (i :: b) := hi.append hb

theorem of_silent (c : List Instruction) (h : targets c = []) : Packs program c := by
  match c with
  | [] => exact .nil
  | i :: c =>
    simp only [targets, List.append_eq_nil_iff] at h
    have rest := of_silent c h.2
    cases i with
    | block l b => exact .inBlock (of_silent b (by simpa only [targetsOne] using h.1)) rest
    | loop l b => exact .inLoop (of_silent b (by simpa only [targetsOne] using h.1)) rest
    | ifElse a b =>
      have both := by simpa only [targetsOne, List.append_eq_nil_iff] using h.1
      exact .branch (of_silent a both.1) (of_silent b both.2) rest
    | _ => exact .quiet h.1 nofun nofun nofun rest
termination_by sizeOf c

theorem flat (h : targetsOne i = []) : Packs program [i] := of_silent _ (by simp [targets, h])

theorem call {t : CallTarget} (h : Good program t) : Packs program [.call t] := .called h .nil

theorem block {l : FVarId} (h : Packs program a) : Packs program [.block l a] := .inBlock h .nil

theorem ifElse (ha : Packs program a) (hb : Packs program b) : Packs program [.ifElse a b] := .branch ha hb .nil

theorem plain (h : ∀ i ∈ a, targetsOne i = []) : Packs program a := by
  induction a with
  | nil => exact .nil
  | cons i a ih => exact .cons (.flat (h i (by simp))) (ih fun j hj => h j (by simp [hj]))

end Packs

private theorem Loads.targets_eq {n : Nat} {c : List Instruction} (h : Loads n c) {f : Name} {arity fixed : Nat}
    {ks : Array AbiKind} {k : AbiKind} : CallTarget.runtime (.partialApply f arity fixed ks k) ∉ targets c := by
  induction h with
  | nil => simp [targets]
  | const _ ih | get _ ih | proj _ _ ih => simpa [targets, targetsOne] using ih

/-- A partial application in the code packs a descriptor that fits. -/
theorem Packs.shape {c : List Instruction} (h : Packs program c) {f : Name} {arity fixed : Nat} {ks : Array AbiKind}
    {k : AbiKind} (called : CallTarget.runtime (.partialApply f arity fixed ks k) ∈ targets c) :
    Shape program f arity ks := by
  have split : ∀ {a b : List Instruction}, CallTarget.runtime (.partialApply f arity fixed ks k) ∈ targets (a ++ b) →
      CallTarget.runtime (.partialApply f arity fixed ks k) ∈ targets a ∨
      CallTarget.runtime (.partialApply f arity fixed ks k) ∈ targets b := fun mem => by
    obtain ⟨i, at_, mem⟩ := RoutedOps.targets_mem.mp mem
    exact (List.mem_append.mp at_).imp (fun at_ => RoutedOps.targets_mem.mpr ⟨i, at_, mem⟩)
      fun at_ => RoutedOps.targets_mem.mpr ⟨i, at_, mem⟩
  induction h with
  | nil => simp [targets] at called
  | quiet none_ _ _ _ _ ih => exact ih (by simpa [targets, none_] using called)
  | called good _ ih =>
    simp only [targets, targetsOne, List.cons_append, List.nil_append, List.mem_cons] at called
    rcases called with rfl | called
    · exact good
    · exact ih called
  | inBlock _ _ ih ih' | inLoop _ _ ih ih' =>
    simp only [targets, targetsOne, List.mem_append] at called
    exact called.elim ih ih'
  | branch _ _ _ ih ih' ih'' =>
    simp only [targets, targetsOne, List.mem_append] at called
    exact called.elim (·.elim ih ih') ih''
  | row _ loads _ _ _ ih ih' ih'' =>
    simp only [targets, targetsOne, List.mem_append, List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq,
      CallTarget.runtime.injEq, false_or] at called
    rcases called with (called | called) | called
    · exact (split called).elim (fun mem => (loads.targets_eq mem).elim) ih
    · exact ih' called
    · exact ih'' called

private theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem fold_keeps {α β ε : Type} {f : β → α → Except ε β} {Q : β → Prop}
    (step : ∀ s a s', Q s → f s a = .ok s' → Q s')
    {l : List α} {s s' : β} (h : Q s) (ok : l.foldlM f s = .ok s') : Q s' := by
  induction l generalizing s with
  | nil => cases ok; exact h
  | cons a l ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨t, one, ok⟩ := ok_bind ok
    exact ih (step _ _ _ h one) ok

/-! ### Parameter kinds -/

private theorem param_kind {d : LCNF.Decl .impure} {p : LCNF.Param .impure} {k : AbiKind}
    (ok : checkedDeclarationParamKind program d p = .ok k) : declarationParamKind? program d p = some k := by
  unfold checkedDeclarationParamKind checkedAbiKind? at ok
  unfold declarationParamKind?
  cases kind : abiKind? p.type with
  | error => simp [kind, bind, Except.bind] at ok
  | ok r =>
    cases r with
    | none => simp only [kind, bind, Except.bind, pure, Except.pure] at ok; cases ok; rfl
    | some k' =>
      simp only [kind, bind, Except.bind, pure, Except.pure] at ok
      cases ok
      dsimp only
      split <;> rfl

theorem param_kinds {d : LCNF.Decl .impure} {ks : Array AbiKind}
    (ok : checkedDeclarationParameterKinds program d = .ok ks) :
    declarationParameterKinds? program d = some ks ∧ ks.size = d.params.size := by
  have go : ∀ (l : List (LCNF.Param .impure)) (r : List AbiKind),
      l.mapM (checkedDeclarationParamKind program d) = .ok r →
      l.mapM (declarationParamKind? program d) = some r ∧ r.length = l.length := by
    intro l
    induction l with
    | nil => intro r ok; cases ok; exact ⟨rfl, rfl⟩
    | cons p l ih =>
      intro r ok
      rw [List.mapM_cons] at ok
      obtain ⟨k, one, ok⟩ := ok_bind ok
      obtain ⟨tail, more, ok⟩ := ok_bind ok
      cases ok
      obtain ⟨rest, size⟩ := ih tail more
      rw [List.mapM_cons, param_kind one, rest]
      exact ⟨rfl, by simp [size]⟩
  unfold checkedDeclarationParameterKinds at ok
  unfold declarationParameterKinds?
  have ok' := congrArg (Functor.map Array.toList) ok
  rw [Array.toList_mapM] at ok'
  obtain ⟨list, size⟩ := go _ _ ok'
  rw [← Array.toList_mapM] at list
  refine ⟨?_, by simpa using size⟩
  cases found : d.params.mapM (declarationParamKind? program d) with
  | none => rw [found] at list; cases list
  | some r => rw [found] at list; cases r; cases ks; cases list; rfl

/-! ### Arguments -/

private theorem getLocal_flat {ctx : Context} {x : FVarId} {r : Instruction × AbiKind}
    (ok : getLocal ctx x = .ok r) : targetsOne r.1 = [] := by
  unfold getLocal at ok; split at ok <;> cases ok; simp [targetsOne]

private theorem compileArg_flat {ctx : Context} {x : LCNF.Arg .impure} {r : List Instruction × AbiKind}
    (ok : compileArg ctx x = .ok r) : ∀ i ∈ r.1, targetsOne i = [] := by
  unfold compileArg at ok
  split at ok
  · cases ok; simp [targetsOne]
  · split at ok <;> cases ok; simp [targetsOne]
  · contradiction

private theorem compileArg_packs {ctx : Context} {x : LCNF.Arg .impure} {r : List Instruction × AbiKind}
    (ok : compileArg ctx x = .ok r) : Packs program r.1 := .plain (compileArg_flat ok)

private theorem compileArgs_flat {ctx : Context} {xs : Array (LCNF.Arg .impure)}
    {r : List Instruction × Array AbiKind} (ok : compileArgs ctx xs = .ok r) : ∀ i ∈ r.1, targetsOne i = [] := by
  unfold compileArgs at ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (Q := fun r => ∀ i ∈ r.1, targetsOne i = []) ?_ (by simp) ok
  intro s x s' h step
  obtain ⟨r, one, step⟩ := ok_bind step
  cases step
  exact fun i mem => (List.mem_append.mp mem).elim (h i) (compileArg_flat one i)

private theorem compileArgs_packs {ctx : Context} {xs : Array (LCNF.Arg .impure)}
    {r : List Instruction × Array AbiKind} (ok : compileArgs ctx xs = .ok r) : Packs program r.1 :=
  .plain (compileArgs_flat ok)

private theorem declarationArgument_packs {ctx : Context} {p : LCNF.Param .impure}
    {x : LCNF.Arg .impure} {r : List Instruction × AbiKind}
    (ok : compileDeclarationArgument ctx p x = .ok r) : Packs program r.1 := by
  unfold compileDeclarationArgument at ok
  obtain ⟨q, first, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  split at ok <;> cases ok
  · exact .flat (by simp [targetsOne])
  · exact compileArg_packs first

private theorem declarationArguments_packs {ctx : Context} {d : LCNF.Decl .impure}
    {xs : Array (LCNF.Arg .impure)} {r : List Instruction × Array AbiKind}
    (ok : compileDeclarationArguments ctx d xs = .ok r) : Packs program r.1 := by
  unfold compileDeclarationArguments at ok
  split at ok
  · cases ok
  dsimp only at ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (Q := fun r => Packs program r.1) ?_ .nil ok
  intro s x s' h step
  obtain ⟨_, _, step⟩ := ok_bind step
  obtain ⟨r, one, step⟩ := ok_bind step
  split at step
  · cases step; exact h.append (declarationArgument_packs one)
  · cases step

/-- The descriptor of a source partial application fits the parameters that it fixes. -/
private theorem partialArguments_packs {ctx : Context} {d : LCNF.Decl .impure}
    {xs : Array (LCNF.Arg .impure)} {r : List Instruction × Array AbiKind}
    (ok : compilePartialArguments ctx d xs = .ok r) :
    Packs program r.1 ∧ ∃ params, declarationParameterKinds? ctx.program d = some params ∧ params.size = d.params.size ∧
      r.2.size = xs.size ∧ KindsFit r.2 params := by
  unfold compilePartialArguments at ok
  split at ok
  · cases ok
  next le =>
  dsimp only at ok
  obtain ⟨params, kinds, ok⟩ := ok_bind ok
  obtain ⟨found, count⟩ := param_kinds kinds
  rw [← Array.foldlM_toList] at ok
  have go : ∀ (l : List ((LCNF.Param .impure × LCNF.Arg .impure) × AbiKind)) (s s' : List Instruction × Array AbiKind),
      l.foldlM (init := s) (fun (instructions, kinds) pair => do
        let param := pair.fst.fst
        let arg := pair.fst.snd
        let expected := pair.snd
        let (argument, kind) ← compilePartialArgument ctx param expected arg
        return (instructions ++ argument, kinds.push kind)) = .ok s' → Packs program s.1 →
      Packs program s'.1 ∧ s'.2.size = s.2.size + l.length ∧ (∀ i, i < s.2.size → s'.2[i]? = s.2[i]?) ∧
        ∀ i k, s'.2[s.2.size + i]? = some k → ∃ q, l[i]? = some q ∧ k.leanCompatible q.2 = true := by
    intro l
    induction l with
    | nil =>
      intro s s' ok h
      cases ok
      exact ⟨h, by simp, fun _ _ => rfl, fun i k at_ => by simp at at_⟩
    | cons q l ih =>
      intro s s' ok h
      rw [List.foldlM_cons] at ok
      obtain ⟨t, step, ok⟩ := ok_bind ok
      obtain ⟨r, one, step⟩ := ok_bind step
      cases step
      unfold compilePartialArgument at one
      obtain ⟨u, first, one⟩ := ok_bind one
      dsimp only at one
      split at one
      · cases one
      next compatible =>
      cases one
      obtain ⟨packs, size, old, each⟩ := ih _ _ ok (h.append (declarationArgument_packs first))
      simp only [Array.size_push] at size old each
      refine ⟨packs, by rw [size, List.length_cons]; omega, fun i lt => ?_, fun i k at_ => ?_⟩
      · rw [old i (by omega), Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt]
      · cases i with
        | zero =>
          rw [Nat.add_zero, old _ (Nat.lt_succ_self _), Array.getElem?_push_size] at at_
          cases at_
          exact ⟨q, rfl, by simpa using compatible⟩
        | succ i => exact each i k (by rw [show s.2.size + 1 + i = s.2.size + (i + 1) by omega]; exact at_)
  obtain ⟨packs, size, _, each⟩ := go _ _ _ ok .nil
  refine ⟨packs, params, found, count, ?_, fun i k at_ => ?_⟩
  · rw [size]
    simp only [Array.length_toList, Array.size_zip, Array.size_extract, Array.size_empty]
    omega
  · obtain ⟨q, at_, compatible⟩ := each i k (by simpa using at_)
    rw [Array.getElem?_toList] at at_
    have lt := (Array.getElem?_eq_some_iff.mp at_).1
    have eq := (Array.getElem?_eq_some_iff.mp at_).2
    simp only [Array.size_zip, Array.size_extract] at lt
    refine ⟨q.2, ?_, compatible⟩
    rw [← eq, Array.getElem?_eq_getElem (by omega)]
    simp

private theorem compileJump_packs {ctx : Context} {x : FVarId} {xs : Array (LCNF.Arg .impure)}
    {c : List Instruction} (ok : compileJump ctx x xs = .ok c) : Packs program c := by
  unfold compileJump at ok
  split at ok
  case h_2 => cases ok
  dsimp only at ok
  split at ok
  · cases ok
  obtain ⟨args, fold, ok⟩ := ok_bind ok
  cases ok
  refine .append (.append ?_ (.plain ?_)) (.flat (by simp [targetsOne]))
  · rw [← Array.foldlM_toList] at fold
    refine fold_keeps (Q := fun r => Packs program r) ?_ .nil fold
    intro s x s' h step
    obtain ⟨k, _, step⟩ := ok_bind step
    split at step
    · obtain ⟨q, one, step⟩ := ok_bind step
      cases one
      split at step
      · cases step; exact h.append (.flat (by simp [targetsOne]))
      · cases step
    · obtain ⟨q, one, step⟩ := ok_bind step
      split at step
      · obtain ⟨q', pure', step⟩ := ok_bind step
        cases pure'
        split at step
        · cases step; exact h.append (.flat (by simp [targetsOne]))
        · cases step
      · obtain ⟨q', pure', step⟩ := ok_bind step
        cases pure'
        split at step
        · cases step; exact h.append (compileArg_packs one)
        · cases step
    · obtain ⟨q, one, step⟩ := ok_bind step
      split at step
      · cases step; exact h.append (compileArg_packs one)
      · cases step
  · intro i hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; simp [targetsOne]

/-! ### Application of a closure -/

/-- No parameter has the kind of a reuse token. -/
private theorem parameters_not_token {d : LCNF.Decl .impure} {ps : Array AbiKind}
    (kinds : declarationParameterKinds? program d = some ps) : ∀ k ∈ ps, k ≠ .reuseToken := by
  have each : ∀ {xs : List (LCNF.Param .impure)} {ks : List AbiKind},
      xs.mapM (declarationParamKind? program d) = some ks → ∀ k ∈ ks, k ≠ .reuseToken := by
    intro xs
    induction xs with
    | nil => intro ks run; cases run; simp
    | cons x xs ih =>
      intro ks run
      rw [List.mapM_cons] at run
      obtain ⟨k, one, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨ks', rest, run⟩ := Option.bind_eq_some_iff.mp run
      cases run
      refine List.forall_mem_cons.mpr ⟨?_, ih rest⟩
      unfold declarationParamKind? at one
      split at one
      · cases one; nofun
      · next type =>
        split at one
        · cases one; nofun
        · cases one; exact FirTalos.HostedSteps.abiKind?_not_token type
      · cases one
  unfold declarationParameterKinds? at kinds
  rw [Array.mapM_eq_mapM_toList] at kinds
  obtain ⟨ks, run, rfl⟩ := Option.map_eq_some_iff.mp kinds
  intro k mem
  exact each run k (by simpa using mem)

/-- **The row has one projection for each capture that is not erased.** -/
theorem fixedFields_loads {y : FVarId} {d : LCNF.Decl .impure} {arity fixed : Nat} {ps : Array AbiKind}
    (inside : fixed ≤ ps.size) (real : ∀ k ∈ ps, k ≠ .reuseToken) :
    Loads ((List.range fixed).countP (projects ps)) (compileFixedClosureFields y d arity fixed ps) := by
  unfold compileFixedClosureFields
  have small : ∀ i ∈ List.range fixed, i < ps.size := fun i mem => Nat.lt_of_lt_of_le (List.mem_range.mp mem) inside
  generalize List.range fixed = l at small
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    rw [List.flatMap_cons, List.countP_cons, Nat.add_comm]
    refine .append ?_ (ih fun j mem => small j (List.mem_cons_of_mem _ mem))
    have at_ := Array.getElem?_eq_getElem (small i (by simp))
    unfold compileFixedClosureField projects
    rw [at_]
    have here := real _ (Array.getElem_mem (small i (by simp)))
    cases kind : ps[i]'(small i (by simp)) <;> first
      | exact absurd kind here
      | exact .const .nil
      | exact .get (.proj ⟨nofun, nofun⟩ .nil)

/-- A row of a closure application: the test, and the branch of a match with the projections first. -/
def ClosureRow (program : ImpureProgram) (r : List Instruction × List Instruction) : Prop :=
  ∃ y f arity fixed n loads body, r.1 = [.localGet y, .call (.runtime (.closureMatches f arity fixed))] ∧
    r.2 = loads ++ body ∧ Projections program f fixed n ∧ Loads n loads ∧ Packs program body

theorem ClosureRow.append {r : List Instruction × List Instruction} (row : ClosureRow program r)
    {code : List Instruction} (more : Packs program code) : ClosureRow program (r.1, r.2 ++ code) := by
  obtain ⟨y, f, arity, fixed, n, loads, body, test, code', count, all, packs⟩ := row
  exact ⟨y, f, arity, fixed, n, loads, body ++ code, test, by simp [code'], count, all, packs.append more⟩

/-- A row packs the prefix of the parameter kinds. -/
theorem prefix_fits (params : Array AbiKind) (n : Nat) (each : ∀ p ∈ params, p.leanCompatible p = true) :
    KindsFit (params.extract 0 n) params := by
  intro i k at_
  obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp at_
  simp only [Array.size_extract] at lt
  refine ⟨k, ?_, ?_⟩
  · rw [← eq, Array.getElem?_eq_getElem (by omega)]
    simp
  · rw [← eq]
    simp only [Array.getElem_extract]
    exact each _ (Array.getElem_mem _)

private theorem compatible_refl (k : AbiKind) : k.leanCompatible k = true := by cases k <;> rfl

theorem candidate_packs {x y : FVarId} {k : AbiKind} {code : List Instruction} {ks : Array AbiKind}
    {d : LCNF.Decl .impure} {params : Array AbiKind} {fixed : Nat}
    {r : List Instruction × List Instruction} (known : d ∈ program.decls)
    (kinds : declarationParameterKinds? program d = some params) (args : Packs program code)
    (ok : compileClosureCandidateAt x y k code ks d params fixed = some r) : ClosureRow program r := by
  unfold compileClosureCandidateAt at ok
  split at ok
  · cases ok
  next inside =>
  have inside : fixed ≤ params.size := by
    simp only [ge_iff_le, gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at inside
    exact Nat.le_of_lt inside.1
  have fields := fixedFields_loads (y := y) (d := d) (arity := params.size) inside (parameters_not_token kinds)
  have count : Projections program d.name fixed _ := ⟨d, known, rfl, params, kinds, rfl⟩
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · next less =>
    split at ok
    · cases ok
    · cases ok
      refine ⟨y, _, _, _, _, _, _, rfl, List.append_assoc .., count, fields,
        args.append (.cons (.call ?_) (.flat (by simp [targetsOne])))⟩
      exact ⟨d, known, rfl, params, kinds, rfl, by simp only [Array.size_extract]; omega,
        prefix_fits _ _ fun _ _ => compatible_refl _⟩
  · obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · cases ok
    · cases ok
      exact ⟨y, _, _, _, _, _, _, rfl, List.append_assoc .., count, fields,
        args.append (.cons (.call trivial) (.flat (by simp [targetsOne])))⟩

private theorem chainFrom_packs {final : List Instruction} {l : List (List Instruction × List Instruction)}
    (last : Packs program final) (each : ∀ r ∈ l, ClosureRow program r) :
    Packs program (compileClosureCandidateChainFrom final l) := by
  unfold compileClosureCandidateChainFrom
  induction l with
  | nil => exact last
  | cons r l ih =>
    obtain ⟨y, f, arity, fixed, n, loads, body, test, code, count, all, packs⟩ := each r (by simp)
    have rest := ih fun q hq => each q (by simp [hq])
    rw [List.foldr_cons, test, code]
    exact .cons (.flat (by simp [targetsOne])) (.row count all packs rest .nil)

private theorem fallback_packs {ctx : Context} {x y : FVarId} {k : AbiKind} {code : List Instruction}
    {ks : Array AbiKind} (args : ∀ i ∈ code, targetsOne i = []) :
    Packs program (compileClosureFallback ctx x y k code ks) := by
  unfold compileClosureFallback
  split
  · refine .append (.append (.flat (by simp [targetsOne])) (.plain ?_))
      (.cons (.call trivial) (.flat (by simp [targetsOne])))
    intro i mem
    obtain ⟨⟨j, kind⟩, both, rfl⟩ := List.mem_map.mp mem
    by_cases erased : (kind == AbiKind.erased) = true
    · simp [erased, targetsOne]
    · simpa [erased] using args j (List.of_mem_zip both).1
  · exact .flat (by simp [targetsOne])

private theorem dispatch_packs {ctx : Context} (generic : ctx.closureCandidates? = none)
    {x y : FVarId} {k : AbiKind} {code : List Instruction} {ks : Array AbiKind} (args : ∀ i ∈ code, targetsOne i = []) :
    Packs ctx.program (compileClosureDispatch ctx x y k code ks) := by
  unfold compileClosureDispatch
  dsimp only
  refine .append (chainFrom_packs (fallback_packs args) ?_) (.flat (by simp [targetsOne]))
  intro r h
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp h
  simp only [Context.closureTargets, generic] at hd
  unfold compileClosureCandidatesForTarget at h
  split at h
  · cases h
  next kinds =>
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
  exact candidate_packs (by simpa using hd) kinds (.plain args) h

/-! ### Apply functions -/

private theorem applyRow_packs {n fixed : Nat} {d : LCNF.Decl .impure} {params : Array AbiKind}
    {r : List Instruction × List Instruction} (known : d ∈ program.decls)
    (kinds : declarationParameterKinds? program d = some params)
    (ok : applyCandidateAt n d params fixed = some r) : ClosureRow program r := by
  unfold applyCandidateAt at ok
  dsimp only at ok
  obtain ⟨args, passed, ok⟩ := Option.bind_eq_some_iff.mp ok
  have code : Packs program args.1 := .plain fun i mem => by
    rcases applyArguments_mem passed i mem with rfl | ⟨_, rfl⟩ <;> simp [targetsOne]
  have excess : ∀ taken, Packs program (applyExcess n taken) := fun taken =>
    .append (.append (.flat (by simp [targetsOne])) (.plain (by
      intro i mem; obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem; simp [targetsOne])))
      (.cons (.call trivial) (.flat (by simp [targetsOne])))
  split at ok
  · obtain ⟨row, one, ok⟩ := Option.bind_eq_some_iff.mp ok
    have body := (candidate_packs known kinds code one).append
      (.cons (.flat (i := .i32Const .tobject 0) (by simp [targetsOne]))
        (.flat (i := .localSet applyResultId) (by simp [targetsOne])))
    split at ok
    · cases ok; exact body.append (excess _)
    · cases ok; exact body
  · obtain ⟨row, one, ok⟩ := Option.bind_eq_some_iff.mp ok
    have body := candidate_packs known kinds code one
    split at ok
    · cases ok; exact body.append (excess _)
    · cases ok; exact body

/-- An apply function packs only descriptors that fit. -/
theorem applyFunction_packs {n : Nat} : Packs program (applyFunction program program.decls n).body := by
  refine .append ?_ (.cons (.flat (by simp [targetsOne])) (.flat (by simp [targetsOne])))
  rw [compileClosureCandidateChain_eq]
  refine chainFrom_packs (.flat (by simp [targetsOne])) ?_
  intro r mem
  obtain ⟨d, hd, mem⟩ := List.mem_flatMap.mp mem
  split at mem
  · cases mem
  · next kinds =>
    obtain ⟨_, _, row⟩ := List.mem_filterMap.mp mem
    exact applyRow_packs (by simpa using hd) kinds row

/-! ### Values and code -/

private theorem value_packs {ctx : Context} (generic : ctx.closureCandidates? = none) {d : LCNF.LetDecl .impure}
    {c : List Instruction} (ok : compileLetValue ctx d = .ok c) : Packs ctx.program c := by
  unfold compileLetValue at ok
  obtain ⟨k, _, ok⟩ := ok_bind ok
  have one : ∀ {x : FVarId} {op : RuntimeOp} {r : Instruction × AbiKind}, getLocal ctx x = .ok r →
      Good ctx.program (.runtime op) → Packs ctx.program [r.1, .call (.runtime op)] :=
    fun h good => .cons (.flat (getLocal_flat h)) (.call good)
  split at ok
  · dsimp only at ok
    split at ok
    · cases ok
      next lit _ _ => cases lit <;> first | exact .call trivial | exact .flat (by simp [targetsOne])
    · cases ok
  · cases ok; exact .flat (by simp [targetsOne])
  · contradiction
  · contradiction
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨args, compiled, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact .flat (getLocal_flat get)
    · cases ok
      exact dispatch_packs generic (compileArgs_flat compiled)
  · dsimp only at ok
    split at ok
    · obtain ⟨args, compiled, ok⟩ := ok_bind ok
      cases ok; exact (compileArgs_packs compiled).append (.call trivial)
    · cases ok
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get trivial
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact one get trivial
    · cases ok
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get trivial
  · split at ok
    case h_2 => cases ok
    dsimp only at ok
    split at ok
    · split at ok
      case h_2 => cases ok
      split at ok
      case h_2 => cases ok
      cases ok
      exact .cons (.flat (by simp [targetsOne])) (.cons (.ifElse .nil (.cons (.call trivial) (.cons (.call trivial)
        (.plain (by simp [targetsOne]))))) (.flat (by simp [targetsOne])))
    · obtain ⟨args, compiled, ok⟩ := ok_bind ok
      cases ok; exact (declarationArguments_packs compiled).append (.call trivial)
  · next name xs _ =>
    split at ok
    case h_2 => cases ok
    next target found =>
    dsimp only at ok
    split at ok
    · cases ok
    next less =>
      obtain ⟨args, compiled, ok⟩ := ok_bind ok
      cases ok
      obtain ⟨packs, params, kinds, count, size, fit⟩ := partialArguments_packs (program := ctx.program) compiled
      have same : target.name = name := by simpa using Array.find?_some found
      exact packs.append (.call ⟨target, Array.mem_of_find?_eq_some found, same, params, kinds, count,
        by rw [size]; omega, fit⟩)
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get trivial
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨args, compiled, ok⟩ := ok_bind ok
    cases ok; exact .cons (.flat (getLocal_flat get)) ((compileArgs_packs compiled).append (.call trivial))
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    split at ok
    · cases ok
    · cases ok; exact one get trivial
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get trivial
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact one get trivial
    · cases ok

private theorem core_bind {α β : Type} {x : CompileM α} {f : α → CompileM β} {b : β}
    (h : (x >>= f) = some (.ok b)) : ∃ a, x = some (.ok a) ∧ f a = some (.ok b) := by
  cases x with
  | none => cases h
  | some r => cases r with
    | error => cases h
    | ok a => exact ⟨a, rfl, h⟩

private theorem lifted {α : Type} {r : Except CompileError α} {a : α}
    (h : liftCompileResult r = some (.ok a)) : r = .ok a := Option.some.inj h

private theorem alt_sizeOf {cs : LCNF.Cases .impure} {a : LCNF.Alt .impure}
    (h : a ∈ cs.alts.toList) : sizeOf a < sizeOf (LCNF.Code.cases cs) := by
  have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp h)
  rcases cs with ⟨n, t, x, as⟩
  rw [Fir.LeanIR.CoreBodies.cases_alts_mk] at this
  simp_wf; omega

private theorem fun_sizeOf (d : LCNF.FunDecl .impure) (k : LCNF.Code .impure) :
    sizeOf d.value < sizeOf (LCNF.Code.jp d k) := by
  cases d; rw [Fir.LeanIR.CoreBodies.funDecl_value_mk]; simp_wf; omega

private theorem caseTagTest_packs (mode : CaseDiscriminatorMode) (x : FVarId) (i : LCNF.CtorInfo) :
    Packs program (caseTagTest mode x i) := by
  unfold caseTagTest
  split <;> repeat first
    | exact .nil
    | refine .cons (.call trivial) ?_
    | refine .cons (.flat (by simp [targetsOne]; done)) ?_

private theorem chain_packs {f : LCNF.Code .impure → CompileM (List Instruction)}
    {mode : CaseDiscriminatorMode} {x : FVarId} {l : List (LCNF.Alt .impure)} {fb out : List Instruction}
    (one : ∀ i c o, .ctorAlt i c ∈ l → f c = some (.ok o) → Packs program o)
    (last : Packs program fb) (ok : compileCaseChainWithM f mode x l fb = some (.ok out)) : Packs program out := by
  induction l generalizing out with
  | nil => rw [compileCaseChainWithM.eq_def] at ok; cases ok; exact last
  | cons a l ih =>
    have ih := fun {o} => ih (out := o) fun i c o h => one i c o (List.mem_cons_of_mem _ h)
    cases a with
    | alt _ _ _ h => contradiction
    | default c => rw [compileCaseChainWithM.eq_def] at ok; exact ih ok
    | ctorAlt i c =>
      rw [compileCaseChainWithM.eq_def] at ok
      dsimp only at ok
      split at ok
      · obtain ⟨a, ha, ok⟩ := core_bind ok
        obtain ⟨b, hb, ok⟩ := core_bind ok
        cases ok
        refine (caseTagTest_packs _ _ _).append (.cons ?_ (.ifElse (one i c a (by simp) ha) (ih hb)))
        unfold caseTagEq; split <;> exact .flat (by simp [targetsOne])
      · cases ok

/-- Every partial application in compiled code packs a descriptor that fits. -/
theorem code_packs (code : LCNF.Code .impure) {ctx : Context} (generic : ctx.closureCandidates? = none)
    {c : List Instruction} (ok : compileCodeCore ctx code = some (.ok c)) : Packs ctx.program c := by
  rw [compileCodeCore.eq_def] at ok
  have get : ∀ {x : FVarId} {r : Instruction × AbiKind},
      liftCompileResult (getLocal ctx x) = some (.ok r) → Packs ctx.program [r.1] :=
    fun h => .flat (getLocal_flat (lifted h))
  have flat : ∀ {i}, targetsOne i = [] → Packs ctx.program [i] := fun h => .flat h
  cases code with
  | «let» d k =>
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    exact ((value_packs generic (lifted hv)).append (.flat (by simp [targetsOne]))).append (code_packs k generic hr)
  | «fun» _ _ h => contradiction
  | jp d k =>
    obtain ⟨e, he, ok⟩ := core_bind ok
    obtain ⟨b, hb, ok⟩ := core_bind ok
    cases ok
    have := fun_sizeOf d k
    exact .cons (.block (code_packs k (ctx := { ctx with joins := (d.fvarId, d) :: ctx.joins }) generic he))
      (code_packs d.value (ctx := { ctx with joins := (d.fvarId, d) :: ctx.joins }) generic hb)
  | jmp x xs => exact compileJump_packs (lifted ok)
  | cases cs =>
    obtain ⟨fb, hf, ok⟩ := core_bind ok
    refine chain_packs (fun i c o mem h => ?_) ?_ ok
    · have : sizeOf c < sizeOf (LCNF.Code.cases cs) := Nat.lt_trans (by simp_wf <;> omega) (alt_sizeOf mem)
      exact code_packs c generic h
    · unfold compileCaseFallbackWithM at hf
      split at hf
      · next d found =>
        have mem := List.mem_of_find?_eq_some found
        have : sizeOf d < sizeOf (LCNF.Code.cases cs) := Nat.lt_trans (by simp_wf) (alt_sizeOf mem)
        exact code_packs d generic hf
      · contradiction
      · cases hf; exact .flat (by simp [targetsOne])
      · cases hf; exact .flat (by simp [targetsOne])
  | «return» x =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok; exact .cons (get hr) (.flat (by simp [targetsOne]))
  | unreach => cases ok; exact .flat (by simp [targetsOne])
  | oset x i a k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.append (.cons (get hr) (compileArg_packs (lifted hv))) (.call trivial)) (code_packs k generic hc)
  | uset x i a k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.cons (get hv) (.call trivial))) (code_packs k generic hc)
  | sset x i j a t k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.cons (get hv) (.call trivial))) (code_packs k generic hc)
  | setTag x t k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.call trivial)) (code_packs k generic hc)
  | del x k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.call trivial)) (code_packs k generic hc)
  | inc x n b q k =>
    obtain ⟨c', hc, ok⟩ := core_bind ok
    have rest := code_packs k generic hc
    dsimp only at ok
    split at ok
    · cases ok; exact rest
    · obtain ⟨r, hr, ok⟩ := core_bind ok
      cases ok
      exact .append (.cons (get hr) (.call trivial)) rest
  | dec x n b q o k =>
    obtain ⟨c', hc, ok⟩ := core_bind ok
    have rest := code_packs k generic hc
    dsimp only at ok
    split at ok
    · cases ok; exact rest
    · obtain ⟨r, hr, ok⟩ := core_bind ok
      cases ok
      exact .append (.cons (get hr) (.call trivial)) rest
termination_by sizeOf code
decreasing_by
  all_goals subst code
  all_goals first | assumption | decreasing_tactic

private theorem decl_packs {cached : Array Name} {decl : LCNF.Decl .impure} {f : Function}
    (ok : lowerDeclWithClosureCandidates program cached none decl = .ok (some f)) : Packs program f.body := by
  unfold lowerDeclWithClosureCandidates at ok
  split at ok
  · cases ok
  · next code value =>
    obtain ⟨ps, _, ok⟩ := ok_bind ok
    obtain ⟨ls, _, ok⟩ := ok_bind ok
    obtain ⟨ls', _, ok⟩ := ok_bind ok
    dsimp only at ok
    obtain ⟨body, compiled, ok⟩ := ok_bind ok
    have packs := code_packs code (ctx := {
      program, localKinds := ps.reverse ++ ls'.reverse, cachedDeclarations := cached,
      closureCandidates? := none }) rfl (finishCompileResult_eq_ok_iff.mp compiled)
    split at ok
    · cases ok; exact packs
    · split at ok <;> cases ok; exact packs

private theorem rows_source {g : LCNF.Decl .impure → Except CompileError (Option Function)} {f : Function} :
    ∀ (l : List (LCNF.Decl .impure)) (out : List Function), l.filterMapM g = .ok out → f ∈ out →
      ∃ d, g d = .ok (some f) := by
  intro l
  induction l with
  | nil => intro out ok h; cases ok; cases h
  | cons d l ih =>
    intro out ok h
    rw [List.filterMapM_cons] at ok
    obtain ⟨r, one, ok⟩ := ok_bind ok
    cases r with
    | none => exact ih out ok h
    | some g =>
      obtain ⟨tail, two, ok⟩ := ok_bind ok
      cases ok
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨d, one⟩
      · exact ih tail two h

/-- **The code of every function of a lowered module.** -/
theorem packs_of_lower {out : Fir.Wasm.Module} (lowered : lower program = .ok out) :
    ∀ f ∈ out.functions, Packs program f.body := by
  obtain ⟨declared, externals, rows, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp lowered
  intro fn memF
  rcases Array.mem_append.mp memF with memF | memF
  · have rows' := congrArg (Functor.map Array.toList) rows
    rw [Array.toList_filterMapM] at rows'
    obtain ⟨d, row⟩ := rows_source _ _ rows' (by simpa using memF)
    exact decl_packs row
  · obtain ⟨n, rfl⟩ := mem_applyFunctions memF
    exact applyFunction_packs

/-- The module of a program packs only descriptors that fit a declaration of the program. -/
theorem shapes_of_lower {out : Fir.Wasm.Module} (lowered : lower program = .ok out) {f : Name} {ks : Array AbiKind}
    (packed : (f, ks) ∈ Fir.Wasm.Concrete.SpecHeap.packedShapes out.runtimeOperations) :
    ∃ arity, Shape program f arity ks := by
  obtain ⟨arity, fixed, result, mem⟩ := Fir.Wasm.Concrete.SpecHeap.mem_packedShapes.mp packed
  have code := packs_of_lower lowered
  obtain ⟨declared, externals, rows, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp lowered
  rcases mem_addDeclaredCacheOps_iff.mp mem with hCol | ⟨_, _, _, _, _, _, _, hEq⟩
  · obtain ⟨fn, memF, called⟩ := RoutedOps.mem_collectRuntimeOps.mp hCol
    exact ⟨arity, (code fn memF).shape called⟩
  · cases hEq

theorem same_decl (unique : program.NamesUnique) {d d' : LCNF.Decl .impure} (mem : d ∈ program.decls)
    (mem' : d' ∈ program.decls) (name : d.name = d'.name) : d = d' := by
  have go : ∀ l : List (LCNF.Decl .impure), l.Pairwise (fun a b => a.name ≠ b.name) → d ∈ l → d' ∈ l → d = d' := by
    intro l
    induction l with
    | nil => intro _ mem; cases mem
    | cons a l ih =>
      intro unique mem mem'
      obtain ⟨head, unique⟩ := List.pairwise_cons.mp unique
      rcases List.mem_cons.mp mem with here | rest <;> rcases List.mem_cons.mp mem' with here' | rest'
      · rw [here, here']
      · exact absurd (here ▸ name) (head _ rest')
      · exact absurd (here' ▸ name.symm) (head _ rest)
      · exact ih unique rest rest'
  exact go _ unique (Array.mem_toList_iff.mpr mem) (Array.mem_toList_iff.mpr mem')

/-- The descriptor of a related closure fits the declaration of its function, if the names of the program are unique. -/
theorem shape_fits {out : Fir.Wasm.Module} (lowered : lower program = .ok out)
    {tables : Fir.Wasm.Concrete.SpecHeap.ClosureTables}
    (same : tables.shapes = Fir.Wasm.Concrete.SpecHeap.packedShapes out.runtimeOperations)
    (unique : program.NamesUnique) {f : Name} {ks : Array AbiKind} {d : LCNF.Decl .impure}
    (found : program.findDecl? f = some d) (packed : (f, ks) ∈ tables.shapes) :
    ∃ params, declarationParameterKinds? program d = some params ∧ KindsFit ks params := by
  obtain ⟨_, d', mem, name, params, kinds, _, _, fit⟩ := shapes_of_lower lowered (same ▸ packed)
  have here : d.name = f := by simpa using Array.find?_some found
  cases same_decl unique mem (Array.mem_of_find?_eq_some found) (name.trans here.symm)
  exact ⟨params, kinds, fit⟩

end FirTalos.ClosureShapes

module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedClosureFrame
public import FirTalos.HostedClosureMachine
public import FirTalos.HostedClosureTransfer
public import FirTalos.HostedGeneralInternalFallback
public import FirTalos.HostedGeneralExternalCall
import all FirTalos.HostedContinuation
import all FirTalos.HostedEntry
import all FirTalos.HostedClosureTransfer
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedGeneralExternalCall
import all FirTalos.HostedResetReuseExec
import all FirTalos.HostedDirectCallContract
import all FirTalos.HostedGeneralSimulation

/-!
# Calling a closure with all its arguments in the general simulation

One step of `SimStateRel` at `let d := x raw`, where the closure `x` needs
exactly the arguments `raw` and the site has a row for it. The source needs
three steps: the let suspends, the closure is taken, the function is entered.
The target runs the tests up to the row, loads the captures and the arguments,
and calls the function. The frames of the new state are the ones of
`ClosureFrame`, so `general_step_closure_return` is the step at the return.

The step works with both kinds of hosts, for every closure, any number of
tests before the row, at any call depth and after any trace.

The target passes the word 0 for an erased argument. `KindSound` says that a
local of the kind `erased` holds the erased value, and `unrefined`, the second
half of `Accepted`, that the function has no parameter that the compiler erases
although its type is an object type.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open FirTalos.ClosureShapes (KindsFit projects)
open private split_program from FirTalos.HostedContinuation
open private bind_success from FirTalos.HostedEntry
open Fir.LeanIR.Spec.RC (bindList bind_eq)
open private transfer_charge from FirTalos.HostedClosureTransfer
open private persistentPreserved_refl persistentPreserved_trans persistentPreserved_retains
  persistentPreserved_release persistentPreserved_setIfInBounds_of_nonPersistent NoFail
  noFail_pure noFail_bind noFail_need noFail_ensure noFail_live noFail_scopeArg noFail_arrayMapM
  from FirTalos.HostedBalancedRC
open FirTalos.HostedSteps (PersistentPreserved)
open private noFail_retains noFail_release from FirTalos.HostedGeneralExternalCall
open private noFail_bindParams from FirTalos.HostedResetReuseExec
open private check_let_tail_dc' from FirTalos.HostedDirectCallContract
open private binderNamesUnique_let_step binderNamesUnique_jmp_step from FirTalos.HostedGeneralSimulation

/-! ## The arguments -/

section
variable {sc : Spec.Scope .bits32} {raw : Array Spec.Arg} {args : Array (Spec.Value .bits32)}

private theorem mapM_at (mapped : raw.mapM sc.arg = .ok args) :
    args.size = raw.size ∧ ∀ (j : Nat) a, raw[j]? = some a → ∃ v, args[j]? = some v ∧ sc.arg a = .ok v := by
  have go : ∀ (xs : List Spec.Arg) (ys : List (Spec.Value .bits32)), xs.mapM sc.arg = .ok ys →
      ys.length = xs.length ∧ ∀ (j : Nat) a, xs[j]? = some a → ∃ v, ys[j]? = some v ∧ sc.arg a = .ok v := by
    intro xs
    induction xs with
    | nil => intro ys h; simp [pure, Except.pure] at h; subst ys; simp
    | cons a xs ih =>
      intro ys h
      rw [List.mapM_cons] at h
      obtain ⟨v, hv, h⟩ := bind_success h
      obtain ⟨vs, hvs, h⟩ := bind_success h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst ys
      obtain ⟨len, each⟩ := ih vs hvs
      refine ⟨by simp [len], fun j b at_ => ?_⟩
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at at_; subst b; exact ⟨v, rfl, hv⟩
      | succ j => simpa using each j b (by simpa using at_)
  rw [Array.mapM_eq_mapM_toList] at mapped
  cases run : raw.toList.mapM sc.arg with
  | error => simp [run] at mapped
  | ok ys =>
    simp only [run, Functor.map, Except.map, Except.ok.injEq] at mapped
    subst args
    simpa using go _ _ run

private theorem args_kind {ctx : Fir.Wasm.Context} {code : List Instruction} {kinds : Array AbiKind}
    (compiled : compileArgs ctx raw = .ok (code, kinds)) {j : Nat} {a : Spec.Arg} {k : AbiKind}
    (atRaw : raw[j]? = some a) (atKind : kinds[j]? = some k) :
    (a = .erased ∧ k = .erased) ∨ ∃ y, a = .fvar y ∧ findLocalKind? ctx.localKinds y = some k := by
  have go : ∀ (xs : List Spec.Arg) (acc out : List Instruction × Array AbiKind),
      xs.foldlM (fun (acc : List Instruction × Array AbiKind) arg => do
        let (argument, kind) ← compileArg ctx arg
        return (acc.1 ++ argument, acc.2.push kind)) acc = .ok out →
      (∀ i, i < acc.2.size → out.2[i]? = acc.2[i]?) ∧
      ∀ (j : Nat) a k, xs[j]? = some a → out.2[acc.2.size + j]? = some k →
        (a = .erased ∧ k = .erased) ∨ ∃ y, a = .fvar y ∧ findLocalKind? ctx.localKinds y = some k := by
    intro xs
    induction xs with
    | nil =>
      intro acc out h
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst out
      exact ⟨fun _ _ => rfl, by simp⟩
    | cons b xs ih =>
      intro acc out h
      rw [List.foldlM_cons] at h
      obtain ⟨mid, first, h⟩ := bind_success h
      obtain ⟨⟨argument, kind⟩, one, first⟩ := bind_success first
      simp only [pure, Except.pure, Except.ok.injEq] at first
      subst mid
      obtain ⟨old, new⟩ := ih _ _ h
      refine ⟨fun i lt => ?_, fun j a k at_ here => ?_⟩
      · rw [old i (by simp; omega), Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt]
      · cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
          subst b
          rw [Nat.add_zero, old _ (by simp)] at here
          simp only [Array.getElem?_push_size, Option.some.injEq] at here
          subst k
          cases a with
          | erased => cases one; exact .inl ⟨rfl, rfl⟩
          | type _ h => nomatch h
          | fvar y =>
            simp only [compileArg] at one
            split at one
            · rename_i k' found
              cases one
              exact .inr ⟨y, rfl, found⟩
            · cases one
        | succ j =>
          refine new j a k (by simpa using at_) ?_
          rw [← here]
          congr 1
          simp
          omega
  unfold compileArgs at compiled
  rw [← Array.foldlM_toList] at compiled
  exact (go raw.toList ([], #[]) (code, kinds) compiled).2 j a k (by simpa using atRaw) (by simpa using atKind)

/-- The bound values of a call, position by position. -/
private theorem bind_values {params : Array Spec.Param} {vs : Array (Spec.Value .bits32)} {env : Spec.Env .bits32}
    (bound : Spec.bindParams [] params vs = .ok env) :
    ∃ bs : List (Spec.Value .bits32), bs.length = params.size ∧ env = (Spec.RC.pairs params.toList bs).reverse ∧
      ∀ (i : Nat) b, bs[i]? = some b → ∃ p v t, params[i]? = some p ∧ vs[i]? = some v ∧
        ImpureType.ofExpr? p.type = some t ∧ Spec.checkedValue v t = .ok b := by
  have go : ∀ (ps : List Spec.Param) (rvs : List (Spec.Value .bits32)) (acc : Spec.Env .bits32),
      ps.length = rvs.length → bindList acc ps rvs = .ok env →
      ∃ bs : List (Spec.Value .bits32), bs.length = ps.length ∧ env = (Spec.RC.pairs ps bs).reverse ++ acc ∧
        ∀ (i : Nat) b, bs[i]? = some b → ∃ p v t, ps[i]? = some p ∧ rvs[i]? = some v ∧
          ImpureType.ofExpr? p.type = some t ∧ Spec.checkedValue v t = .ok b := by
    intro ps
    induction ps with
    | nil =>
      intro rvs acc len ok
      cases rvs with
      | cons => simp at len
      | nil => simp [bindList] at ok; subst env; exact ⟨[], rfl, by simp [Spec.RC.pairs], by simp⟩
    | cons p ps ih =>
      intro rvs acc len ok
      cases rvs with
      | nil => simp at len
      | cons v rvs =>
        simp only [bindList] at ok
        obtain ⟨t, type, ok⟩ := bind_success ok
        obtain ⟨b, value, ok⟩ := bind_success ok
        obtain ⟨bs, count, eq, each⟩ := ih rvs ((p.fvarId, b) :: acc) (by simpa using len) ok
        refine ⟨b :: bs, by simp [count], by rw [eq]; simp [Spec.RC.pairs, List.reverse_cons, List.append_assoc],
          fun i c at_ => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
          subst c
          exact ⟨p, v, t, rfl, rfl, Spec.need_ok type, value⟩
        | succ i => simpa using each i c (by simpa using at_)
  have size := (Spec.RC.bindParams_typed bound).1
  rw [bind_eq [] size] at bound
  obtain ⟨bs, len, eq, each⟩ := go params.toList vs.toList [] (by simpa using size) bound
  exact ⟨bs, by simpa using len, by simpa using eq, by simpa using each⟩
end

private theorem kinds_at {program : ImpureProgram} {decl : Spec.Decl} {params : Array AbiKind}
    (kinds : declarationParameterKinds? program decl = some params) {i : Nat} {p : Spec.Param}
    (at_ : decl.params[i]? = some p) : ∃ k, params[i]? = some k ∧ declarationParamKind? program decl p = some k := by
  have go : ∀ (ps : List Spec.Param) (ks : List AbiKind), ps.mapM (declarationParamKind? program decl) = some ks →
      ∀ (i : Nat) p, ps[i]? = some p → ∃ k, ks[i]? = some k ∧ declarationParamKind? program decl p = some k := by
    intro ps
    induction ps with
    | nil => intro ks _ i p at_; simp at at_
    | cons q ps ih =>
      intro ks ok i p at_
      rw [List.mapM_cons] at ok
      obtain ⟨k, first, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ks', rest, ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      cases i with
      | zero => cases at_; exact ⟨k, rfl, first⟩
      | succ i => simpa using ih ks' rest i p (by simpa using at_)
  have list : decl.params.toList.mapM (declarationParamKind? program decl) = some params.toList := by
    have := congrArg (Option.map Array.toList) kinds
    simpa [declarationParameterKinds?, ← Array.toList_mapM] using this
  simpa using go _ _ list i p (by simpa using at_)

/-- A parameter that is not refined is erased exactly if its type is. -/
private theorem param_kind {program : ImpureProgram} {decl : Spec.Decl} {p : Spec.Param} {t : ImpureType} {k : AbiKind}
    (plain : erasedOnlyParameter program decl p = false) (type : ImpureType.ofExpr? p.type = some t)
    (kind : declarationParamKind? program decl p = some k) : k = .erased ↔ t = .erased ∨ t = .void := by
  unfold declarationParamKind? at kind
  rw [abiKind?_eq_impureType_ofExpr? _ _ type, plain] at kind
  cases t with
  | scalar s => cases s <;> simp [impureTypeToAbiKind?] at kind <;> subst k <;> simp
  | _ => simp [impureTypeToAbiKind?] at kind; subst k; simp

private theorem checked_kept {v b : Spec.Value .bits32} {t : ImpureType} (kept : ¬ (t = .erased ∨ t = .void))
    (ok : Spec.checkedValue v t = .ok b) : b = v := by
  have no : (t == .erased || t == .void) = false := by
    cases t with
    | erased => exact (kept (.inl rfl)).elim
    | void => exact (kept (.inr rfl)).elim
    | scalar s => cases s <;> rfl
    | _ => rfl
  unfold Spec.checkedValue at ok
  simp only [no, Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, _, ok⟩ := bind_success ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  exact ok.symm

private theorem checked_erased {v b : Spec.Value .bits32} {t : ImpureType} (gone : t = .erased ∨ t = .void)
    (ok : Spec.checkedValue v t = .ok b) : b = .erased := by
  have yes : (t == .erased || t == .void) = true := by rcases gone with rfl | rfl <;> rfl
  unfold Spec.checkedValue at ok
  simp only [yes, ↓reduceIte] at ok
  obtain ⟨_, _, ok⟩ := bind_success ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  exact ok.symm

/-- **The words of the call are the words of the bound parameters.** The captures come first. -/
private theorem call_words {program : ImpureProgram} {decl : Spec.Decl} {ctx : Fir.Wasm.Context}
    {sc : Spec.Scope .bits32} {raw : Array Spec.Arg} {fixed args : Array (Spec.Value .bits32)} {am : AddrMap}
    {code : List Instruction} {kinds params : Array AbiKind} {arity : Nat} {env : Spec.Env .bits32}
    {words fields : List Word32}
    (plain : ∀ p ∈ decl.params, erasedOnlyParameter program decl p = false)
    (sound : KindSound ctx.localKinds sc)
    (paramKinds : declarationParameterKinds? program decl = some params) (count : params.size = arity)
    (compiled : compileArgs ctx raw = .ok (code, kinds)) (mapped : raw.mapM sc.arg = .ok args)
    (fit : kindsLeanCompatible kinds (params.extract fixed.size arity) = true)
    (bound : Spec.bindParams [] decl.params (fixed ++ args) = .ok env)
    (captures : List.Forall₂ (fun i w => ∀ v, fixed[i]? = some v → LoadedCapture am params i w v)
      (List.range fixed.size) words)
    (values : TraceRel (SpecValueRel am) (fields.map ConcreteValue.word32).toArray args) :
    ∃ bs : List (Spec.Value .bits32), bs.length = decl.params.size ∧
      env = (Spec.RC.pairs decl.params.toList bs).reverse ∧
      TraceRel (SpecValueRel am) ((words ++ fields).map ConcreteValue.word32).toArray bs.toArray := by
  obtain ⟨bs, len, eq, each⟩ := bind_values bound
  have size := (Spec.RC.bindParams_typed bound).1
  obtain ⟨argSize, argAt⟩ := mapM_at mapped
  have kindSize : kinds.size = raw.size := (Fir.Wasm.Concrete.SpecHeap.compileArgs_shape compiled).2
  have wordSize : words.length = fixed.size := by simpa using captures.length_eq.symm
  have fieldSize : fields.length = args.size := by simpa using values.1
  have kindAt : ∀ (i : Nat) p, decl.params[i]? = some p → ∃ k, params[i]? = some k ∧
      declarationParamKind? program decl p = some k := fun i p at_ => kinds_at paramKinds at_
  refine ⟨bs, len, eq, by simp [wordSize, fieldSize, len, size], fun i left right => ?_⟩
  have inBs : i < bs.length := by simpa using right
  obtain ⟨p, v, t, atParam, atValue, type, value⟩ := each i _ (List.getElem?_eq_getElem inBs)
  obtain ⟨k, atKind, kind⟩ := kindAt i p atParam
  have same := param_kind (plain p (Array.mem_of_getElem? atParam)) type kind
  simp only [List.getElem_toArray, List.getElem_map]
  by_cases inside : i < fixed.size
  · have atWord : (words ++ fields)[i]'(by simpa using left) = words[i]'(by omega) := by
      rw [List.getElem_append_left]
    rw [atWord]
    rw [Array.getElem?_append_left inside] at atValue
    have loaded := (List.forall₂_iff_get.mp captures).2 i (by simpa using inside) (by omega) v
      (by simpa using atValue)
    simp only [List.get_eq_getElem, List.getElem_range] at loaded
    unfold LoadedCapture projects at loaded
    simp only [atKind] at loaded
    by_cases gone : t = .erased ∨ t = .void
    · rw [same.mpr gone] at loaded
      simp only [Bool.false_eq_true, ↓reduceIte] at loaded
      rw [loaded, checked_erased gone value]
      exact .erased
    · have kept : k ≠ .erased := fun e => gone (same.mp e)
      rw [checked_kept gone value]
      cases k <;> first | exact loaded | exact (kept rfl).elim
  · have ge : fixed.size ≤ i := by omega
    rw [Array.getElem?_append_right ge] at atValue
    have inArgs : i - fixed.size < args.size := (Array.getElem?_eq_some_iff.mp atValue).1
    have atWord : (words ++ fields)[i]'(by simpa using left) = fields[i - fixed.size]'(by omega) := by
      rw [List.getElem_append_right (by omega)]
      simp only [wordSize]
    rw [atWord]
    have related := values.2 (i - fixed.size) (by simpa using (show i - fixed.size < fields.length by omega)) inArgs
    have here : args[i - fixed.size] = v := by
      rw [Array.getElem?_eq_getElem inArgs] at atValue; exact Option.some.inj atValue
    rw [here] at related
    simp only [List.getElem_toArray, List.getElem_map] at related
    by_cases gone : t = .erased ∨ t = .void
    · have gone' := same.mpr gone
      subst k
      have inRaw : i - fixed.size < raw.size := by omega
      have atArgKind := Array.getElem?_eq_getElem (xs := kinds) (i := i - fixed.size) (by omega)
      have isErased : kinds[i - fixed.size]'(by omega) = .erased := by
        simp only [kindsLeanCompatible, Bool.and_eq_true, beq_iff_eq] at fit
        have all := Array.all_eq_true.mp fit.2 (i - fixed.size) (by
          rw [Array.size_zip, ← fit.1]; omega)
        simp only [Array.getElem_zip, Array.getElem_extract] at all
        have : params[fixed.size + (i - fixed.size)]'(by
            have := (Array.getElem?_eq_some_iff.mp atKind).1; omega) = .erased := by
          have := (Array.getElem?_eq_some_iff.mp atKind).2
          simpa only [Nat.add_sub_cancel' ge] using this
        rw [this] at all
        generalize kinds[i - fixed.size]'(by omega) = q at all ⊢
        cases q <;> first | rfl | cases all
      rw [isErased] at atArgKind
      obtain ⟨w, atW, read⟩ := argAt _ _ (Array.getElem?_eq_getElem inRaw)
      cases Option.some.inj (atW.symm.trans atValue)
      have empty : v = .erased := by
        rcases args_kind compiled (Array.getElem?_eq_getElem inRaw) atArgKind with ⟨e, _⟩ | ⟨y, e, found⟩
        · rw [e] at read; exact (Except.ok.inj read).symm
        · rw [e] at read; exact sound read found
      rw [checked_erased gone value]
      exact empty ▸ related
    · rw [checked_kept gone value]
      exact related

/-! ## The source -/

section
variable {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {start : Spec.State .bits32} {n : Nat}
  {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code} {fr : List (Spec.Frame .bits32)}
  {rt : Spec.Runtime .bits32} {x : FVarId} {raw : Array Spec.Arg} {loc : Spec.Location} {c : Spec.HeapCell .bits32}
  {f : Name} {arity : Nat} {fixed : Array (Spec.Value .bits32)}

private theorem next_or_fault {s : Spec.State .bits32} {run : Spec.Exec (Spec.State .bits32)}
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n = .inr s)
    (eq : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle s = run >>= fun next => pure (.inr next))
    (nf : NoFail run) :
    (∃ next, run = .ok next ∧ Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) = .inr next) ∨
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) = .inl (.goesWrong s.rt.trace) := by
  cases h : run with
  | ok next =>
    refine .inl ⟨next, rfl, ?_⟩
    rw [Spec.atTime, at_]
    simp [Spec.step, eq, h, bind, Except.bind, pure, Except.pure]
  | error e =>
    cases e with
    | failure why => exact (nf why h).elim
    | invalid =>
      right
      rw [Spec.atTime, at_]
      simp [Spec.step, eq, h, bind, Except.bind]

private theorem noFail_retainAll (xs : Array (Spec.Value .bits32)) (h : Spec.Heap .bits32) :
    NoFail (xs.foldlM (fun h x => Spec.retains h x) h) := by
  rw [← Array.foldlM_toList]
  generalize xs.toList = l
  induction l generalizing h with
  | nil => exact noFail_pure _
  | cons v l ih => rw [List.foldlM_cons]; exact noFail_bind (noFail_retains _ _) fun _ => ih _

private theorem noFail_applyClosure (st : Spec.State .bits32) (v : Spec.Value .bits32)
    (args : Array (Spec.Value .bits32)) : NoFail (Spec.applyClosure mod st v args) := by
  unfold Spec.applyClosure
  refine noFail_bind (noFail_need _) fun l => noFail_bind (noFail_live _ _) fun c => ?_
  dsimp only
  split
  · refine noFail_bind (noFail_need _) fun decl => noFail_bind (noFail_ensure _ _) fun _ =>
      noFail_bind noFail_bindParams fun _ => ?_
    repeat' first
      | exact noFail_pure _
      | exact noFail_retainAll _ _
      | exact noFail_release _ _
      | (refine noFail_bind ?_ fun _ => ?_)
      | split
  · intro _ e; cases e

/-- The source applies closures only, or it faults. -/
theorem apply_closure {v : Spec.Value .bits32} {args : Array (Spec.Value .bits32)}
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n = .inr ⟨.apply v args, fr, rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) = .inl (.goesWrong rt.trace) ∨
    ∃ loc c f arity fixed, v = .object (.heap loc) ∧ Spec.live rt.heap loc = .ok c ∧
      c.object = .closure f arity fixed := by
  rcases next_or_fault at_ rfl (noFail_applyClosure _ _ _) with ⟨s, run, _⟩ | fault
  case inr => exact .inl fault
  right
  unfold Spec.applyClosure at run
  obtain ⟨l, ptr, run⟩ := bind_success run
  obtain ⟨c, live, run⟩ := bind_success run
  have ptr := Spec.need_ok ptr
  have isHeap : v = .object (.heap l) := by
    cases v with
    | object o => cases o with
      | heap l' => cases ptr; rfl
      | tagged => cases ptr
    | _ => cases ptr
  dsimp only at run
  split at run
  next f arity fixed shape => exact ⟨l, c, f, arity, fixed, isHeap, live, shape⟩
  next => cases run

/-- **The source takes a closure.** It faults, or one step later the closure is taken and there are three cases:
too few arguments, enough, or too many. -/
theorem apply_object {args : Array (Spec.Value .bits32)}
    (at1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n = .inr ⟨.apply (.object (.heap loc)) args, fr, rt⟩)
    (live : Spec.live rt.heap loc = .ok c) (shape : c.object = .closure f arity fixed) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) = .inl (.goesWrong rt.trace) ∨
    ∃ decl env heap, args.isEmpty = false ∧
      mod.program.findDecl? f = some decl ∧ Spec.boxedABI decl = true ∧ (mod.metaOf f).boxedABI = true ∧
      decl.params.size = arity ∧ fixed.size < arity ∧
      Spec.bindParams [] (decl.params.extract 0 (fixed ++ args).size) ((fixed ++ args).extract 0 arity) = .ok env ∧
      Transferred rt.heap loc c fixed heap ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) = .inr (
        if (fixed ++ args).size < arity then
          ⟨.ret (Spec.alloc heap (.closure f arity (fixed ++ args))).2, fr,
            { rt with heap := (Spec.alloc heap (.closure f arity (fixed ++ args))).1 }⟩
        else ⟨.call f ((fixed ++ args).extract 0 arity),
          if arity < (fixed ++ args).size then .apply ((fixed ++ args).extract arity (fixed ++ args).size) :: fr
          else fr, { rt with heap := heap }⟩) := by
  rcases next_or_fault at1 rfl (noFail_applyClosure _ _ _) with ⟨s2, run, at2⟩ | fault
  case inr => exact .inl fault
  unfold Spec.applyClosure at run
  obtain ⟨l, ptr, run⟩ := bind_success run
  cases Option.some.inj (Spec.need_ok ptr)
  obtain ⟨c', live', run⟩ := bind_success run
  cases Except.ok.inj (live.symm.trans live')
  simp only [shape] at run
  obtain ⟨decl, find, run⟩ := bind_success run
  obtain ⟨_, guard, run⟩ := bind_success run
  have checks := Spec.ensure_ok guard
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checks
  obtain ⟨⟨⟨⟨some_, flag⟩, boxed⟩, count⟩, lt⟩ := checks
  obtain ⟨env, bound, run⟩ := bind_success run
  have pull {α β γ : Type} (b : Prop) [Decidable b] (u : Spec.Exec α) (v : Spec.Exec β)
      (z : β → Spec.Exec α) (j : α → Spec.Exec γ) :
      (if b then u >>= j else v >>= fun a => z a >>= j) =
      ((if b then u else v >>= z) >>= j) := by split <;> simp [bind_assoc]
  rw [pull] at run
  obtain ⟨heap, consume, run⟩ := bind_success run
  have effect : Transferred rt.heap loc c fixed heap := by
    unfold Transferred
    split at consume
    next ex => rw [ite_eq_left ex]; cases consume; rw [← shape]
    next shared =>
      rw [ite_eq_right shared]
      obtain ⟨mid, keep, drop⟩ := bind_success consume
      rw [← Array.foldlM_toList] at keep
      exact ⟨mid, keep, drop⟩
  refine .inr ⟨decl, env, heap, by simpa using some_, Spec.need_ok find, boxed, flag, count, lt, bound,
    effect, ?_⟩
  rw [at2]
  congr 1
  split at run
  next less => rw [ite_eq_left less]; cases run; rfl
  next more => rw [ite_eq_right more]; cases run; rfl

/-- **The source at any application** of a closure with an argument. It faults, or after two steps it has
taken the closure. The rest is one of three cases: too few arguments, enough, or too many. -/
theorem apply_take
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n = .inr ⟨.code sc (.let d tail), fr, rt⟩)
    (rhs : d.value = .fvar x raw) (read : sc.get x = .ok (.object (.heap loc)))
    (live : Spec.live rt.heap loc = .ok c) (shape : c.object = .closure f arity fixed) :
    (∃ N, n < N ∧ Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start N = .inl (.goesWrong rt.trace) ∧
      FaultOrigin mod oracle start n N) ∨
    ∃ ty args decl env heap, ImpureType.ofExpr? d.type = some ty ∧ raw.mapM sc.arg = .ok args ∧
      mod.program.findDecl? f = some decl ∧ Spec.boxedABI decl = true ∧ (mod.metaOf f).boxedABI = true ∧
      decl.params.size = arity ∧ fixed.size < arity ∧
      Spec.bindParams [] (decl.params.extract 0 (fixed ++ args).size) ((fixed ++ args).extract 0 arity) = .ok env ∧
      Transferred rt.heap loc c fixed heap ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) =
        .inr ⟨.apply (.object (.heap loc)) args, .bind sc d.fvarId ty tail :: fr, rt⟩ ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 2) = .inr (
        if (fixed ++ args).size < arity then
          ⟨.ret (Spec.alloc heap (.closure f arity (fixed ++ args))).2, .bind sc d.fvarId ty tail :: fr,
            { rt with heap := (Spec.alloc heap (.closure f arity (fixed ++ args))).1 }⟩
        else ⟨.call f ((fixed ++ args).extract 0 arity),
          if arity < (fixed ++ args).size then
            .apply ((fixed ++ args).extract arity (fixed ++ args).size) :: .bind sc d.fvarId ty tail :: fr
          else .bind sc d.fvarId ty tail :: fr, { rt with heap := heap }⟩) := by
  -- the let suspends
  rcases next_or_fault at_ rfl (by
    simp only [Spec.runCode]; unfold Spec.evalLet; rw [rhs]
    exact noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_arrayMapM (noFail_scopeArg sc) raw) fun _ => noFail_pure _) with ⟨s1, run, at1⟩ | fault
  case inr => exact .inl ⟨_, Nat.lt_succ_self _, fault, .here⟩
  simp only [Spec.runCode] at run
  unfold Spec.evalLet at run
  obtain ⟨ty, type, run⟩ := bind_success run
  dsimp only at run
  rw [rhs] at run
  dsimp only at run
  obtain ⟨v, get, run⟩ := bind_success run
  cases Except.ok.inj (read.symm.trans get)
  obtain ⟨args, mapped, run⟩ := bind_success run
  cases run
  -- the closure is taken
  rcases apply_object at1 live shape with fault |
    ⟨decl, env, heap, _, find, boxed, flag, count, lt, bound, effect, at2⟩
  · exact .inl ⟨_, by omega, fault, .other at1 trivial⟩
  exact .inr ⟨ty, args, decl, env, heap, Spec.need_ok type, mapped, find, boxed, flag, count, lt, bound, effect, at1,
    at2⟩

/-- **The source calls a function that closures may have.** It faults, or one step later it is in the body. -/
theorem source_call {decl : Spec.Decl} {vs : Array (Spec.Value .bits32)}
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n = .inr ⟨.call f vs, fr, rt⟩)
    (found : mod.program.findDecl? f = some decl) (boxed : Spec.boxedABI decl = true) (some_ : 0 < vs.size)
    (top : (∃ sc y t k rest, fr = .bind sc y t k :: rest) ∨ ∃ xs rest, fr = .apply xs :: rest) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) = .inl (.goesWrong rt.trace) ∨
    ∃ body resTy env, decl.value = .code body ∧ ImpureType.ofExpr? decl.type = some resTy ∧
      Spec.bindParams [] decl.params vs = .ok env ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) =
        .inr ⟨.code { env := env, result := some resTy } body, fr, rt⟩ := by
  obtain ⟨body, isCode⟩ : ∃ body, decl.value = .code body := by
    unfold Spec.boxedABI at boxed
    cases value : decl.value with
    | code body => exact ⟨body, rfl⟩
    | extern => simp [value] at boxed
  have positive : vs.isEmpty = false := by
    have ne : vs.size ≠ 0 := by omega
    simp [Array.isEmpty, ne]
  have enter : (∃ resTy env, ImpureType.ofExpr? decl.type = some resTy ∧
      Spec.bindParams [] decl.params vs = .ok env ∧
      Spec.invoke mod oracle ⟨.call f vs, fr, rt⟩ f vs =
        .ok ⟨.code { env := env, result := some resTy } body, fr, rt⟩) ∨
      Spec.invoke mod oracle ⟨.call f vs, fr, rt⟩ f vs = .error .invalid := by
    unfold Spec.invoke
    rcases top with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    all_goals
      cases bound : Spec.bindParams [] decl.params vs with
      | error e =>
        cases e with
        | failure why => exact (noFail_bindParams why bound).elim
        | invalid => right; simp [found, Spec.need, bound, bind, Except.bind]
      | ok env =>
        cases result : ImpureType.ofExpr? decl.type with
        | none => right; simp [found, Spec.need, bound, result, bind, Except.bind]
        | some resTy =>
          cases cls : (mod.metaOf f).initClass with
          | regular | initEffect =>
            left
            refine ⟨resTy, env, rfl, rfl, ?_⟩
            simp [found, Spec.need, Spec.ensure, bound, result, cls, positive, isCode, bind, Except.bind, pure, Except.pure]
          | _ =>
            right
            simp [found, Spec.need, Spec.ensure, bound, result, cls, positive, bind, Except.bind]
  rcases enter with ⟨resTy, env, result, bound, run⟩ | bad
  · refine .inr ⟨body, resTy, env, isCode, result, bound, ?_⟩
    rw [Spec.atTime, at_]
    simp [Spec.step, Spec.advance, run, bind, Except.bind, pure, Except.pure]
  · left
    rw [Spec.atTime, at_]
    simp [Spec.step, Spec.advance, bad, bind, Except.bind]

/-- **The source at an exact application.** It faults, or after three steps it is in the body of the function,
with the captures and the arguments bound and the let suspended. -/
theorem apply_exact
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n = .inr ⟨.code sc (.let d tail), fr, rt⟩)
    (rhs : d.value = .fvar x raw) (read : sc.get x = .ok (.object (.heap loc)))
    (live : Spec.live rt.heap loc = .ok c) (shape : c.object = .closure f arity fixed)
    (size : fixed.size + raw.size = arity) :
    (∃ N, n < N ∧ Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start N = .inl (.goesWrong rt.trace) ∧
      FaultOrigin mod oracle start n N) ∨
    ∃ ty args decl body resTy env heap, ImpureType.ofExpr? d.type = some ty ∧ raw.mapM sc.arg = .ok args ∧
      mod.program.findDecl? f = some decl ∧ decl.value = .code body ∧ Spec.boxedABI decl = true ∧
      decl.params.size = arity ∧ fixed.size < arity ∧ ImpureType.ofExpr? decl.type = some resTy ∧
      Spec.bindParams [] decl.params (fixed ++ args) = .ok env ∧ Transferred rt.heap loc c fixed heap ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) =
        .inr ⟨.apply (.object (.heap loc)) args, .bind sc d.fvarId ty tail :: fr, rt⟩ ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 3) =
        .inr ⟨.code { env := env, result := some resTy } body, .bind sc d.fvarId ty tail :: fr,
          { rt with heap := heap }⟩ := by
  rcases apply_take at_ rhs read live shape with fault |
    ⟨ty, args, decl, _, heap, type, mapped, found, boxed, _, count, lt, _, effect, at1, at2⟩
  · exact .inl fault
  have full : (fixed ++ args).size = arity := by rw [Array.size_append, (mapM_at mapped).1, size]
  have whole : (fixed ++ args).extract 0 arity = fixed ++ args := by rw [← full, Array.extract_size]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), whole] at at2
  -- the function is entered
  rcases source_call at2 found boxed (by omega) (.inl ⟨_, _, _, _, _, rfl⟩) with fault | ⟨body, resTy, env, isCode, result, bound, at3⟩
  · exact .inl ⟨_, by omega, fault, .other at2 trivial⟩
  exact .inr ⟨ty, args, decl, body, resTy, env, heap, type, mapped, found, isCode, boxed, count, lt,
    result, bound, effect, at1, at3⟩
end

/-- Taking a closure keeps every live persistent cell. -/
private theorem transferred_keeps {h h' : Spec.Heap .bits32} {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {xs : Array (Spec.Value .bits32)} (live : Spec.live h l = .ok c) (transfer : Transferred h l c xs h') :
    PersistentPreserved h h' := by
  unfold Transferred at transfer
  split at transfer
  · rename_i ex
    subst h'
    refine persistentPreserved_setIfInBounds_of_nonPersistent (Spec.live_ok live).1 ?_
    simp only [Spec.HeapCell.exclusive, Bool.and_eq_true, Bool.not_eq_true'] at ex
    exact ex.1.1.2
  · obtain ⟨mid, retain, release⟩ := transfer
    refine persistentPreserved_trans ?_ (persistentPreserved_release release)
    rw [Array.foldlM_toList] at retain
    exact Spec.fold_ok (P := fun t => PersistentPreserved h t)
      (fun _ _ _ kept step => persistentPreserved_trans kept (persistentPreserved_retains step))
      (persistentPreserved_refl h) retain

/-! ## The code of a site -/

/-- **The emitted and validated code of a site**: the rows, a load of the result and the rest. Each row falls
through and passes the validator by itself, and so does the code for the case that no row matches. A site without
rows has only this code, and it must fall through with the empty stack. -/
theorem site_split {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {checkLabels : List LabelTarget} {code : List Instruction} {prog : Wasm.Program} {flow : Flow}
    {d : LCNF.LetDecl .impure} {tail : Spec.Code} {x : FVarId} {raw : Array Spec.Arg}
    (rhs : d.value = .fvar x raw) (nonempty : raw.isEmpty = false)
    (falls : siteRows ctx d x raw ≠ [] ∨ ∀ rk ac aks inner, letValueKind d = .ok rk → compileArgs ctx raw = .ok (ac, aks) →
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
        (compileClosureFallback ctx d.fvarId x rk ac aks) = .ok inner → inner.fallthrough = some [])
    (compiled : compileCode ctx (.let d tail) = .ok code)
    (emitted : instructions source fn labels code = .ok prog)
    (valid : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) code = .ok flow)
    (nodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup) :
    ∃ rk ac aks last rest chain dest restProg ky flowRest,
      letValueKind d = .ok rk ∧ compileArgs ctx raw = .ok (ac, aks) ∧
      siteRows ctx d x raw = kindRows ctx d x rk ac aks ∧ compileCode ctx tail = .ok rest ∧
      instructions source fn labels (compileClosureCandidateChainFrom last (siteRows ctx d x raw)) = .ok chain ∧
      prog = chain ++ .localGet dest :: .localSet dest :: restProg ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some dest ∧
      instructions source fn labels rest = .ok restProg ∧
      findLocalKind? (fn.params.toList ++ fn.locals.toList) d.fvarId = some ky ∧
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) rest = .ok flowRest ∧
      (∀ l ∈ flowRest.branches, l ∈ flow.branches) ∧
      (∀ r ∈ siteRows ctx d x raw, (∃ g n k, r.1 = rowTest x g n k) ∧ (∀ i ∈ r.2, i.hasSimpleFallthrough) ∧
        ∃ rowFlow, checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) r.2 = .ok rowFlow) ∧
      last = compileClosureFallback ctx d.fvarId x rk ac aks ∧
      ∃ inner, checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) last = .ok inner := by
  obtain ⟨rk, ac, aks, last, rest, hKind, hArgs, rowsEq, hRest, lastEq, codeEq⟩ := site_code rhs nonempty compiled
  rw [codeEq, List.append_assoc, List.append_assoc] at emitted
  obtain ⟨chain, after, emitChain, emitAfter, progEq⟩ := split_program emitted
  obtain ⟨dest, restProg, slot, emitRest, rfl⟩ : ∃ dest restProg,
      findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some dest ∧
      instructions source fn labels rest = .ok restProg ∧
      after = .localGet dest :: .localSet dest :: restProg := by
    simp only [List.cons_append, List.nil_append, instructions, instruction, bind, Except.bind, pure, Except.pure]
      at emitAfter
    cases slot : findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId with
    | none => simp [slot, throw, throwThe, MonadExceptOf.throw] at emitAfter
    | some dest =>
      cases final : instructions source fn labels rest with
      | error => simp [slot, final] at emitAfter
      | ok restProg =>
        simp [slot, final] at emitAfter
        exact ⟨dest, restProg, rfl, rfl, emitAfter.symm⟩
  have shaped : ∀ r ∈ siteRows ctx d x raw, ∃ g n k, r.1 = rowTest x g n k := by
    intro r mem; rw [rowsEq] at mem; exact kindRows_test mem
  rw [codeEq, List.append_assoc, List.append_assoc, checkInstructions_append] at valid
  obtain ⟨chainFlow, validChain, valid⟩ := bind_success valid
  obtain ⟨afterFlow, validAfter, flowEq⟩ := bind_success valid
  simp only [pure, Except.pure, Except.ok.injEq] at flowEq
  have simple : ∀ r ∈ siteRows ctx d x raw, ∀ i ∈ r.2, i.hasSimpleFallthrough := by
    intro r mem
    rw [rowsEq] at mem
    obtain ⟨_, _, _, _, _, made⟩ := kindRows_row mem
    refine candidate_simple ?_ made
    rw [(Fir.Wasm.Concrete.SpecHeap.compileArgs_shape hArgs).1]
    intro i mem
    rw [Array.toList_map] at mem
    obtain ⟨arg, _, rfl⟩ := List.mem_map.mp mem
    cases arg with
    | erased => trivial
    | fvar => trivial
    | type _ h => nomatch h
  obtain ⟨validRows, some_, validLast⟩ := rows_checked _ shaped simple _ validChain
  have reach : chainFlow.fallthrough = some [] := by
    by_cases none_ : siteRows ctx d x raw = []
    · rw [none_] at validChain
      refine falls.resolve_left (fun ne => ne none_) _ _ _ _ hKind hArgs ?_
      rw [← lastEq]
      exact validChain
    · exact some_ none_
  rw [reach] at validAfter
  obtain ⟨_, ky, flowRest, _, hFindY, _, hValRest, hBrSub⟩ :=
    checkInstructions_let_rest_kind_labels (P := fun _ => True) (valCode := [.localGet d.fvarId]) nodup (by
      intro s flow ok
      obtain ⟨f1, f2, first, second, rfl⟩ := checkInstructions_cons_ok ok
      rw [symbolicValidatorLocalGet] at first
      split at first
      · cases first
      · cases first
        simp only [Option.map_some, checkInstructions, pure, Except.pure, Except.ok.injEq] at second
        subst f2
        exact ⟨_, rfl, trivial⟩) (by simpa [List.append_assoc] using validAfter)
  refine ⟨rk, ac, aks, last, rest, chain, dest, restProg, ky, flowRest, hKind, hArgs, rowsEq, hRest, emitChain, progEq,
    slot, emitRest, hFindY, hValRest, fun l mem => ?_, fun r mem => ⟨shaped r mem, simple r mem, validRows r mem⟩,
    lastEq, validLast⟩
  rw [← flowEq]
  exact List.mem_append_right _ (hBrSub l mem)

/-! ## The target -/

/-- Entering a function of the program with all its arguments on the stack. -/
theorem enter_callee {mod : Spec.Module} {art : HostedArtifact} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)} {decl : Spec.Decl} {body : Spec.Code}
    (callee : GeneralInternalFuncEntry mod art caches closureCands decl body)
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host} {ls : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {time : Nat} {cs : List ConcreteValue} (count : cs.length = decl.params.size)
    (reached : atTime (returnMachine cache trap art.adapted.wasmModule env) initial time =
      .inr ⟨store, .running { ls with values := (cs.map fun c => physicalOfLane c.toLaneValue).reverse }
        (.call (art.symbolic.imports.size + callee.idx) :: rest), frames⟩) :
    atTime (returnMachine cache trap art.adapted.wasmModule env) initial (time + 1) =
      .inr ⟨store, .running (callee.fWasm.toLocals (cs.map fun c => physicalOfLane c.toLaneValue))
        (callee.calleeProg ++ functionTerminal art.symbolic callee.fnSym),
        .call 1 [] { ls with values := (cs.map fun c => physicalOfLane c.toLaneValue).reverse } rest :: frames⟩ := by
  have imports := adapt_preserves_import_count art.adaptedFromSource
  have index : art.symbolic.imports.size + callee.idx - art.adapted.wasmModule.imports.length = callee.idx := by
    rw [imports]; omega
  have len : (cs.map fun c => physicalOfLane c.toLaneValue).reverse.length = callee.fWasm.numParams := by
    simp [count, callee.numParams]
  have take : ((cs.map fun c => physicalOfLane c.toLaneValue).reverse.take callee.fWasm.numParams).reverse =
      cs.map fun c => physicalOfLane c.toLaneValue := by rw [← len, List.take_length, List.reverse_reverse]
  have drop : (cs.map fun c => physicalOfLane c.toLaneValue).reverse.drop callee.fWasm.numParams = [] := by
    rw [← len, List.drop_length]
  rw [atTime_succ, reached]
  simp only [returnMachine, targetStepWithTerminal, callee.noWasmImport, index, callee.funcAt, take, drop,
    callee.resultsLen, callee.bodyEq]

private theorem same_decl {program : ImpureProgram} (unique : program.NamesUnique) {d d' : Spec.Decl}
    (mem : d ∈ program.decls) (mem' : d' ∈ program.decls) (name : d.name = d'.name) : d = d' := by
  have go : ∀ l : List Spec.Decl, l.Pairwise (fun a b => a.name ≠ b.name) → d ∈ l → d' ∈ l → d = d' := by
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

variable {mod : Spec.Module} {entry : Name} {art : HostedArtifact} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {services : HostServices} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
  {budgetGuard : Prop} {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
  {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}

/-- **Calling a closure with all its arguments.** The step enters the function of the closure, or the
source faults. -/
theorem general_step_exact (checked : Spec.checkModule .bits32 mod = true) (noInit : mod.initOrder = [])
    (unrefined : Unrefined.unrefined mod entry = true)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (fits : ∀ {f ks d}, mod.program.findDecl? f = some d → (f, ks) ∈ tables.shapes →
      ∃ params, declarationParameterKinds? mod.program d = some params ∧ KindsFit ks params)
    (accepts : reuse.Fits tables)
    (targets : ∀ ds, closureCands = some ds → ∀ t ∈ ds, t ∈ mod.program.decls)
    (framed : ∀ {sf wf a rk}, ClosureFrame mod art caches closureCands
      (GeneralFrameStackRel mod art caches closureCands CustomFrame) sf wf a rk → CustomFrame sf wf a rk)
    {base : List Spec.Location} {g : Nat → Spec.Cut .bits32} {lax : Bool}
    (preserved : Spec.Preserved mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) base g true lax)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse)
    {d : LCNF.LetDecl .impure} {tail : Spec.Code} {x : FVarId} {raw : Array Spec.Arg}
    (hBody : st.body = .let d tail) (hVal : d.value = .fvar x raw)
    {loc : Spec.Location} {c : Spec.HeapCell .bits32} {f : Name} {arity : Nat} {fixed : Array (Spec.Value .bits32)}
    (read : st.sc.get x = .ok (.object (.heap loc))) (live : Spec.live st.rt.heap loc = .ok c)
    (shape : c.object = .closure f arity fixed) (size : fixed.size + raw.size = arity)
    (callee : ∀ decl body, mod.program.findDecl? f = some decl → Spec.boxedABI decl = true → decl.value = .code body →
      Nonempty (GeneralInternalFuncEntry mod art caches closureCands decl body))
    (row : ∃ r ∈ siteRows st.ctx d x raw, r.1 = rowTest x f arity fixed.size) : Nonempty (GeneralStepOutcome st) := by
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hComp : compileCode st.ctx (.let d tail) = .ok st.code := by have h := st.compiled; rwa [hBody] at h
  have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
  obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
  obtain ⟨tDecl, g', hTyDecl, _, hChkRest⟩ := check_let_tail_dc' hChk0
  have hProducer : Spec.RC.KeptProducer mod st.sc d true lax := preserved.represented st.n _ hSrcAt
  simp only [Spec.RC.KeptProducer, hVal] at hProducer
  obtain ⟨⟨nonempty, _⟩, hLetKept⟩ := hProducer
  -- the source
  rcases apply_exact hSrcAt hVal read live shape size with ⟨N, later, fault, origin⟩ |
    ⟨ty, args, decl, body, resTy, env, heap, type, mapped, found, isCode, boxed, count, lt, result, bound, transfer,
      at1, at3⟩
  · exact ⟨.sourceFault N st.rt.trace fault rfl origin⟩
  cases Option.some.inj (hTyDecl.symm.trans type)
  have declMem : decl ∈ mod.program.decls := Array.mem_of_find?_eq_some found
  have declName : decl.name = f := by simpa using Array.find?_some found
  subst f
  obtain ⟨entered⟩ := callee decl body found boxed isCode
  have wf : ∃ roots, Spec.HeapWF mod st.rt roots := ⟨_, _, (preserved.owned _ _ at1).heap⟩
  obtain ⟨roots, wf⟩ := wf
  have plain : ∀ p ∈ decl.params, erasedOnlyParameter mod.program decl p = false := by
    obtain ⟨o, own⟩ := wf
    obtain ⟨present, alive⟩ := Spec.live_ok live
    have formed := (own.coherent _ _ present alive).1
    rw [shape] at formed
    obtain ⟨_, _, _, flag, _⟩ := formed
    exact Unrefined.unrefined_param unrefined (Unrefined.applied_entered noInit at1 found boxed flag) found
  -- the code of the site
  obtain ⟨rk, ac, aks, last, rest, chain, dest, restProg, ky, flowRest, hKind, hArgs, rowsEq, hRest, emitChain, progEq,
    slot, emitRest, hFindY, hValRest, hBr, rowOk, _⟩ := site_split hVal nonempty
      (.inl (by obtain ⟨r, mem, _⟩ := row; exact List.ne_nil_of_mem mem)) hComp st.emitted st.validated st.nodup
  have reached := st.targetAt
  rw [progEq, List.append_assoc] at reached
  -- the closure in the target
  obtain ⟨w, inLocals, related⟩ := st.image.reads trivial read
  obtain ⟨index, lookup, physical⟩ := st.image.physical inLocals
  obtain ⟨a, rfl⟩ : ∃ a, w = .word32 a := by cases related; exact ⟨_, rfl⟩
  have tests := match_call st.dispatch st.descriptors st.ready st.idle st.heapRel wf related live shape lt transfer
    accepts
  rcases run_rows tests lookup art.adaptedFromSource resolved physical st.emptyStack _ (fun r mem => (rowOk r mem).1) _ _ _ _ _ emitChain
    reached with ⟨depth, r, labels', rowCode, mem₁, ks, lanes, left, mem, same, emitRow, pending, caps, packed, atRow⟩ |
      ⟨no, _⟩
  case inr => obtain ⟨r, mem, same⟩ := row; exact absurd same (no r mem)
  have memSite := mem
  rw [rowsEq] at mem
  have kindCount := (Fir.Wasm.Concrete.SpecHeap.compileArgs_shape hArgs).2
  obtain ⟨target, known, params, output, name, paramKinds, paramCount, compat, _, _, rowEq⟩ :=
    row_exact mem same (by rw [kindCount]; exact size)
  have inProgram : target ∈ mod.program.decls := by
    unfold Context.closureTargets at known
    cases cands : closureCands with
    | none => simpa [SimStateRel.ctx, cands] using known
    | some ds => exact targets ds cands target (by simpa [SimStateRel.ctx, cands] using known)
  cases same_decl (Spec.checkModule_sound checked).typed.names inProgram declMem name
  change declarationParameterKinds? mod.program decl = some params at paramKinds
  have fit : KindsFit ks params := by
    obtain ⟨params', kinds', fit⟩ := fits found packed
    cases Option.some.inj (kinds'.symm.trans paramKinds)
    exact fit
  -- the row: captures, arguments, call
  rw [rowEq, List.append_assoc] at emitRow
  obtain ⟨loadCode, more, emitLoad, emitMore, rfl⟩ := split_program emitRow
  obtain ⟨argCode, callCode, emitArgs, emitCall, rfl⟩ := split_program emitMore
  have callEq : callCode = [.call (art.symbolic.imports.size + entered.idx), .localSet dest] := by
    simp only [instructions, instruction, entered.callId, slot, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at emitCall
    exact emitCall.symm
  subst callCode
  rw [← projects_count fit, caps.count] at pending
  obtain ⟨mem₂, n₂, time₂, words, done, le, loadedWords, atArgs⟩ :=
    load_captures caps fit lookup art.adaptedFromSource resolved (List.range fixed.size)
      (fun i mem => List.mem_range.mp mem) st.ls mem₁ left _ _ _ physical pending emitLoad atRow
  have objects : ∀ v ∈ args, v.matchesType .tobject = true := by
    have whole : decl.params.extract 0 (fixed ++ args).size = decl.params := by
      rw [← (Spec.RC.bindParams_typed bound).1, Array.extract_size]
    have all := (Spec.RC.boxed_prefix_fields (n := (fixed ++ args).size) boxed (by rw [whole]; exact bound)).2
    exact fun v mem => all v (Array.mem_append.mpr (.inr mem))
  obtain ⟨fields, _, _, fieldCount, loads, values⟩ :=
    closureApplyArgumentWords hArgs (st.image.arguments (fun _ _ => trivial)) mapped objects
  have atCall := (HostedOperands.load_segment hostedAtomic (fun s => s.host.runtime.trace)
    (readReturn (readInstance art init)) (classifyHeapTrap (viewEvents fun e => e) (services.trap tgt))
    (program := argCode) loads (by simpa using emitArgs) (fun _ => rfl) (fun _ => rfl)
    art.adapted.wasmModule hosts.env _
    { st.ls with values := (words.map objectArg).reverse ++ st.ls.values } (fun v => st.image.physical v) _ _).2 _ _ atArgs
  obtain ⟨bs, bsCount, envEq, boundRel⟩ :=
    call_words plain st.kindSound paramKinds paramCount hArgs mapped compat bound loadedWords values
  have wordCount : ((words ++ fields).map ConcreteValue.word32).length = decl.params.size := by
    have := boundRel.1
    simp only [List.size_toArray] at this
    rw [this, bsCount]
  have stackEq : (fields.map fun word => Wasm.Value.i32 (UInt32.ofNat word.value)).reverse ++
      ((words.map objectArg).reverse ++ st.ls.values) =
      (((words ++ fields).map ConcreteValue.word32).map fun c => physicalOfLane c.toLaneValue).reverse := by
    rw [st.emptyStack, List.append_nil, ← List.reverse_append, List.map_append, List.map_append, List.map_map,
      List.map_map]
    rfl
  dsimp only at atCall
  rw [stackEq] at atCall
  have atBody := enter_callee entered (ls := st.ls) wordCount atCall
  -- the function
  have hValidatedMod := adapt_source_valid art.adaptedFromSource
  have fnMem : entered.fnSym ∈ art.symbolic.functions := Array.mem_of_getElem? entered.symAt
  have notVoid : resTy ≠ .void := by
    rintro rfl
    unfold Spec.boxedABI at boxed
    simp [result, ImpureType.isObjectField] at boxed
  obtain ⟨calleeKind, resultsEq, resultSound⟩ :=
    lowerDeclWithClosureCandidates_resultKind_sound_not_void isCode result notVoid entered.lowered
  have unique := checkedModule_declarationParams_nodup checked found
  have calleeImage : Nonempty (LocalImage st.am { env := env, result := some resTy } (fun _ => True) entered.fnSym
      (entered.fWasm.toLocals (((words ++ fields).map ConcreteValue.word32).map fun c =>
        physicalOfLane c.toLaneValue))) := by
    rw [envEq]
    exact callee_entry_locals entered.paramOrder unique bsCount boundRel entered.adaptedFn
  obtain ⟨calleeImage⟩ := calleeImage
  obtain ⟨_, gCallee, _, _, calleeCheck⟩ := (Spec.checkModule_sound checked).typed.declarations decl declMem
  rw [isCode] at calleeCheck
  obtain ⟨calleeFlow, calleeValid⟩ := entered.validated
  have calleeHygiene : ImpureHygiene.BinderNamesUnique
      (env.map Prod.fst ++ [] ++ ImpureHygiene.codeBinders body) := by
    have hygienic := Array.all_eq_true_iff_forall_mem.mp (Spec.checkModule_sound checked).typed.hygiene decl declMem
    have names := ImpureHygiene.declHygienic_binderNamesUnique hygienic
    simp only [ImpureHygiene.declBinders, isCode] at names
    rw [envEq, List.append_nil]
    simpa [List.append_nil] using
      (binderNamesUnique_jmp_step (jcEnv := []) (jcJoins := []) rfl
        (by rw [Array.length_toList]; exact bsCount)
        (by simpa [ImpureHygiene.paramIds] using names)).2
  have compatY : calleeKind.leanCompatible ky = true := by
    obtain ⟨_, simpleRow, rowFlow, validRow⟩ := rowOk r memSite
    rw [rowEq] at validRow simpleRow
    obtain ⟨ky', slotKind, ok⟩ := row_result (fun i mem => simpleRow i (List.mem_append_left _ mem))
      (fnCheckContextWithLabels_callSignature?_decl hValidatedMod entered.noImport fnMem entered.nameEq)
      (by simpa [Function.signature] using resultsEq) validRow
    rw [fnCheckContextWithLabels_localKind?_eq st.nodup] at slotKind
    cases Option.some.inj (slotKind.symm.trans hFindY)
    exact ok
  have callerImage : LocalImage st.am st.sc (fun _ => True) st.fn
      { st.ls with values :=
        (((words ++ fields).map ConcreteValue.word32).map fun c => physicalOfLane c.toLaneValue).reverse } :=
    { locals := st.image.locals, shape := st.image.shape, reads := st.image.reads, physical := st.image.physical }
  obtain ⟨cursor, heapRel, _⟩ := id done
  have noneLeft := done.idle
  subst n₂
  refine ⟨.next
    { n := st.n + 3
      time := time₂ + ac.toArray.size + 1
      decl := decl, declBody := body, fn := entered.fnSym
      labels := [], joinsCtx := [], checkLabels := [], curFlow := calleeFlow
      sc := { env := env, result := some resTy }, body := body
      sFrames := .bind st.sc d.fvarId tDecl tail :: st.sFrames, rt := { st.rt with heap := heap }
      am := st.am, store := inApplication st.store mem₂ ⟨a, decl.name, arity, ks, lanes⟩ 0, ls := _
      code := entered.fnSym.body, prog := entered.calleeProg
      outer := functionTerminal art.symbolic entered.fnSym
      curLabels := []
      restWasm := _
      resTy := resTy, retKind := calleeKind
      declMem := declMem, declCode := isCode
      lowered := entered.lowered, results := fun _ => resultsEq
      bodySub := .refl body
      checkCode := ⟨gCallee, calleeCheck⟩
      declTy := result, resEq := rfl, retSound := resultSound
      compiled := entered.compiled, emitted := entered.emitted
      validated := calleeValid, nodup := validateFunction_localsNodup hValidatedMod fnMem
      image := calleeImage, emptyStack := rfl
      kindSound := lowerDeclWithClosureCandidates_param_kindSound unique isCode entered.lowered plain bound
      hygiene := calleeHygiene, labelStack := .nil
      stackRel := .custom (framed (.exact depth ⟨{
        decl := st.decl, body := st.declBody, fn := st.fn, labels := st.labels, joinsCtx := st.joinsCtx
        checkLabels := st.checkLabels, flow := flowRest, resTy := st.resTy, code := rest, prog := restProg
        outer := st.outer, ky := ky
        mem := st.declMem, isCode := st.declCode, lowered := st.lowered, results := st.results
        tailSub := .letTail (hBody ▸ st.bodySub), check := ⟨g', hChkRest⟩
        declTy := st.declTy, resEq := st.resEq, kept := hLetKept tDecl hTyDecl
        compiled := hRest, emitted := emitRest, restEq := rfl
        validated := hValRest, slot := slot, slotKind := hFindY, compat := compatY, nodup := st.nodup
        retSound := st.retSound, image := callerImage, kindSound := st.kindSound, hygiene := hHyg
        labelStack := st.labelStack.weakenFlow hBr }⟩ (.refl _) st.stackRel))
      sourceAt := at3
      traceRel := st.traceRel, worldEq := st.worldEq
      hiddenWorld := st.hiddenWorld
      cachesRel := st.cachesRel.frame (.refl _) ⟨rfl, rfl, rfl⟩, cacheLayout := st.cacheLayout
      genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans (transferred_keeps live transfer) hP)
      amExt := st.amExt, heapRel := heapRel
      descriptors := st.descriptors, idle := rfl, dispatch := st.dispatch
      ready := rfl
      chargeKeep := fun hG {extra} b => by
        have before := st.chargeKeep hG b
        unfold WithinReserve at before ⊢
        change mem₂.heapCursor ≤ heapBase + heapBytes heap + (traceBytes st.rt.trace + extra)
        rw [cursor, transfer_charge live transfer]
        exact before
      targetAt := atBody }
    (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩

end FirTalos.HostedSteps

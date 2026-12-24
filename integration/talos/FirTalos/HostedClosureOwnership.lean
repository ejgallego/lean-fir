import Fir.LeanIR.Spec.OwnershipCheck

/-!
# Ownership of a returned partial application

The PAP step installs a closure whose fields are exactly the captured
arguments.  This file connects the source ownership invariant to that
allocation and to the following top-level return.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR
open Fir.LeanIR.Spec

private theorem roots_add_shares {a : WordSize} (roots : Roots) (value : Value a) :
    (roots.add value false).shares = pay roots.shares value := by
  funext loc
  cases found : value.loc? with
  | none => simp [Roots.add, Roots.shares, pay, found]
  | some child =>
      by_cases same : child = loc
      · subst loc
        simp [Roots.add, Roots.shares, pay, found]
      · simp [Roots.add, Roots.shares, pay, found, same]

private theorem give_cons_add {a : WordSize} (roots : Roots) (value : Value a)
    (values : List (Value a)) :
    give (roots.add value false).shares values = give roots.shares (value :: values) := by
  rw [roots_add_shares]
  funext loc
  cases found : value.loc? with
  | none => simp [give, hits, pay, found]
  | some child =>
      simp [give, hits, pay, found, List.countP_cons, beq_iff_eq]
      omega

private theorem rootsFoldShares_of_unborrowed
    {a : WordSize} {params : List Param} {values : List (Value a)}
    {roots : Roots}
    (size : params.length = values.length)
    (unborrowed : ∀ p ∈ params, p.borrow = false) :
    ((params.zip values).foldl
        (fun acc pair => acc.add pair.2 pair.1.borrow) roots).shares =
      give roots.shares values := by
  induction params generalizing values roots with
  | nil =>
      cases values with
      | nil => rfl
      | cons value values => simp at size
  | cons param params ih =>
      cases values with
      | nil => simp at size
      | cons value values =>
          have headBorrow : param.borrow = false := unborrowed param (by simp)
          have restSize : params.length = values.length := by simp at size; omega
          have restUnborrowed : ∀ p ∈ params, p.borrow = false := by
            intro p mem
            exact unborrowed p (by simp [mem])
          simp only [List.zip_cons_cons, List.foldl_cons, headBorrow]
          have tail := ih restSize restUnborrowed (roots := roots.add value false)
          calc
            _ = give (roots.add value false).shares values := tail
            _ = give roots.shares (value :: values) :=
              give_cons_add roots value values

/-- Lexical bindings for declaration parameters whose ownership mode is
nonborrowed. -/
def ownedParameterLocals {a : WordSize} : List Param → List (Value a) → Locals a
  | [], _ => []
  | _ :: _, [] => []
  | param :: params, value :: values =>
      ⟨param.fvarId, value, .own⟩ :: ownedParameterLocals params values

private theorem ownedBindingShares {a : WordSize} {x : FVarId}
    (value : Value a) (rest : Locals a) (base : List Location) :
    (locals (⟨x, value, .own⟩ :: rest) base).shares =
      pay (locals rest base).shares value := by
  funext loc
  cases found : value.loc? with
  | none => simp [locals, Roots.shares, pay, found]
  | some child =>
      by_cases same : child = loc
      · subst loc
        simp [locals, Roots.shares, pay, found]
      · simp [locals, Roots.shares, pay, found, same]

/-- If declaration parameters are not borrowed, their entry bindings retain
exactly the pointer shares counted by the declaration argument array. -/
theorem owned_parameter_locals_shares
    {a : WordSize} {params : List Param} {values : List (Value a)}
    {base : List Location}
    (size : params.length = values.length)
    (_unborrowed : ∀ p ∈ params, p.borrow = false) :
    (locals (ownedParameterLocals params values) base).shares =
      give (fun i => base.count i) values := by
  induction params generalizing values with
  | nil =>
      cases values with
      | nil => rfl
      | cons value values => simp at size
  | cons param params ih =>
      cases values with
      | nil => simp at size
      | cons value values =>
          have restSize : params.length = values.length := by simp at size; omega
          change (locals (⟨param.fvarId, value, .own⟩ ::
            ownedParameterLocals params values) base).shares =
              give (fun i => base.count i) (value :: values)
          rw [ownedBindingShares, ih restSize (by
            intro p mem
            exact _unborrowed p (by simp [mem]))]
          exact (give_cons (r := fun i => base.count i) value values).symm

/-- Entry arguments for a declaration with no borrowed parameters contribute
exactly one owned root per pointer-valued argument. -/
theorem start_roots_shares_of_unborrowed
    {mod : Spec.Module} {entry : Name} {decl : Decl}
    {args : Array (Value .bits32)} {rt : Runtime .bits32}
    {base : List Location}
    (found : mod.program.findDecl? entry = some decl)
    (unborrowed : ∀ p ∈ decl.params.toList, p.borrow = false)
    (size : decl.params.size = args.size) :
    (State.roots (Spec.start mod entry args rt) mod
      (Spec.locals (a := .bits32) [] base)).shares =
      give (fun i => base.count i) args.toList := by
  simp only [Spec.start, State.roots, savedRoots, Spec.locals,
    Roots.arguments, found, ← Array.foldl_toList, Array.toList_zip]
  exact rootsFoldShares_of_unborrowed (by simpa using size) unborrowed

/-- The premises checked while evaluating a PAP establish the closure's
object invariant directly from the declaration signature. -/
theorem pap_objectWF_of_signature
    {mod : Spec.Module} {f : Name} {decl : Decl} {arity : Nat}
    {captured : Array (Value .bits32)}
    (found : mod.program.findDecl? f = some decl)
    (boxed : Spec.boxedABI decl = true)
    (metadata : (mod.metaOf f).boxedABI = true)
    (arityEq : arity = decl.params.size)
    (under : captured.size < arity)
    (bound : ∃ env,
      Spec.bindParams [] (decl.params.extract 0 captured.size) captured = .ok env) :
    Spec.ObjectWF mod (.closure f arity captured) := by
  exact ⟨decl, found, boxed, metadata, arityEq, under, bound⟩

/-- Allocation transfers the captured values' shares into the new closure
and a top-level owned return transfers the closure share to the result root. -/
theorem pap_allocation_return_owned
    {mod : Spec.Module} {state : State .bits32} {base : List Location}
    {f : Name} {arity : Nat} {captured : Array (Value .bits32)}
    (initial : Owned mod state [] noSlots base)
    (captureShares :
      (state.roots mod (Spec.locals (a := .bits32) [] base)).shares =
        give (fun i => base.count i) captured.toList)
    (wellFormed : ObjectWF mod (.closure f arity captured)) :
    Owned mod
      ⟨.ret (Spec.alloc state.rt.heap (.closure f arity captured)).2 .owned, [],
        {state.rt with heap := (Spec.alloc state.rt.heap (.closure f arity captured)).1}⟩
      [] noSlots base := by
  let baseShares : Shares := fun i => base.count i
  let object : HeapObject .bits32 := .closure f arity captured
  let allocated := Spec.alloc state.rt.heap object
  have ownedMode : (ResultMode.owned == ResultMode.borrowed) = false := rfl
  have fields : object.fields.toList = captured.toList := by
    simp [object, HeapObject.fields]
  have paidBefore : Maintained mod state.rt.heap noSlots (give baseShares object.fields.toList) := by
    rw [fields, ← captureShares]
    exact initial.heap.maintained
  have fresh : Closed noSlots state.rt.heap.size := by
    intro i
    rfl
  have paidAfter : Maintained mod allocated.1 noSlots (pay baseShares allocated.2) := by
    dsimp only [allocated, object]
    simpa [Spec.alloc] using
      (Maintained.alloc (r := baseShares) (obj := .closure f arity captured)
        paidBefore wellFormed fresh)
  have roots :
      (State.roots
        ⟨.ret allocated.2 .owned, [], {state.rt with heap := allocated.1}⟩
        mod (Spec.locals (a := .bits32) [] base)).shares = pay baseShares allocated.2 := by
    funext i
    simp [State.roots, savedRoots, Spec.locals, Roots.shares, Roots.add,
      allocated, baseShares, Spec.alloc, pay, Value.loc?, ownedMode,
      List.count_cons, beq_iff_eq]
  have permissions :
      Permissions allocated.1 noSlots
        (State.roots
          ⟨.ret allocated.2 .owned, [], {state.rt with heap := allocated.1}⟩
          mod (Spec.locals (a := .bits32) [] base)) := by
    constructor
    · intro i mem
      have noBorrow :
          (State.roots
            ⟨.ret allocated.2 .owned, [], {state.rt with heap := allocated.1}⟩
            mod (Spec.locals (a := .bits32) [] base)).borrowed = [] := by
        simp only [State.roots, savedRoots, Spec.locals, Roots.add, allocated,
          Spec.alloc, Value.loc?]
        rw [ownedMode]
        simp
      rw [noBorrow] at mem
      simp at mem
    · intro i j opened
      simp [noSlots] at opened
  have globals : Globals {state.rt with heap := allocated.1} :=
    Globals.move initial.heap.global rfl (fun _ permanent => permanent.push)
  have outputPaid :
      Maintained mod allocated.1 noSlots
        (State.roots
          ⟨.ret allocated.2 .owned, [], {state.rt with heap := allocated.1}⟩
          mod (Spec.locals (a := .bits32) [] base)).shares := by
    rw [roots]
    exact paidAfter
  have output :
      Ownership mod {state.rt with heap := allocated.1}
        (State.roots
          ⟨.ret allocated.2 .owned, [], {state.rt with heap := allocated.1}⟩
          mod (Spec.locals (a := .bits32) [] base)) noSlots := by
    exact outputPaid.ownership permissions globals
  exact ⟨by simp [Aligned, bindings], output⟩

end FirTalos.HostedSteps

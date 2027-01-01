module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedBackend
public import Fir.Compiler.WideCheck
import all FirTalos.HostedBackend

/-!
# Erased values on a checked source path

For a reached state, the checker supplies the representation facts erased
by the operational binding guards. In particular, a successful jump to an
erased parameter cannot turn a tagged word into the erased sentinel.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract

open private list_mapM_getElem? from FirTalos.HostedBackend

theorem checked_representation
    {m : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {n : Nat} {s : Spec.State .bits32}
    (accepted : Accepted m entry)
    (args : EntryArgs m entry input.args input.base)
    (owned : Owned m (Spec.start m entry input.args input.rt) [] noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible m oracle)
    (atSource : Spec.atTime m (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start m entry input.args input.rt) n = .inr s) :
    RC.Represented m s true := by
  obtain ⟨_, _, _, preserved, _⟩ :=
    wide_preservation accepted.1 args owned admissible (Spec.stickyRcPolicy .bits32)
  exact preserved.represented n s atSource

private theorem inputs_erased_position {ps : List Spec.Param}
    {vs : List (Spec.Value .bits32)} {i : Nat} {p : Spec.Param} {v : Spec.Value .bits32}
    (inputs : RC.Inputs ps vs)
    (pAt : ps[i]? = some p) (vAt : vs[i]? = some v)
    (erased : ImpureType.ofExpr? p.type = some .erased) : v = .erased := by
  induction i generalizing ps vs with
  | zero =>
      cases inputs with
      | @cons p' v' t ps' vs' pTy typed rest =>
          have hp : p' = p := by simpa using pAt
          have hv : v' = v := by simpa using vAt
          subst p
          subst v
          rw [pTy] at erased
          cases erased
          exact typed.erased_eq (.inl rfl)
      | nil => simp at pAt
  | succ i ih =>
      cases inputs with
      | cons pTy typed rest =>
          simp at pAt vAt
          exact ih rest pAt vAt
      | nil => simp at pAt

/-- Input checks and the actual `Scope.arg` traversal agree positionally.
An erased-typed join parameter therefore receives exactly the sentinel. -/
theorem inputs_erased_argument {ps : Array Spec.Param} {args : Array Spec.Arg}
    {vs : Array (Spec.Value .bits32)}
    {sc : Spec.Scope .bits32} {i : Nat} {p : Spec.Param} {arg : Spec.Arg}
    (inputs : RC.Inputs ps.toList vs.toList)
    (mapped : args.mapM sc.arg = .ok vs)
    (pAt : ps[i]? = some p) (argAt : args[i]? = some arg)
    (erased : ImpureType.ofExpr? p.type = some .erased) :
    sc.arg arg = .ok .erased := by
  rw [Array.mapM_eq_mapM_toList] at mapped
  cases hMap : args.toList.mapM sc.arg with
  | error err =>
      rw [hMap] at mapped
      change Except.error err = Except.ok vs at mapped
      cases mapped
  | ok values =>
    rw [hMap] at mapped
    have valuesToArray : values.toArray = vs := by
      change Except.ok values.toArray = Except.ok vs at mapped
      exact Except.ok.inj mapped
    obtain ⟨v, vAtList, runArg⟩ := list_mapM_getElem? hMap (by simpa using argAt)
    have pAtList : ps.toList[i]? = some p := by simpa using pAt
    have vAtArray : vs[i]? = some v := by
      rw [← valuesToArray]
      simpa using vAtList
    have vErased := inputs_erased_position inputs pAtList (by simpa using vAtArray) erased
    subst v
    exact runArg

private theorem passed_erased_position {ts : List RC.Expected}
    {vs : List (Spec.Value .bits32)} {used : List Location} {i : Nat}
    {b : Bool} {v : Spec.Value .bits32}
    (passed : RC.Passed ts vs used)
    (pAt : ts[i]? = some (some .erased, b)) (vAt : vs[i]? = some v) :
    v = .erased := by
  induction i generalizing ts vs used with
  | zero =>
      cases passed with
      | nil => simp at pAt
      | cons typed rest =>
          simp at pAt vAt
          obtain ⟨rfl, rfl⟩ := pAt
          subst v
          exact typed.erased_eq (.inl rfl)
  | succ i ih =>
      cases passed with
      | nil => simp at pAt
      | cons typed rest =>
          simp at pAt vAt
          exact ih rest pAt vAt

/-- Neither ownership policy relaxes an erased parameter. In a reached
named call the actual value must already be the erased sentinel, even if
other parameters still need a runtime representation check. -/
theorem named_erased_argument {m : Spec.Module} {sc : Spec.Scope .bits32}
    {callee : Name} {decl : Spec.Decl} {args : Array Spec.Arg}
    {i : Nat} {p : Spec.Param} {arg : Spec.Arg}
    (named : RC.NamedArguments m sc callee args)
    (found : m.program.findDecl? callee = some decl)
    (pAt : decl.params[i]? = some p) (argAt : args[i]? = some arg)
    (erased : ImpureType.ofExpr? p.type = some .erased) :
    sc.arg arg = .ok .erased := by
  obtain ⟨d, vs, used, tier, find, mapped, passed⟩ := named
  rw [found] at find
  cases find
  have expectedAt : (RC.callSignature tier decl.params.toList)[i]? =
      some (some .erased, p.borrow) := by
    have sentinel : RC.expected tier .erased = .erased := by cases tier <;> rfl
    simp [RC.callSignature, List.getElem?_map, pAt, erased, sentinel]
  rw [Array.mapM_eq_mapM_toList] at mapped
  cases hMap : args.toList.mapM sc.arg with
  | error err =>
      rw [hMap] at mapped
      change Except.error err = Except.ok vs at mapped
      cases mapped
  | ok values =>
      rw [hMap] at mapped
      change Except.ok values.toArray = Except.ok vs at mapped
      cases mapped
      obtain ⟨v, vAt, runArg⟩ := list_mapM_getElem? hMap (by simpa using argAt)
      have vErased := passed_erased_position passed expectedAt (v := v) (by simpa using vAt)
      subst v
      exact runArg

end FirTalos.HostedSteps

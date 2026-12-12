import FirBlueprint.Targets.UnifiedGuardedPreservation

/-! Executable diagnostics for the source guards, independent of
allocation totals and of the source handler's success. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open private liveArrayData? liveArrayData?_iff naturalValue? naturalValue?_iff
  from FirBlueprint.Targets.UnifiedExternalMeter
open private checkUnbox checkUnbox_iff from FirBlueprint.Targets.UnifiedDirectMeter

namespace FirBlueprint.Targets.UnifiedFragment.Diagnostic

/-- An operation and the source data witnessing the failed guard. -/
inductive Failure where
  | unbox (operand : FVarId) (type : Expr)
  | increment (location : Location) (count amount : Nat)
  | pushOwnership (location : Location) (persistent : Bool) (count : Nat)
  | pushCapacity (location : Location) (size capacity : Nat)
  | getRetain (location : Location) (count : Nat)
  deriving Repr

private def overflow? (s : RuntimeState) (value : Value) (amount : Nat) :
    Option (Location × Nat) := do
  let .object (.heap l) := value | none
  let c ← findCell? s.heap l
  if c.rc + amount < UInt32.size then none else some (l, c.rc)

private theorem overflow?_iff {s : RuntimeState} {value : Value} {amount : Nat} :
    overflow? s value amount = none ↔
      ∀ l c, value = .object (.heap l) → findCell? s.heap l = some c →
        c.rc + amount < UInt32.size := by
  cases value <;> simp [overflow?]
  case object ref =>
    cases ref with
    | tagged => simp
    | heap l =>
      cases findCell? s.heap l with
      | none => simp
      | some c => simp

private def arrayFailure? (s : RuntimeState) (name : Name) (args : Array Value) : Option Failure :=
  match name, args.toList with
  | ``Array.push, [.erased, .object (.heap l), _] => do
    let (c, data, cap) ← liveArrayData? s l
    if c.persistent || c.rc != 1 then some (.pushOwnership l c.persistent c.rc)
    else if data.size < cap then none else some (.pushCapacity l data.size cap)
  | ``Array.get!Internal, [.erased, fallback, .object (.heap l), value] => do
    let (_, data, _) ← liveArrayData? s l
    let i ← naturalValue? s name value
    let (addr, count) ← overflow? s (data[i]?.getD fallback) 1
    return .getRetain addr count
  | _, _ => none

private theorem arrayFailure?_iff {s name args} :
    arrayFailure? s name args = none ↔ ArrayRoom s name args := by
  constructor
  · intro pass
    constructor
    · intro l c elems cap item eq shape live
      subst name args
      simp only [arrayFailure?, liveArrayData?_iff.mpr live,
        Bind.bind, Option.bind] at pass
      split at pass
      · contradiction
      · rename_i ownership
        simp at ownership
        split at pass
        · exact ⟨ownership.1, ownership.2, by assumption⟩
        · contradiction
    · intro l c elems cap fallback value i addr cell eq shape live nat selected found
      subst name args
      have index := (naturalValue?_iff (name := ``Array.get!Internal)).mpr nat
      simp [arrayFailure?, liveArrayData?_iff.mpr live, index, selected, overflow?, found] at pass
      exact pass
  · intro room
    unfold arrayFailure?
    split
    · rename_i l item argsEq
      cases read : liveArrayData? s l with
      | none => rfl
      | some triple =>
        obtain ⟨c, data, cap⟩ := triple
        have shape : args = #[.erased, .object (.heap l), item] := by
          simpa using congrArg List.toArray argsEq
        obtain ⟨ordinary, unique, spare⟩ := room.push rfl shape (liveArrayData?_iff.mp read)
        simp [ordinary, unique, spare]
    · rename_i fallback l value argsEq
      cases read : liveArrayData? s l with
      | none => rfl
      | some triple =>
        obtain ⟨c, data, cap⟩ := triple
        cases index : naturalValue? s ``Array.get!Internal value with
        | none => rfl
        | some i =>
          have shape : args = #[.erased, fallback, .object (.heap l), value] := by
            simpa using congrArg List.toArray argsEq
          have fits : overflow? s (data[i]?.getD fallback) 1 = none :=
            overflow?_iff.mpr (fun _ _ => room.get rfl shape (liveArrayData?_iff.mp read)
              (naturalValue?_iff.mp index))
          simp [fits]
    · rfl

private def bindingFailure? (s : MachineState) (decl : LCNF.LetDecl .impure) : Option Failure :=
  match decl.value with
  | .unbox id => do
    let value ← lookup s.env id
    if checkUnbox s.runtime decl.type value then none else some (.unbox id decl.type)
  | .fap name args => do
    let target ← s.program.findDecl? name
    let .extern _ := target.value | none
    let values ← (evalArgs s.env args).toOption
    arrayFailure? s.runtime name values
  | _ => none

private theorem bindingFailure?_iff {s decl} :
    bindingFailure? s decl = none ↔ LetGuard s decl := by
  unfold bindingFailure? LetGuard
  cases decl.value <;> try exact iff_of_true rfl trivial
  case unbox id _ =>
    cases h : lookup s.env id <;> simp [h, ← checkUnbox_iff]
  case fap name args _ =>
    dsimp only
    cases found : s.program.findDecl? name with
    | none => simp
    | some target =>
      cases code : target.value with
      | code => simp [code]
      | extern =>
        cases values : evalArgs s.env args <;>
          simp [code, Except.toOption, arrayFailure?_iff]

/-- Report a source guard failure. Ill-formed calls left to the
interpreter are not in themselves guard failures. -/
def failure? (s : MachineState) : Option Failure :=
  match s.control with
  | .code (.let decl _) => bindingFailure? s decl
  | .code (.inc id amount _ _ _) => do
    let object ← lookup s.env id
    let (l, count) ← overflow? s.runtime object amount
    return .increment l count amount
  | _ => none

theorem failure?_iff {s : MachineState} :
    failure? s = none ↔ StepGuard s := by
  unfold failure? StepGuard
  cases s.control <;> try exact iff_of_true rfl trivial
  rename_i code
  cases code <;> try exact iff_of_true rfl trivial
  case «let» => exact bindingFailure?_iff
  case inc id amount _ _ _ _ =>
    dsimp only
    cases found : lookup s.env id with
    | none => simp
    | some v =>
      simp only [Option.some.injEq, Bind.bind, Option.bind]
      cases test : overflow? s.runtime v amount with
      | none => exact iff_of_true rfl (overflow?_iff.mp test)
      | some p =>
        have bad := mt (overflow?_iff (s := s.runtime) (value := v) (amount := amount)).mpr
          (by simp [test])
        exact iff_of_false (by intro h; cases h) bad

/-- An external binding together with the actual evaluated arguments.
The operands come from the saved source environment. -/
def ExternalAt (s : MachineState) (name : Name) (values : Array Value) : Prop :=
  ∃ decl tail args target data,
    s.control = .code (.let decl tail) ∧ decl.value = .fap name args ∧
    s.program.findDecl? name = some target ∧ target.value = .extern data ∧
    evalArgs s.env args = .ok values

/-- Independent evidence for each possible report. When a push
has both problems, the ownership check comes first. -/
inductive Violation (s : MachineState) : Failure → Prop where
  | unbox {id : FVarId} {decl : LCNF.LetDecl .impure} {kind : BoxedScalarKind}
      (control : s.control = .code (.let decl tail))
      (unbox : decl.value = .unbox id) (look : lookup s.env id = some object)
      (type : decl.type = kind.semanticType)
      (bad : ¬ SourceUnboxKindCompatible s.runtime kind object) :
      Violation s (.unbox id decl.type)
  | increment {id : FVarId} (control : s.control = .code (.inc id amount check persist tail))
      (look : lookup s.env id = some (.object (.heap l)))
      (found : findCell? s.runtime.heap l = some c)
      (tooBig : UInt32.size ≤ c.rc + amount) :
      Violation s (.increment l c.rc amount)
  | pushOwnership (call : ExternalAt s ``Array.push #[.erased, .object (.heap l), item])
      (live : LiveArray s.runtime l c data cap)
      (bad : c.persistent = true ∨ c.rc ≠ 1) :
      Violation s (.pushOwnership l c.persistent c.rc)
  | pushCapacity (call : ExternalAt s ``Array.push #[.erased, .object (.heap l), item])
      (live : LiveArray s.runtime l c data cap) (ordinary : c.persistent = false)
      (unique : c.rc = 1) (full : data.size = cap) :
      Violation s (.pushCapacity l data.size cap)
  | getRetain (call : ExternalAt s ``Array.get!Internal #[.erased, fallback, .object (.heap l), value])
      (live : LiveArray s.runtime l c data cap) (index : NatArgument s.runtime value i)
      (selected : data[i]?.getD fallback = .object (.heap addr))
      (found : findCell? s.runtime.heap addr = some cell)
      (tooBig : UInt32.size ≤ cell.rc + 1) :
      Violation s (.getRetain addr cell.rc)

variable {s : MachineState} {why : Failure}

private theorem ExternalAt.report {name args} (call : ExternalAt s name args) :
    failure? s = arrayFailure? s.runtime name args := by
  obtain ⟨decl, tail, exprs, target, data, ctrl, val, found, external, eval⟩ := call
  simp [failure?, ctrl, bindingFailure?, val, found, external, eval, Except.toOption]

theorem Violation.report (h : Violation s why) : failure? s = some why := by
  cases h with
  | unbox ctrl val look type bad =>
    have fail : checkUnbox _ _ _ = false := Bool.eq_false_iff.mpr fun ok =>
      bad (checkUnbox_iff.mp ok _ type)
    simp [failure?, ctrl, bindingFailure?, val, look, fail]
  | increment ctrl look found tooBig =>
    simp [failure?, ctrl, look, overflow?, found, Nat.not_lt_of_le tooBig]
  | pushOwnership call live bad =>
    rw [call.report]
    rcases bad with pers | shared
    · simp [arrayFailure?, liveArrayData?_iff.mpr live, pers]
    · simp [arrayFailure?, liveArrayData?_iff.mpr live, shared]
  | pushCapacity call live ordinary unique full =>
    rw [call.report]
    simp [arrayFailure?, liveArrayData?_iff.mpr live, ordinary, unique, full]
  | getRetain call live index selected found tooBig =>
    rw [call.report]
    have decode := (naturalValue?_iff (name := ``Array.get!Internal)).mpr index
    simp [arrayFailure?, liveArrayData?_iff.mpr live, decode, selected, overflow?, found,
      Nat.not_lt_of_le tooBig]

theorem violation_of_bad (bad : ¬ StepGuard s) : ∃ why, Violation s why := by
  unfold StepGuard at bad
  cases ctrl : s.control <;> rw [ctrl] at bad <;> try exact False.elim (bad trivial)
  rename_i code
  cases code <;> try exact False.elim (bad trivial)
  case inc =>
    dsimp only at bad
    push Not at bad
    obtain ⟨l, c, look, found, tooBig⟩ := bad
    exact ⟨_, .increment ctrl look found tooBig⟩
  case «let» decl tail =>
    change ¬ LetGuard s decl at bad
    unfold LetGuard at bad
    cases val : decl.value <;> rw [val] at bad <;> try exact False.elim (bad trivial)
    case unbox =>
      dsimp only at bad
      push Not at bad
      obtain ⟨object, look, kind, type, wrong⟩ := bad
      exact ⟨_, .unbox ctrl val look type wrong⟩
    case fap name args _ =>
      dsimp only at bad
      push Not at bad
      obtain ⟨target, data, values, found, external, eval, lack⟩ := bad
      by_cases push : ∀ {l c elems cap item}, name = ``Array.push →
          values = #[.erased, .object (.heap l), item] → LiveArray s.runtime l c elems cap →
          c.persistent = false ∧ c.rc = 1 ∧ elems.size < cap
      · apply Classical.byContradiction
        intro no
        apply lack
        refine ⟨push, ?_⟩
        intro l c elems cap fallback value i addr cell eq shape live index selected hit
        by_contra tooBig
        subst values
        rw [eq] at val found
        exact no ⟨_, .getRetain ⟨_, _, _, _, _, ctrl, val, found, external, eval⟩
          live index selected hit (Nat.le_of_not_gt tooBig)⟩
      · push Not at push
        obtain ⟨l, c, elems, cap, item, eq, shape, live, violated⟩ := push
        subst values
        rw [eq] at val found
        have call : ExternalAt s ``Array.push #[.erased, .object (.heap l), item] :=
          ⟨_, _, _, _, _, ctrl, val, found, external, eval⟩
        by_cases ordinary : c.persistent = false
        · by_cases unique : c.rc = 1
          · exact ⟨_, .pushCapacity call live ordinary unique
              (Nat.le_antisymm live.sizeFits (violated ordinary unique))⟩
          · exact ⟨_, .pushOwnership call live (.inr unique)⟩
        · exact ⟨_, .pushOwnership call live (.inl (by simpa using ordinary))⟩

theorem report_iff : failure? s = some why ↔ Violation s why := by
  refine ⟨fun hit => ?_, Violation.report⟩
  have bad : ¬ StepGuard s := fun good => by cases hit.symm.trans (failure?_iff.mpr good)
  obtain ⟨other, violation⟩ := violation_of_bad bad
  cases Option.some.inj (hit.symm.trans violation.report)
  exact violation

end FirBlueprint.Targets.UnifiedFragment.Diagnostic

import FirBlueprint.Targets.UnifiedRunSafety

/-! Executable checks for local allocation, unboxing and reference counts. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)
open private sameParamType eq_of_sameParamType from FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

private def boxedPayload? : Value → Option BoxedScalar
  | .scalar (.uint8 x) => some (.uint8 x)
  | .scalar (.uint16 x) => some (.uint16 x)
  | .scalar (.uint32 x) => some (.uint32 x)
  | .scalar (.uint64 x) => some (.uint64 x)
  | .scalar (.float32Bits x) => some (.float32 x)
  | .scalar (.float64Bits x) => some (.float x)
  | .usize x => some (.usize x)
  | _ => none

private theorem boxedPayload?_iff {value : Value} {scalar : BoxedScalar} :
    boxedPayload? value = some scalar ↔ value = scalar.semanticValue := by
  constructor
  · intro eq
    cases value <;> try contradiction
    case scalar x => cases x <;> cases eq <;> rfl
    case usize => cases eq; rfl
  · rintro rfl
    cases scalar <;> rfl

private def compatible (runtime : RuntimeState) (kind : BoxedScalarKind) : Value → Bool
  | .object (.tagged _) => true
  | .object (.heap loc) =>
    match findCell? runtime.heap loc with
    | some cell =>
      match cell.object with
      | .boxed _ value => cell.live && (boxedPayload? value).any (fun scalar => decide (scalar.kind = kind))
      | _ => false
    | none => false
  | _ => false

private theorem compatible_iff {runtime : RuntimeState} {kind : BoxedScalarKind} {value : Value} :
    compatible runtime kind value ↔ SourceUnboxKindCompatible runtime kind value := by
  constructor
  · intro ok
    cases value <;> try contradiction
    case object ref =>
      cases ref with
      | tagged => exact .tagged
      | heap loc =>
        cases found : findCell? runtime.heap loc with
        | none => simp [compatible, found] at ok
        | some cell =>
          cases object : cell.object <;> simp [compatible, found, object] at ok
          rename_i type v
          cases decoded : boxedPayload? v with
          | none => simp [decoded] at ok
          | some scalar =>
            simp [decoded] at ok
            exact .heap type scalar found ok.1 (by rwa [← boxedPayload?_iff.mp decoded]) ok.2
  · intro h
    cases h with
    | tagged => rfl
    | heap type scalar found live object kindEq =>
      simp [compatible, found, object, live, boxedPayload?_iff.mpr (rfl : scalar.semanticValue = _), kindEq]

private def scalarKinds : List BoxedScalarKind :=
  [.uint8, .uint16, .uint32, .uint64, .usize, .float32, .float]

private def checkUnbox (runtime : RuntimeState) (type : Expr) (value : Value) : Bool :=
  scalarKinds.all fun kind =>
    !(sameParamType type kind.semanticType) || compatible runtime kind value

private theorem checkUnbox_iff {runtime : RuntimeState} {type : Expr} {value : Value} :
    checkUnbox runtime type value ↔
      ∀ kind : BoxedScalarKind, type = kind.semanticType → SourceUnboxKindCompatible runtime kind value := by
  rw [checkUnbox, List.all_eq_true]
  constructor
  · intro ok kind eq
    have mem : kind ∈ scalarKinds := by cases kind <;> simp [scalarKinds]
    have same : sameParamType type kind.semanticType = true := by
      subst type
      cases kind <;> rfl
    simpa [same, compatible_iff] using ok kind mem
  · intro ok kind _
    cases same : sameParamType type kind.semanticType with
    | false => rfl
    | true => simpa [compatible_iff] using ok kind (eq_of_sameParamType same)

def directCharge? (s : MachineState) (decl : LCNF.LetDecl .impure) : Option Nat :=
  match decl.value with
  | .lit _ => some (directLetAllocationCost decl)
  | .ctor info _ => some (constructorAllocationBytes info)
  | .box .. =>
    match evalLetValue s decl with
    | .ok (_, .value v) => some (scalarBoxAllocationBytes v)
    | _ => none
  | .unbox id =>
    if (lookup s.env id).all (checkUnbox s.runtime decl.type) then some 0 else none
  | _ => some 0

theorem directCharge?_iff {s : MachineState} {decl : LCNF.LetDecl .impure} {cost : Nat} :
    directCharge? s decl = some cost ↔ DirectCharge s decl cost := by
  unfold directCharge? DirectCharge
  cases decl.value <;> try (rw [Option.some.injEq]; exact eq_comm)
  case box =>
    cases h : evalLetValue s decl with
    | error => simp
    | ok pair =>
      obtain ⟨_, action⟩ := pair
      cases action <;> simp [eq_comm]
  case unbox id _ =>
    cases looked : lookup s.env id with
    | none => simp [looked]; exact eq_comm
    | some v =>
      cases ok : checkUnbox s.runtime decl.type v <;> simp [← checkUnbox_iff, looked, ok]
      exact eq_comm

def incrementFits (s : MachineState) (id : FVarId) (amount : Nat) : Bool :=
  match lookup s.env id with
  | some (.object (.heap location)) =>
      (findCell? s.runtime.heap location).all fun cell => decide (cell.rc + amount < UInt32.size)
  | _ => true

theorem incrementFits_iff {s : MachineState} {id : FVarId} {amount : Nat} :
    incrementFits s id amount ↔
      ∀ location cell, lookup s.env id = some (.object (.heap location)) →
        findCell? s.runtime.heap location = some cell → cell.rc + amount < UInt32.size := by
  unfold incrementFits
  cases lookup s.env id with
  | none => simp
  | some v =>
    cases v <;> simp
    case object ref =>
      cases ref with
      | tagged => simp
      | heap loc =>
        simp
        cases findCell? s.runtime.heap loc <;> simp

end FirBlueprint.Targets.UnifiedFragment

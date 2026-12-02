import FirBlueprint.Contracts.ScalarFragment
import Fir.Wasm.WellFormed

/-! Source ABI typing and the representation restriction on projection. -/

open Lean Lean.Compiler

namespace FirBlueprint.Contracts.ScalarFragment

open Fir.LeanIR (ImpureProgram)
open Fir.Wasm (AbiKind effectiveDeclarationResultKind?)
private theorem projectionBodySmaller (cases : LCNF.Cases .impure) (alt : LCNF.Alt .impure)
    (member : alt ∈ cases.alts) : sizeOf alt.getCode < sizeOf (LCNF.Code.cases cases) := by
  have smaller := Array.sizeOf_lt_of_mem member
  cases cases
  cases alt <;> simp_all [LCNF.Cases.alts, LCNF.Alt.getCode] <;> omega

/-- Binders whose physical kind is refined to `tagged` by production
lowering. Parameters in the scalar fragment have canonical types. -/
abbrev TaggedBinders := List Name

def letIsTagged (program : ImpureProgram) (decl : LCNF.LetDecl .impure) : Bool :=
  match decl.value with
  | .box type _ => scalarAbi? type == some .uint8
  | .fap name _ =>
    (program.findDecl? name).any fun target =>
      effectiveDeclarationResultKind? target == some .tagged
  | _ => false

def trackTaggedBinder (program : ImpureProgram) (tagged : TaggedBinders)
    (decl : LCNF.LetDecl .impure) : TaggedBinders :=
  if letIsTagged program decl then decl.fvarId.name :: tagged
  else tagged.erase decl.fvarId.name

def projectionOperandAllowed (tagged : TaggedBinders) : LCNF.LetValue .impure → Bool
  | .oproj _ id => !tagged.contains id.name
  | _ => true

/-- The scalar typing judgment already restricts case discriminators to
`tobject` and `UInt8`. This judgment checks the extra representation
constraint on projections, using the callee's selected result lane for calls. -/
inductive ProjectionSafeCode (program : ImpureProgram) :
    TaggedBinders → LCNF.Code .impure → Prop where
  | ret {id : FVarId} : ProjectionSafeCode program tagged (.return id)
  | letBind (head : projectionOperandAllowed tagged decl.value = true)
      (tail : ProjectionSafeCode program (trackTaggedBinder program tagged decl) next) :
      ProjectionSafeCode program tagged (.let decl next)
  | cases (arms : ∀ alt ∈ cases.alts.toList, ProjectionSafeCode program tagged alt.getCode) :
      ProjectionSafeCode program tagged (.cases cases)

def checkProjectionSafeCode (program : ImpureProgram) (tagged : TaggedBinders) :
    LCNF.Code .impure → Bool
  | .return _ => true
  | .let decl tail =>
    projectionOperandAllowed tagged decl.value &&
      checkProjectionSafeCode program (trackTaggedBinder program tagged decl) tail
  | .cases cases =>
    cases.alts.attach.all fun alt => checkProjectionSafeCode program tagged alt.val.getCode
  | _ => false
termination_by code => sizeOf code
decreasing_by
  · simp_wf
    omega
  · exact projectionBodySmaller _ _ alt.property

private theorem checkProjectionSafeCode_sound (program : ImpureProgram)
    (tagged : TaggedBinders) (code : LCNF.Code .impure)
    (checked : checkProjectionSafeCode program tagged code = true) :
    ProjectionSafeCode program tagged code := by
  cases equation : code <;> rw [equation] at checked
  case «return» => exact .ret
  case «let» decl tail =>
    rw [checkProjectionSafeCode, Bool.and_eq_true] at checked
    exact .letBind checked.1 (checkProjectionSafeCode_sound program _ tail checked.2)
  case cases cases =>
    rw [checkProjectionSafeCode, Array.all_eq_true'] at checked
    refine .cases fun alt member => ?_
    have member' : alt ∈ cases.alts := by simpa using member
    exact checkProjectionSafeCode_sound program tagged alt.getCode
      (checked ⟨alt, member'⟩ (by simp))
  all_goals simp [checkProjectionSafeCode] at checked
termination_by sizeOf code
decreasing_by
  · subst code
    simp_wf
    omega
  · rw [equation]
    exact projectionBodySmaller _ _ member'

theorem checkProjectionSafeCode_iff (program : ImpureProgram) (tagged : TaggedBinders)
    (code : LCNF.Code .impure) :
    checkProjectionSafeCode program tagged code = true ↔ ProjectionSafeCode program tagged code := by
  refine ⟨checkProjectionSafeCode_sound program tagged code, ?_⟩
  intro valid
  induction valid with
  | ret => simp [checkProjectionSafeCode]
  | letBind head _ tail => simp [checkProjectionSafeCode, head, tail]
  | cases _ arms =>
    rw [checkProjectionSafeCode, Array.all_eq_true']
    exact fun alt _ => arms alt.val (by simpa using alt.property)

structure WellTypedScalarProgram (program : ImpureProgram) (entryName : Name) : Prop
    extends ScalarProgram program entryName where
  projectionSafe : ∀ decl ∈ program.decls.toList,
    ∀ body, decl.value = .code body → ProjectionSafeCode program [] body

def checkWellTypedScalarProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  checkScalarProgram program entryName &&
    program.decls.toList.all fun decl =>
      match decl.value with
      | .code body => checkProjectionSafeCode program [] body
      | .extern _ => true

theorem checkWellTypedScalarProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkWellTypedScalarProgram program entryName = true ↔ WellTypedScalarProgram program entryName := by
  simp only [checkWellTypedScalarProgram, Bool.and_eq_true, checkScalarProgram_iff, List.all_eq_true]
  constructor
  · rintro ⟨scalar, projected⟩
    refine ⟨scalar, ?_⟩
    intro decl member body value
    apply (checkProjectionSafeCode_iff ..).mp
    simpa [value] using projected decl member
  · intro valid
    refine ⟨valid.toScalarProgram, ?_⟩
    intro decl member
    cases value : decl.value with
    | extern => rfl
    | code body => exact (checkProjectionSafeCode_iff ..).mpr (valid.projectionSafe decl member body value)

instance (program : ImpureProgram) (entryName : Name) :
    Decidable (WellTypedScalarProgram program entryName) :=
  decidable_of_iff _ (checkWellTypedScalarProgram_iff program entryName)

end FirBlueprint.Contracts.ScalarFragment

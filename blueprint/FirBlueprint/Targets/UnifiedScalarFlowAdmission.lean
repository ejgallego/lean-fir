import FirBlueprint.Targets.UnifiedScalarFlowFamily

/-! Admission is independent of the reference count bound. The backend
and unified scans both see the scalar produced by the most recent unbox. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

variable {k : BoxedScalarKind} {p : ImpureProgram} {locals : LocalKinds}

private def Accepts (p : ImpureProgram) (locals : LocalKinds) (k : BoxedScalarKind)
    (code : LCNF.Code .impure) : Prop :=
  supportedCodeWithJoins p [] locals (some k.abiKind) [] [] code = true ∧
  checkUnifiedCode p locals [] k.abiKind code = true

private theorem inc_accepts {id : FVarId} {tail : LCNF.Code .impure}
    (obj : (findLocalKind? locals id).any AbiKind.isObjectLike = true)
    (ns : List Nat) (ok : Accepts p locals k tail) :
    Accepts p locals k (increments id ns tail) := by
  induction ns with
  | nil => exact ok
  | cons n rest ih =>
    simp [Accepts, increments, supportedCodeWithJoins, checkUnifiedCode, obj, ih.1, ih.2]

private theorem findHere (locals : LocalKinds) (id : FVarId) (a : AbiKind) :
    findLocalKind? (insertLocal locals id a) id = some a := by
  simp [insertLocal, findLocalKind?]

private def packedKind (k : BoxedScalarKind) := boxResultKind k.semanticType .tobject

private theorem pack_ok (allowed : Allowed k) {n : Nat}
    (input : findLocalKind? locals (scalarId (n+1)) = some k.abiKind) :
    supportedLetDeclKind? p locals (pack k n) = some (packedKind k) := by
  have up : ∃ a, upstreamBoxResultKind? k.semanticType = some a := by
    rcases allowed with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨a, up⟩ := up
  simp only [supportedLetDeclKind?, show (pack k n).value =
    .box k.semanticType (scalarId (n+1)) from rfl, show (pack k n).type =
      LCNF.ImpureType.tobject from rfl, input, up]
  rcases allowed with rfl | rfl | rfl <;> rfl

private theorem unpack_ok (allowed : Allowed k) {n : Nat}
    (input : findLocalKind? locals (boxId n) = some (packedKind k)) :
    supportedLetDeclKind? p locals (unpack k n) = some k.abiKind := by
  simp only [supportedLetDeclKind?, show (unpack k n).value = .unbox (boxId n) from rfl,
    show (unpack k n).type = k.semanticType from rfl, input]
  rcases allowed with rfl | rfl | rfl <;> rfl

private theorem let_ok {d : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    {declared actual : AbiKind} (ty : unifiedAbi? d.type = some declared)
    (value : FirBlueprint.Contracts.UnifiedFragment.checkLet p locals declared d.value = true)
    (kind : supportedLetDeclKind? p locals d = some actual)
    (direct : ∀ id, d.value ≠ .isShared id)
    (cont : Accepts p (insertLocal locals d.fvarId actual) k tail) :
    Accepts p locals k (.let d tail) := by
  constructor
  · rw [supportedCodeWithJoins, kind]
    dsimp only
    split
    · exact False.elim (direct _ (by assumption))
    · exact cont.1
  · simp only [checkUnifiedCode, ty, Option.any_some, value, kind, Bool.true_and, cont.2]

private theorem accepts (p : ImpureProgram) (allowed : Allowed k) (rounds : List (List Nat))
    (input : findLocalKind? locals (scalarId rounds.length) = some k.abiKind) :
    Accepts p locals k (body k rounds) := by
  induction rounds generalizing locals with
  | nil =>
    simp only [body, List.length_nil] at input ⊢
    constructor
    · unfold supportedCodeWithJoins
      rw [input]
      rcases allowed with rfl | rfl | rfl <;> rfl
    · rw [checkUnifiedCode, input]
      rcases allowed with rfl | rfl | rfl <;> rfl
  | cons ns more ih =>
    let n := more.length
    rw [body]
    refine let_ok (declared := .tobject) rfl ?_ (pack_ok allowed input) ?_ ?_
    · rcases allowed with rfl | rfl | rfl <;> rfl
    · intro id h; contradiction
    · have boxed : findLocalKind? (insertLocal locals (pack k n).fvarId (packedKind k))
          (boxId n) = some (packedKind k) := findHere _ _ _
      apply inc_accepts
      · rw [boxed]
        rcases allowed with rfl | rfl | rfl <;> rfl
      refine let_ok (declared := k.abiKind) ?_ ?_ (unpack_ok allowed boxed) ?_ (ih (findHere _ _ _))
      · rcases allowed with rfl | rfl | rfl <;> rfl
      · rcases allowed with rfl | rfl | rfl <;> rfl
      · intro id h; contradiction

theorem signature (allowed : Allowed k) (rounds : List (List Nat)) :
    declarationParameterKinds? (program k rounds) (declaration k rounds) = some #[k.abiKind] ∧
      effectiveDeclarationResultKind? (declaration k rounds) = some k.abiKind ∧
      addSupportedDeclarationParams? (program k rounds) (declaration k rounds) =
        some (insertLocal [] (scalarId rounds.length) k.abiKind) := by
  rcases allowed with rfl | rfl | rfl <;> cbv

private theorem decl_ok (allowed : Allowed k) (rounds : List (List Nat)) :
    supportedDecl (program k rounds) (declaration k rounds) = true ∧
    checkUnifiedDecl (program k rounds) (declaration k rounds) = true := by
  obtain ⟨_, result, params⟩ := signature allowed rounds
  have ok := accepts (program k rounds) allowed rounds (findHere [] _ _)
  have code : (declaration k rounds).value = .code (body k rounds) := rfl
  constructor
  · have known : abiTypeKnown (declaration k rounds).type = true := by
      rcases allowed with rfl | rfl | rfl <;> rfl
    have ids : declarationParameterIdsUnique (declaration k rounds) = true := by
      simp [declarationParameterIdsUnique, declaration, param, sameFVar]
    rw [supportedDecl, hygienic, ids, known, params, result, code]
    simpa [supportedCode] using ok.1
  · have inputs : (declaration k rounds).params.all
        (fun a => (unifiedAbi? a.type).isSome) = true := by
      rcases allowed with rfl | rfl | rfl <;> cbv
    have ty : unifiedAbi? (declaration k rounds).type = some k.abiKind := by
      rcases allowed with rfl | rfl | rfl <;> rfl
    rw [checkUnifiedDecl, code, inputs, ty]
    simp only [Bool.true_and, Option.any_some, params, result, ok.2]

theorem admitted (allowed : Allowed k) (rounds : List (List Nat)) :
    UnifiedProgram (program k rounds) entry := by
  obtain ⟨backend, unified⟩ := decl_ok allowed rounds
  obtain ⟨closure, reuse⟩ := safety k rounds (program k rounds)
  have c : closureFlowSafeProgram (program k rounds) = true := by
    simpa [closureFlowSafeProgram, program, declaration] using closure
  have r : reuseCapacitySafeProgram (program k rounds) = true := by
    simpa [reuseCapacitySafeProgram, program, declaration] using reuse
  have only {d} (member : d ∈ (program k rounds).decls) : d = declaration k rounds := by
    simpa [program] using member
  have checked : (program k rounds).decls.all (supportedDecl (program k rounds)) = true := by
    apply Array.all_eq_true'.mpr
    intro d mem
    rwa [only mem]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Fir.LeanIR.Program.NamesUnique, program]
  · change ((#[declaration k rounds].toList.filter
        FirBlueprint.Contracts.CoreFragment.isCodeDecl).map (fun d => d.name.toString)).Nodup
    exact List.nodup_singleton entry.toString
  · simp [program, declaration, entry, Fir.LeanIR.Program.findDecl?,
      FirBlueprint.Contracts.CoreFragment.isCodeDecl]
  · change supportedProgram (program k rounds) = true
    simp [supportedProgram, checked, c, r]
  · intro d mem
    rwa [only (d := d) (by simpa using mem)]


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

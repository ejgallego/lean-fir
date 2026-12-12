import FirBlueprint.Targets.UnifiedScalarFlowRebox

/-! Generate fresh, descending binder names for a list of round trips.
Each round has an arbitrary list of increments on its own box. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

def entry : Name := `retainAndUnbox

def scalarId (n : Nat) : FVarId := ⟨.num .anonymous (2 * n)⟩
def boxId (n : Nat) : FVarId := ⟨.num .anonymous (2 * n + 1)⟩

def param (k : BoxedScalarKind) (n : Nat) : LCNF.Param .impure :=
  { fvarId := scalarId n, binderName := `input, type := k.semanticType, borrow := false }

def pack (k : BoxedScalarKind) (n : Nat) : LCNF.LetDecl .impure :=
  Rebox.pack k (boxId n).name (scalarId (n+1)).name

def unpack (k : BoxedScalarKind) (n : Nat) : LCNF.LetDecl .impure :=
  Rebox.unpack k (scalarId n).name (boxId n).name

def body (k : BoxedScalarKind) : List (List Nat) → LCNF.Code .impure
  | [] => .return (scalarId 0)
  | ns :: more =>
    .let (pack k more.length) <| increments (boxId more.length) ns <|
    .let (unpack k more.length) (body k more)

def declaration (k : BoxedScalarKind) (rounds : List (List Nat)) : LCNF.Decl .impure :=
  { name := entry, type := k.semanticType, levelParams := [], inlineAttr? := none,
    params := #[param k rounds.length], value := .code (body k rounds) }

def program (k : BoxedScalarKind) (rounds : List (List Nat)) : ImpureProgram :=
  ⟨#[declaration k rounds]⟩

def Allowed (k : BoxedScalarKind) : Prop := k = .uint8 ∨ k = .uint32 ∨ k = .uint64

def Fits (rounds : List (List Nat)) : Prop := ∀ amounts ∈ rounds, 1 + amounts.sum < UInt32.size

private theorem inc_scan {rc : Nat} (small : rc < UInt32.size)
    (id : FVarId) (k : BoxedScalarKind) (ns : List Nat) (tail : LCNF.Code .impure) (m : Nat) :
    chain (.boxed id k rc) (increments id ns tail) = some m ↔
      rc + ns.sum < UInt32.size ∧ chain (.boxed id k (rc + ns.sum)) tail = some m := by
  induction ns generalizing rc with
  | nil => simp [increments, small]
  | cons n ns ih =>
    rw [increments, chain]
    by_cases ok : rc + n < UInt32.size
    · simp [checkInc, ok, afterInc, ih ok, ← Nat.add_assoc]
    · have large : ¬ rc + n + ns.sum < UInt32.size := by omega
      simp [checkInc, ok, ← Nat.add_assoc, large]

theorem scan_iff (k : BoxedScalarKind) (rounds : List (List Nat)) (n : Nat) :
    chain (.scalar (scalarId rounds.length) k) (body k rounds) = some n ↔
      Fits rounds ∧ n = rounds.length := by
  have ty : KnownBox.sameType k.semanticType k.semanticType = true := by cases k <;> rfl
  induction rounds generalizing n with
  | nil => simp [body, chain, Fits, eq_comm]
  | cons ns more ih =>
    rw [body, chain]
    simp only [show (pack k more.length).value =
        .box k.semanticType (scalarId (more.length+1)) from rfl, List.length_cons, afterLet,
      boxFact, beq_self_eq_true, ty, Bool.true_and, ite_true, Option.map_eq_some_iff]
    simp only [show (pack k more.length).fvarId = boxId more.length from rfl,
      inc_scan (by decide : 1 < UInt32.size)]
    simp only [scalarId] at ih
    simp [chain, unpack, Rebox.unpack, checkLet, unboxOK, afterLet, ty, ih, Fits, boxId, scalarId]
    exact fun _ _ => eq_comm

open Fir.LeanIR.ImpureHygiene

private theorem inc_binders (id : FVarId) (ns : List Nat) (tail : LCNF.Code .impure) :
    codeBinders (increments id ns tail) = codeBinders tail := by
  induction ns <;> simp_all [increments, codeBinders]

private theorem unique (k : BoxedScalarKind) (rounds : List (List Nat)) (seen : Std.HashSet Name)
    (fresh : ∀ i ≤ 2 * rounds.length, Name.num .anonymous i ∉ seen) :
    bindersUnique.go seen (scalarId rounds.length :: codeBinders (body k rounds)) = true := by
  induction rounds generalizing seen with
  | nil => simp [body, codeBinders, bindersUnique.go, scalarId,
      Std.HashSet.contains_eq_false_iff_not_mem, fresh 0 (by simp)]
  | cons ns more ih =>
    rw [body, codeBinders, inc_binders, codeBinders]
    rw [bindersUnique.go, bindersUnique.go]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Std.HashSet.contains_eq_false_iff_not_mem]
    refine ⟨fresh _ (by simp), ⟨?_, ih _ ?_⟩⟩
    · change (boxId more.length).name ∉ seen.insert (scalarId (ns :: more).length).name
      simp [boxId, scalarId, fresh _ (show 2 * more.length + 1 ≤ 2 * (ns :: more).length by
        simp)]
      omega
    · intro i bound
      change Name.num .anonymous i ∉
        (seen.insert (scalarId (ns :: more).length).name).insert (boxId more.length).name
      simp [boxId, scalarId, fresh i (by simp; omega)]
      omega

private theorem inc_scoped (id : FVarId) (ns : List Nat) (tail : LCNF.Code .impure)
    (rest : List FVarId) :
    codeScoped {vars := id :: rest} (increments id ns tail) =
      codeScoped {vars := id :: rest} tail := by
  induction ns <;> simp_all [increments, codeScoped]

private theorem scoped_ty (k : BoxedScalarKind) (vars : List FVarId) :
    exprScoped vars k.semanticType = true := by
  cases k <;> simp [BoxedScalarKind.semanticType, exprScoped_const, LCNF.ImpureType.uint8,
    LCNF.ImpureType.uint16, LCNF.ImpureType.uint32, LCNF.ImpureType.uint64, LCNF.ImpureType.usize,
    LCNF.ImpureType.float32, LCNF.ImpureType.float]

private theorem scope (k : BoxedScalarKind) (rounds : List (List Nat)) (rest : List FVarId) :
    codeScoped {vars := scalarId rounds.length :: rest} (body k rounds) = true := by
  induction rounds generalizing rest with
  | nil => simp [body, codeScoped]
  | cons ns more ih =>
    rw [body, codeScoped]
    rw [show (pack k more.length).fvarId = boxId more.length from rfl, inc_scoped, codeScoped]
    rw [show (unpack k more.length).fvarId = scalarId more.length from rfl, ih]
    simp [pack, unpack, Rebox.pack, Rebox.unpack, letValueScoped, scoped_ty, boxId, scalarId,
      LCNF.ImpureType.tobject, exprScoped_const]

theorem hygienic (k : BoxedScalarKind) (rounds : List (List Nat)) :
    declHygienic (declaration k rounds) = true := by
  have uniq := unique k rounds {} (by simp)
  simp [declHygienic, declaration, paramIds, param, scoped_ty, scope, bindersUnique, uniq]

private theorem inc_safety (p : ImpureProgram) (id : FVarId) (ns : List Nat)
    (tail : LCNF.Code .impure) :
    closureFlowSafeCode p [] (increments id ns tail) = closureFlowSafeCode p [] tail ∧
    reuseCapacitySafeCode [] (increments id ns tail) = reuseCapacitySafeCode [] tail := by
  induction ns with
  | nil => exact ⟨rfl, rfl⟩
  | cons n rest ih =>
    simp [increments, closureFlowSafeCode, reuseCapacitySafeCode, ih]

theorem safety (k : BoxedScalarKind) (rounds : List (List Nat)) (p : ImpureProgram) :
    closureFlowSafeCode p [] (body k rounds) = true ∧
      reuseCapacitySafeCode [] (body k rounds) = true := by
  induction rounds with
  | nil => simp [body, reuseCapacitySafeCode]
  | cons ns more ih =>
    have step := inc_safety p (boxId more.length) ns
      (.let (unpack k more.length) (body k more))
    rw [body]
    constructor
    · rw [closureFlowSafeCode]
      change (true && closureFlowSafeCode p [] (increments (boxId more.length) ns
        (.let (unpack k more.length) (body k more)))) = true
      rw [step.1, closureFlowSafeCode]
      exact ih.1
    · rw [reuseCapacitySafeCode]
      change reuseCapacitySafeCode [] (increments (boxId more.length) ns
        (.let (unpack k more.length) (body k more))) = true
      rw [step.2, reuseCapacitySafeCode]
      exact ih.2

end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

import FirBlueprint.Targets.UnifiedFragmentLowering
import FirTalos.ConcreteResolver
import FirTalos.ConcreteExternalAlignment

/-! A checked compiler artifact uses the production lowerer, validator,
adapter, and resolver. Failure retains the stage and its original error. -/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open FirTalos (AdaptedModule AdapterError)
open FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

structure UnifiedCompilation where
  symbolic : Fir.Wasm.Module
  target : AdaptedModule
  hosts : ResolvedHosts

inductive UnifiedCompilationError where
  | lowering (error : SupportedLoweringError)
  | adaptation (error : AdapterError)
  | resolution (error : ResolverError)

def checkUnifiedCompilation (program : ImpureProgram) :
    Except UnifiedCompilationError UnifiedCompilation := do
  let symbolic ← (lowerSupported program).mapError .lowering
  let target ← (FirTalos.adapt symbolic).mapError .adaptation
  let hosts ← (resolveHosts symbolic).mapError .resolution
  return ⟨symbolic, target, hosts⟩

/-- Acceptance evidence from a successful checked compilation, with source
hygiene and the empty cache established by the fragment judgment. -/
theorem unifiedCompilerAcceptance {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation program = .ok compiled) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
      cachedDeclarationNames program = #[] ∧
      ∃ symbolic target hosts,
        lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
        FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  refine ⟨source.namesUnique, source.supported.impureHygienic, source.supported,
    unifiedCacheEmpty source, ?_⟩
  cases lowered : lowerSupported program with
  | error => simp [checkUnifiedCompilation, lowered, Except.mapError, Bind.bind, Except.bind] at checked
  | ok symbolic =>
    cases adapted : FirTalos.adapt symbolic with
    | error =>
      simp [checkUnifiedCompilation, lowered, adapted, Except.mapError, Bind.bind, Except.bind] at checked
    | ok target =>
      cases resolved : resolveHosts symbolic with
      | error =>
        simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError,
          Bind.bind, Except.bind] at checked
      | ok hosts =>
        refine ⟨symbolic, target, hosts, rfl, ?_, adapted, resolved⟩
        cases validated : validateModule symbolic with
        | error => simp [resolveHosts, validated, Bind.bind, Except.bind] at resolved
        | ok value => cases value; rfl

open private resolveImports from FirTalos.ConcreteResolver

/-- The external part of the production import traversal. -/
private def emitExternal (decl : LCNF.Decl .impure) : Except CompileError (Option Fir.Wasm.Import) :=
  match decl.value with
  | .extern _ => do
    match externalImport decl with
    | .ok imp => return some imp
    | .error e => throw (.abi e)
  | .code _ => pure none

/-- Lowering and host resolution succeed on the complete external import
suffix, at any offset after the module's runtime imports. -/
theorem unifiedExternalImports {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) :
    ∃ imports, program.decls.filterMapM emitExternal = .ok imports ∧
      ∀ offset, ∃ hosts, resolveImports offset imports.toList = .ok hosts := by
  have visit (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) :
      ∃ imps, ds.filterMapM emitExternal = .ok imps ∧
        ∀ offset, ∃ hosts, resolveImports offset imps = .ok hosts := by
    induction ds with
    | nil => exact ⟨[], rfl, fun _ => ⟨[], rfl⟩⟩
    | cons d ds ih =>
      have member := members d (by simp)
      obtain ⟨imps, lowered, resolved⟩ := ih (fun x hx => members x (by simp [hx]))
      cases val : d.value with
      | code =>
        exact ⟨imps, by simpa [List.filterMapM_cons, emitExternal, val, Bind.bind, Except.bind,
          pure, Except.pure] using lowered, resolved⟩
      | extern =>
        obtain ⟨op, imp, _, emitted, key, signature⟩ := unifiedExternalImport source member val
        have metadata := (externalImport_metadata emitted).2.1
        have checked := source.declarations d member
        rw [checkUnifiedDecl, Bool.and_eq_true] at checked
        have judge := checked.2
        cases h : unifiedAbi? d.type with
        | none => simp [h] at judge
        | some kind =>
          simp only [h, Option.any_some, val, Bool.and_eq_true, beq_iff_eq] at judge
          have arity := congrArg Array.size judge.2
          simp only [Array.size_map, List.size_toArray, List.length_cons, List.length_nil] at arity
          refine ⟨imp :: imps, ?_, ?_⟩
          · simp [List.filterMapM_cons, emitExternal, val, emitted, lowered, Bind.bind,
              Except.bind, pure, Except.pure]
          · intro offset
            obtain ⟨hosts, tail⟩ := resolved (offset + 1)
            let operation : FirTalos.ExternalOperation := {
              name := d.name, paramTypes := d.params.map (·.type), resultType := d.type,
              signature := ⟨#[.tobject, .tobject], #[op.resultKind]⟩ }
            refine ⟨⟨.external d.name, externalFn operation op.resultKind⟩ :: hosts, ?_⟩
            simp [operation, resolveImports, key, metadata, signature, arity, tail, Bind.bind, Except.bind,
              pure, Except.pure]
  obtain ⟨imps, lowered, resolved⟩ := visit program.decls.toList (fun _ h => h)
  refine ⟨imps.toArray, ?_, by simpa using resolved⟩
  rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray, lowered]
  rfl

open FirBlueprint.Contracts.CoreFragment (isCodeDecl)

section
set_option maxHeartbeats 1500000

private def natExternalName : NatOperation → Name
  | .add => ``Nat.add | .sub => ``Nat.sub | .mul => ``Nat.mul
  | .eq => ``Nat.decEq | .lt => ``Nat.decLt | .le => ``Nat.decLe

private def natExternalItem : NatOperation → String
  | .add => "Nat.add" | .sub => "Nat.sub" | .mul => "Nat.mul"
  | .eq => "Nat.decEq" | .lt => "Nat.decLt" | .le => "Nat.decLe"

private theorem sameBoolRec (b : Bool) : Bool.rec (motive := fun _ => Bool) true true b = true := by
  cases b <;> rfl

private theorem namePrinted {n : Name} {s : String}
    (render : ∀ escape : Bool, Name.toStringWithSep "." escape n = s) : n.toString = s := by
  unfold Name.toString Name.toStringWithToken
  exact render _

private theorem natExternalPrinted (op : NatOperation) : (natExternalName op).toString = natExternalItem op := by
  cases op
  all_goals
    apply namePrinted
    intro escape
    cases escape <;> cbv
    simp only [sameBoolRec, ↓reduceIte]
    rfl

private theorem recognizedNatName {n : Name} {op : NatOperation}
    (found : NatOperation.ofName n = some op) : n = natExternalName op := by
  by_cases a : n = ``Nat.add
  · subst n; cases found; rfl
  by_cases s : n = ``Nat.sub
  · subst n; cases found; rfl
  by_cases m : n = ``Nat.mul
  · subst n; cases found; rfl
  by_cases e : n = ``Nat.decEq
  · subst n; cases found; rfl
  by_cases l : n = ``Nat.decLt
  · subst n; cases found; rfl
  by_cases le : n = ``Nat.decLe
  · subst n; cases found; rfl
  simp [NatOperation.ofName, a, s, m, e, l, le] at found

/-- Distinct admitted natural imports have distinct printed item names, including
when several binary natural operations share one module. -/
theorem unifiedExternalNamesUnique {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) :
    ((program.decls.toList.filter (fun d => !isCodeDecl d)).map (·.name.toString)).Nodup := by
  let exts := program.decls.toList.filter (fun d => !isCodeDecl d)
  have known (d : LCNF.Decl .impure) (h : d ∈ exts) : ∃ op, NatOperation.ofName d.name = some op := by
    obtain ⟨member, ext⟩ := List.mem_filter.mp h
    cases v : d.value with
    | code => simp [isCodeDecl, v] at ext
    | extern =>
      obtain ⟨op, _, eq, _⟩ := unifiedExternalImport source member v
      exact ⟨op, eq⟩
  have unique : exts.Pairwise (fun a b => a.name ≠ b.name) := source.namesUnique.filter _
  change (exts.map _).Nodup
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply unique.imp_of_mem
  intro a b ha hb different same
  obtain ⟨oa, fa⟩ := known a ha
  obtain ⟨ob, fb⟩ := known b hb
  have na := recognizedNatName fa
  have nb := recognizedNatName fb
  change a.name.toString = b.name.toString at same
  rw [na, nb, natExternalPrinted, natExternalPrinted] at same
  have equal : oa = ob := by
    cases oa <;> cases ob <;> first | rfl | exact False.elim ((by decide : ¬ _) same)
  exact different (na.trans (equal ▸ nb.symm))

end

namespace Examples

open LCNF.ImpureType (tobject uint64 uint8)

private def param (name : Name) (type : Expr) : LCNF.Param .impure :=
  { fvarId := ⟨name⟩, binderName := name, type, borrow := false }

private def arg (name : Name) : LCNF.Arg .impure := .fvar ⟨name⟩

private def letBind (name : Name) (type : Expr) (value : LCNF.LetValue .impure)
    (tail : LCNF.Code .impure) : LCNF.Code .impure :=
  .let { fvarId := ⟨name⟩, binderName := name, type, value } tail

private def ctor (name : Name) (tag fields : Nat) : LCNF.CtorInfo :=
  { name, cidx := tag, size := fields, usize := 0, ssize := 0 }

private def natImport (name : Name) (type : Expr) : LCNF.Decl .impure :=
  { name, params := #[param `left tobject, param `right tobject], type,
    value := .extern { entries := [] }, levelParams := [], recursive := false, inlineAttr? := none }

def factorialName : Name := .num .anonymous 2

private def factorialStep : LCNF.Code .impure :=
  letBind `pred tobject (.fap ``Nat.sub #[arg `n, arg `one]) <|
  letBind `recursiveResult tobject (.fap factorialName #[arg `pred]) <|
  letBind `product tobject (.fap ``Nat.mul #[arg `n, arg `recursiveResult]) <|
  .return ⟨`product⟩

private def decideFactorial : LCNF.FunDecl .impure :=
  .mk ⟨`decideFactorial⟩ `decideFactorial #[param `isZero uint8] tobject <|
    .cases ⟨``Bool, tobject, ⟨`isZero⟩,
      #[.ctorAlt (ctor ``Bool.true 1 0) (.return ⟨`one⟩), .default factorialStep]⟩

private def factorialDecl : LCNF.Decl .impure :=
  { name := factorialName, params := #[param `n tobject], type := tobject,
    value := .code <|
      letBind `zero tobject (.lit (.nat 0)) <|
      letBind `one tobject (.lit (.nat 1)) <|
      letBind `condition uint8 (.fap ``Nat.decEq #[arg `n, arg `zero]) <|
      .jp decideFactorial (.jmp decideFactorial.fvarId #[arg `condition]),
    levelParams := [], recursive := true, inlineAttr? := none }

def showcaseName : Name := .num .anonymous 1

private def finish : LCNF.FunDecl .impure :=
  .mk ⟨`finish⟩ `finish #[param `result uint64] uint64 <|
    letBind `factorial tobject (.fap factorialName #[arg `inputNat]) <|
    .dec ⟨`factorial⟩ 1 true false none <|
    .dec ⟨`option⟩ 1 true false (some 1) <|
    .return ⟨`result⟩

private def someInfo : LCNF.CtorInfo := ctor ``Option.some 1 1

private def showcaseDecl : LCNF.Decl .impure :=
  { name := showcaseName, params := #[param `inputWord uint64, param `inputNat tobject],
    type := uint64, value := .code <|
      letBind `box tobject (.box uint64 ⟨`inputWord⟩) <|
      letBind `option tobject (.ctor someInfo #[arg `box]) <|
      .jp finish <|
      .cases ⟨``Option, uint64, ⟨`option⟩, #[.ctorAlt someInfo <|
        letBind `field tobject (.oproj 0 ⟨`option⟩) <|
        letBind `unboxed uint64 (.unbox ⟨`field⟩) <|
        .jmp finish.fvarId #[arg `unboxed]]⟩,
    levelParams := [], recursive := false, inlineAttr? := none }

/-- The entry comes before its local callee and interleaves externs with code. -/
def showcaseProgram : ImpureProgram :=
  ⟨#[showcaseDecl, natImport ``Nat.decEq uint8, factorialDecl,
    natImport ``Nat.mul tobject, natImport ``Nat.sub tobject]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem showcaseAdmitted : UnifiedProgram showcaseProgram showcaseName := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

theorem factorialAdmitted : UnifiedProgram showcaseProgram factorialName := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

#guard (checkUnifiedCompilation showcaseProgram).isOk

end Examples

end FirBlueprint.Targets.UnifiedFragment

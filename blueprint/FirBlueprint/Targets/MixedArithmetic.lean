import FirBlueprint.Targets.NumericBodyExport
import FirBlueprint.Targets.NatAddResidentLinkedUnconditional

/-! Apply all five imports in sequence. For z = a+b, the last two results are -2z and -z. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.MixedArithmetic

def total : FVarId := ⟨`total⟩
def pos : FVarId := ⟨`pos⟩
def neg : FVarId := ⟨`neg⟩
def twice : FVarId := ⟨`twice⟩

def step (id : FVarId) (op : Test) (u v : FVarId) : LCNF.LetDecl .impure :=
  { fvarId := id, binderName := id.name, type := LCNF.ImpureType.tobject
    value := .fap (symbol op) (operands op (.fvar u) (.fvar v)) }

def a5 : LCNF.Code .impure := .let (step out .add twice pos) (.return out)
def a4 : LCNF.Code .impure := .let (step twice .sub neg pos) a5
def a3 : LCNF.Code .impure := .let (step neg .neg pos pos) a4
def a2 : LCNF.Code .impure := .let (step pos .cast total total) a3
def body : LCNF.Code .impure := .let (step total .plus x y) a2

def mainDecl : LCNF.Decl .impure := { entry .plus with value := .code body }

def prog : Fir.LeanIR.ImpureProgram :=
  ⟨#[mainDecl, foreign .plus, foreign .cast, foreign .neg, foreign .sub, foreign .add]⟩

theorem producer (id : FVarId) (test : Test) (u v : FVarId) :
    Producer prog (step id test u v) :=
  .call (name := symbol test) (xs := operands test (.fvar u) (.fvar v)) (callee := foreign test)
    rfl (numeric test) (by cases test <;> rfl) (by cases test <;> rfl) ⟨_,rfl⟩
    (strict test).2.2 (by cases test <;> rfl)

theorem plan : Body prog body :=
  .cons (producer _ _ _ _) (.cons (producer _ _ _ _) (.cons (producer _ _ _ _)
    (.cons (producer _ _ _ _) (.cons (producer _ _ _ _) .ret))))

/-! The five declarations each resolve to a distinct import. -/

def symbolic : Fir.Wasm.Module :=
  { imports := #[imported .plus, imported .cast, imported .neg, imported .sub, imported .add]
    functions := #[{
      name, params := #[(x,.tagged),(y,.tagged)], results := #[.tobject]
      locals := #[(total,.tobject),(pos,.tobject),(neg,.tobject),(twice,.tobject),(out,.tobject)]
      body := [
        .localGet x,.localGet y,.call (.declaration (symbol .plus)),.localSet total,
        .localGet total,.call (.declaration (symbol .cast)),.localSet pos,
        .localGet pos,.call (.declaration (symbol .neg)),.localSet neg,
        .localGet neg,.localGet pos,.call (.declaration (symbol .sub)),.localSet twice,
        .localGet twice,.localGet pos,.call (.declaration (symbol .add)),.localSet out,
        .localGet out,.ret] }]
    exports := #[name], initializers := #[], runtimeOperations := #[] }

/-! Lower the term independently of adapting the module. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem lowered : lowerSupported prog = .ok symbolic := by cbv

theorem static :
    abiKind? mainDecl.type = .ok (some .tobject) ∧
    declarationParameterKinds? prog mainDecl = some #[.tagged,.tagged] ∧
    effectiveDeclarationResultKind? mainDecl = some .tobject ∧
    NatFragment.advances body = 16 := by cbv

/-! The exact stack program selected by adaptation. -/

def raw : Wasm.Function :=
  { params := [.i32,.i32], results := [.i32], locals := [.i32,.i32,.i32,.i32,.i32]
    body := [
      .localGet 0,.localGet 1,.call 0,.localSet 2,
      .localGet 2,.call 1,.localSet 3,
      .localGet 3,.call 2,.localSet 4,
      .localGet 4,.localGet 3,.call 3,.localSet 5,
      .localGet 5,.localGet 3,.call 4,.localSet 6,.localGet 6,.ret] }

def physical : Wasm.Module :=
  { funcs := [raw], imports := symbolic.imports.toList.map FirTalos.importDecl
    exports := [{name := name.toString, funcIdx := 5}] }

theorem wasmValid : physical.validate = .ok () := by cbv

theorem translated : symbolic.functions.toList.mapM (FirTalos.function symbolic) = .ok [raw] := by cbv

/-! Reduce rendered import names before checking the validator’s duplicate table. -/

open private FirBlueprint.Targets.toString_eval from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
attribute [local cbv_eval] FirBlueprint.Targets.toString_eval

theorem checked : validateModule symbolic = .ok () := by cbv

/-! Recover a supported export from the real compiler equations. -/

theorem pipeline :
    WasmSupported prog ∧
    ∃ target hosts,
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      target.wasmModule = physical := by
  refine ⟨by cbv, ?_⟩
  have success : ((FirTalos.adapt symbolic).toOption.map (·.wasmModule)) = some physical := by
    simp only [FirTalos.adapt,checked,translated]
    cbv
  have resolved : (resolveHosts symbolic).toOption.isSome := by
    simp only [resolveHosts,checked]
    cbv
  cases h : FirTalos.adapt symbolic with
  | error => rw [h] at success; contradiction
  | ok t =>
    rw [h] at success
    cases r : resolveHosts symbolic with
    | error => rw [r] at resolved; contradiction
    | ok hs => exact ⟨_,_,rfl,rfl,Option.some.inj success⟩

abbrev Compiled (ctx : Fir.Wasm.Context) (fn : Fir.Wasm.Function)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) :=
  ConcreteSupportedExport prog ctx body symbolic fn target hosts name.toString

abbrev Generated (ctx : Fir.Wasm.Context) (fn : Fir.Wasm.Function)
    (target : FirTalos.AdaptedModule) :=
  ConcreteGeneratedInternalDeclaration prog mainDecl ctx body symbolic fn target

theorem compiled :
    ∃ target hosts ctx fn,
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      target.wasmModule = physical ∧
      ∃ row : Generated ctx fn target, ∃ spec : Compiled ctx fn target hosts,
        spec.targetFunction = row.targetFunction ∧ spec.sourceResultKind = .tobject ∧
        spec.sourceDeclaration = mainDecl := by
  obtain ⟨supported,target,hosts,ad,res,layout⟩ := pipeline
  have found : prog.findDecl? mainDecl.name = some mainDecl := rfl
  have code : mainDecl.value = .code body := rfl
  obtain ⟨rootCtx, _, root, caches, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lowered).mp supported)
    lowered ad res found code static.1
  obtain ⟨ctx, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
    (caller := rootCtx) root.contextProgram caches root.programNamesUnique
    lowered ad found code static.1
  let spec : Compiled ctx fn target hosts :=
    { row.toSupportedFunction root with exported := row.canonicalExport root.programNamesUnique lowered ad }
  refine ⟨_,_,_,_,ad,res,layout,row,spec,rfl,?_,rfl⟩
  exact Option.some.inj (spec.sourceResultSelected.symm.trans static.2.2.1)

end FirBlueprint.Targets.MixedArithmetic

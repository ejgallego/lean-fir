import FirBlueprint.Targets.RootedNumbers
import FirBlueprint.Targets.UnifiedReuseClosureExtension

/-! Generated calls with strict ABI refinement. A caller has
two tagged inputs. The import takes one or two tobject inputs. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.TaggedCalls

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

inductive Test
  | plus | cast | neg | add | sub
  deriving Repr

def symbol : Test → Name
  | .plus => ``Nat.add
  | .cast => ``Int.ofNat
  | .neg => ``Int.neg
  | .add => ``Int.add
  | .sub => ``Int.sub

def operands {α : Type} (test : Test) (x y : α) : Array α :=
  match test with
  | .cast | .neg => #[x]
  | _ => #[x,y]

def name : Name := .num .anonymous 9

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def out : FVarId := ⟨`out⟩

def param (id : FVarId) (type : Expr) : LCNF.Param .impure :=
  { fvarId := id, binderName := id.name, type, borrow := true }

def args (test : Test) : Array (LCNF.Arg .impure) := operands test (.fvar x) (.fvar y)

def binder (test : Test) : LCNF.LetDecl .impure :=
  { fvarId := out, binderName := out.name, type := LCNF.ImpureType.tobject
    value := .fap (symbol test) (args test) }

def code (test : Test) : LCNF.Code .impure := .let (binder test) (.return out)

def entry (test : Test) : LCNF.Decl .impure :=
  { name, type := LCNF.ImpureType.tobject, inlineAttr? := none, levelParams := []
    params := #[param x LCNF.ImpureType.tagged, param y LCNF.ImpureType.tagged]
    value := .code (code test) }

def foreign (test : Test) : LCNF.Decl .impure :=
  { name := symbol test, type := LCNF.ImpureType.tobject, inlineAttr? := none, levelParams := []
    params := operands test (param ⟨`a⟩ LCNF.ImpureType.tobject) (param ⟨`b⟩ LCNF.ImpureType.tobject)
    value := .extern { entries := [] } }

def program (test : Test) : Fir.LeanIR.ImpureProgram := ⟨#[entry test, foreign test]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem compiler (test : Test) :
    WasmSupported (program test) ∧
    ∃ sym target hosts,
      lowerSupported (program test) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts := by
  refine ⟨?_, ?_⟩
  · cases test <;> cbv
  · have success : (checkUnifiedCompilation (program test)).toOption.isSome := by
      cases test <;> cbv
    cases compiled : checkUnifiedCompilation (program test) with
    | error err => rw [compiled] at success; contradiction
    | ok c => exact ⟨_, _, _, compilationEquations compiled⟩

variable {test : Test} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {fn : Fir.Wasm.Function}

theorem empty (lower : lowerSupported (program test) = .ok sym) :
    sym.initializers = #[] ∧ LazyCacheValidationFacts sym := by
  have result : ((lowerSupported (program test)).toOption.map (·.initializers)) = some #[] := by
    cases test <;> cbv
  rw [lower] at result
  have eq : sym.initializers = #[] := Option.some.inj result
  refine ⟨eq, ?_⟩
  constructor
  · rw [eq]; rfl
  · intro _ h; simp [eq] at h

theorem signature (test : Test) :
    abiKind? (entry test).type = .ok (some .tobject) ∧
    declarationParameterKinds? (program test) (entry test) = some #[.tagged,.tagged] ∧
    effectiveDeclarationResultKind? (entry test) = some .tobject ∧
    letValueKind (binder test) = .ok .tobject := by
  cases test <;> cbv

/-! Identify the actual selected export and the two ABI rows. -/

def bindings : LocalKinds := [(x,.tagged),(y,.tagged),(out,.tobject)]

abbrev Row (test : Test) (ctx : Fir.Wasm.Context) (sym : Fir.Wasm.Module)
    (fn : Fir.Wasm.Function) (target : FirTalos.AdaptedModule) :=
  ConcreteGeneratedInternalDeclaration (program test) (entry test) ctx (code test) sym fn target

abbrev Export (test : Test) (ctx : Fir.Wasm.Context) (sym : Fir.Wasm.Module)
    (fn : Fir.Wasm.Function) (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) :=
  ConcreteSupportedExport (program test) ctx (code test) sym fn target hosts name.toString

theorem locals (spec : Export test ctx sym fn target hosts)
    (declEq : spec.sourceDeclaration = entry test) : ctx.localKinds = bindings := by
  obtain ⟨row⟩ := spec.loweredInternalDeclaration
  have params : row.paramLocals = [(y,.tagged),(x,.tagged)] :=
    Except.ok.inj (row.paramsAdded.symm.trans (by rw [declEq]; cases test <;> cbv))
  have raw : row.rawBodyLocals = [(out,.tobject)] :=
    Except.ok.inj (row.localsCollected.symm.trans (by cases test <;> cbv))
  have refined : row.bodyLocals = [(out,.tobject)] := by
    have eq := row.localsRefined
    rw [raw] at eq
    exact Except.ok.inj (eq.symm.trans (by cases test <;> cbv))
  rw [spec.localKindsExact, row.sourceFunctionEq, params, refined]
  rfl

theorem compiled (test : Test) :
    ∃ sym target hosts ctx fn,
      lowerSupported (program test) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∃ row : Row test ctx sym fn target, ∃ spec : Export test ctx sym fn target hosts,
        spec.targetFunction = row.targetFunction ∧ spec.sourceResultKind = .tobject ∧
        ctx.localKinds = bindings := by
  obtain ⟨supported, sym, target, hosts, low, valid, ad, res⟩ := compiler test
  have found : (program test).findDecl? (entry test).name = some (entry test) := rfl
  have body : (entry test).value = .code (code test) := rfl
  obtain ⟨rootCtx, _, root, caches, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported low).mp supported)
    low ad res found body (signature test).1
  obtain ⟨ctx, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
    (caller := rootCtx) root.contextProgram caches root.programNamesUnique
    low ad found body (signature test).1
  let spec : Export test ctx sym fn target hosts :=
    { row.toSupportedFunction root with exported := row.canonicalExport root.programNamesUnique low ad }
  refine ⟨_,_,_,_,_,low,valid,ad,res,row,spec,rfl,?_,locals spec rfl⟩
  exact Option.some.inj (spec.sourceResultSelected.symm.trans (signature test).2.2.1)

def gets (test : Test) : List Fir.Wasm.Instruction :=
  (operands test (.localGet x) (.localGet y)).toList

def kinds (test : Test) (k : AbiKind) := operands test k k

theorem compiledArgs (programEq : ctx.program = program test) (localEq : ctx.localKinds = bindings) :
    compileArgs ctx (args test) = .ok (gets test, kinds test .tagged) ∧
    compileDeclarationArguments ctx (foreign test) (args test) = .ok (gets test, kinds test .tagged) ∧
    getLocal ctx out = .ok (.localGet out,.tobject) := by
  cases ctx
  simp only at programEq localEq
  subst_vars
  cases test <;> cbv

theorem strict (test : Test) :
    kindsRefine (kinds test .tagged) (kinds test .tobject) = true ∧
    kinds test .tobject ≠ kinds test .tagged ∧
    ExternalTypes.signature {
      params := (foreign test).params.map (·.type)
      result := (foreign test).type } =
      .ok {params := kinds test .tobject, results := #[.tobject]} := by
  cases test <;> cbv <;> simp

/-! The generated module has one import, a single local and a straight-line call. -/

def body (test : Test) : Wasm.Program :=
  (operands test (.localGet 0) (.localGet 1)).toList ++ [.call 0,.localSet 2,.localGet 2,.ret]

def physical (test : Test) : Wasm.Module :=
  { funcs := [{ params := [.i32,.i32], locals := [.i32], results := [.i32], body := body test }]
    imports := [{ module := "lean.extern", name := (symbol test).toString, params := (operands test .i32 .i32).toList, results := [.i32] }]
    exports := [{ name := name.toString, funcIdx := 1 }] }

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem layout (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) :
    target.wasmModule = physical test := by
  have shape : (((lowerSupported (program test)).toOption.bind fun s =>
      (FirTalos.adapt s).toOption).map (·.wasmModule)) = some (physical test) := by
    cases test <;> cbv
  rw [low] at shape
  change (FirTalos.adapt sym).toOption.map (·.wasmModule) = some (physical test) at shape
  rw [ad] at shape
  exact Option.some.inj shape

/-! Recover the concrete host from the metadata retained by lowering. -/

def operation (test : Test) : FirTalos.ExternalOperation :=
  { name := symbol test
    paramTypes := (foreign test).params.map (·.type)
    resultType := (foreign test).type
    signature := { params := kinds test .tobject, results := #[.tobject] } }

def imported (test : Test) : Fir.Wasm.Import :=
  { key := .external (symbol test)
    moduleName := "lean.extern"
    itemName := (symbol test).toString
    signature := (operation test).signature
    externalTypes? := some { params := (operation test).paramTypes, result := (operation test).resultType } }

theorem installed (low : lowerSupported (program test) = .ok sym)
    (resolved : resolveHosts sym = .ok hosts) :
    hosts.env.funcs[0]? = some (externalFn (operation test) .tobject) := by
  have shape : ((lowerSupported (program test)).toOption.map (·.imports)) = some #[imported test] := by
    cases test <;> cbv
  rw [low] at shape
  have imports : sym.imports = #[imported test] := Option.some.inj shape
  obtain ⟨types, kind, host, typesEq, signature, _, found, selected⟩ :=
    resolveHosts_external_at (index := 0) (sourceImport := imported test)
      resolved (by simp [imports]) (show (imported test).key = .external (symbol test) from rfl)
  simp only [imported, Option.some.injEq] at typesEq
  subst types
  simp only [imported, operation, Array.singleton_inj] at signature
  subst kind
  simp [ResolvedHosts.env, List.getElem?_map, found, selected, imported, operation]

end FirBlueprint.Targets.TaggedCalls

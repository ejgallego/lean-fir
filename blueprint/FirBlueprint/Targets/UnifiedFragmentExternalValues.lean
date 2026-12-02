import FirBlueprint.Targets.UnifiedFragmentValues

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets (NatArgument)

namespace FirBlueprint.Targets.UnifiedFragment

open private abiOfUnified from FirBlueprint.Targets.UnifiedFragmentLowering
open private natRequest from FirBlueprint.Targets.UnifiedFragmentExecution
open private FirBlueprint.Targets.ScalarFragment.scalarObjectOperand from FirBlueprint.Targets.ScalarFragmentUniversalPreservation

private theorem externalKinds {program entry decl data op actual}
    (src : UnifiedProgram program entry) (mem : decl ∈ program.decls.toList)
    (external : decl.value = .extern data) (name : NatOperation.ofName decl.name = some op)
    (matchDecl : ExternalOperationMatchesDeclaration actual decl) :
    declarationParameterKinds? program decl = some #[.tobject, .tobject] ∧
    effectiveDeclarationResultKind? decl = some op.resultKind ∧
    actual.signature = ⟨#[.tobject, .tobject], #[op.resultKind]⟩ := by
  have check := src.declarations _ mem
  rw [checkUnifiedDecl, Bool.and_eq_true] at check
  have h := check.2
  cases result : unifiedAbi? decl.type with
  | none => simp [result] at h
  | some k =>
    simp only [result, Option.any_some, external, name, Option.map_some, beq_iff_eq,
      Option.some.injEq, Bool.and_eq_true] at h
    obtain ⟨rfl, ps⟩ := h
    have size := congrArg Array.size ps
    have len : decl.params.toList.length = 2 := by simpa using size
    have pair := congrArg List.toArray (List.eq_getElem_of_length_eq_two _ len)
    have ⟨l, r, eq⟩ : ∃ l r, decl.params = #[l,r] := ⟨_, _, by simpa using pair⟩
    rw [eq] at ps
    have lr : [unifiedAbi? l.type, unifiedAbi? r.type] = [some .tobject, some .tobject] := by
      simpa [Function.comp_def] using congrArg Array.toList ps
    simp only [List.cons.injEq, and_true] at lr
    have sig := matchDecl.signature
    refine ⟨?_, ?_, ?_⟩
    · simp [declarationParameterKinds?, declarationParamKind?, eq, erasedOnlyParameter, external,
        abiOfUnified lr.1, abiOfUnified lr.2]
    · cases op <;> simp [effectiveDeclarationResultKind?, external, abiOfUnified result, NatOperation.resultKind]
    · simpa [ExternalTypes.signature, resultKinds, eq, abiOfUnified lr.1, abiOfUnified lr.2, abiOfUnified result,
        Bind.bind, Except.bind, pure, Except.pure] using sig.symm

theorem ValueRun.naturalExternal {program entry ctx scope decl targetDecl args declared kind symbolic fn labels
    tape code runtime env st ls w leftV rightV left right reserve op data target hosts}
    (src : UnifiedProgram program entry) (ctxProg : ctx.program = program)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (found : program.findDecl? targetDecl.name = some targetDecl)
    (binder : decl.value = .fap targetDecl.name args) (ann : unifiedAbi? decl.type = some declared)
    (admit : checkLet program scope declared decl.value = true) (chosen : supportedLetDeclKind? program scope decl = some kind)
    (compiled : compileLetValue ctx decl = .ok tape) (adapted : instructions symbolic fn labels tape = .ok code)
    (evaluated : evalArgs env args = .ok #[leftV,rightV])
    (external : targetDecl.value = .extern data) (name : NatOperation.ofName targetDecl.name = some op)
    (leftArg : NatArgument runtime leftV left) (rightArg : NatArgument runtime rightV right)
    (calls : ConcreteExternalCallsAligned program symbolic target hosts) (valid : hosts.env.Satisfies target.wasmModule hosts.spec)
    (state : ExecutionState natProvider runtime st w (naturalBytes (NatOperation.evaluate op left right) + reserve))
    (frame : LocalFrame fn w env ls) :
    ValueRun target.wasmModule hosts code st ls w
      (semanticExternalRuntimeAfter (natRequest targetDecl leftV rightV) runtime (naturalResponse runtime (NatOperation.evaluate op left right)))
      kind (naturalResponse runtime (NatOperation.evaluate op left right)).value reserve := by
  have mem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  obtain ⟨ps, _, _, _, psEq, res, idx, rfl, ready, prs⟩ := namedCallArguments src ctxProg layout align mem
    found binder ann admit chosen compiled adapted evaluated ⟨state.related, state.clear, frame.related⟩
  obtain ⟨actual, rk, imp, nm, matched, rkEq, im, hi, contract, paramCount, resultCount⟩ := calls found ⟨_, external⟩ idx
  obtain ⟨p, q, sig⟩ := externalKinds src mem external name matched
  obtain rfl := Option.some.inj (psEq.symm.trans p)
  obtain rfl := Option.some.inj (res.symm.trans q)
  have eq : rk = op.resultKind := by simpa [sig] using congrArg Array.toList rkEq.symm
  subst rk
  cases prs with | cons a rest =>
    cases rest with | cons b last =>
      cases last
      obtain ⟨l, rfl, lrel⟩ := FirBlueprint.Targets.ScalarFragment.scalarObjectOperand a
      obtain ⟨r, rfl, rrel⟩ := FirBlueprint.Targets.ScalarFragment.scalarObjectOperand b
      have request : actual.request #[leftV,rightV] = natRequest targetDecl leftV rightV := by
        simp [FirTalos.ExternalOperation.request, natRequest, matched.name, matched.paramTypes, matched.resultType]
      obtain ⟨_, _, _, ext, ran, next, repr⟩ := naturalExternalHostStep actual (nm ▸ name)
        (by simpa [sig] using matched.paramTypesSize) (congrArg Signature.params sig) state lrel rrel leftArg rightArg
      rw [request] at next
      exact ValueRun.host ready frame.empty im valid hi contract (by simpa [sig] using paramCount) resultCount
        ran ext next (physicalOfLane_related repr)

end FirBlueprint.Targets.UnifiedFragment

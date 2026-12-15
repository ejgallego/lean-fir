import FirBlueprint.Targets.ObjectBoundaryKinds

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem abiValueKind?_receiver (b : Bool) :
    abiValueKind? (receiver b) = some (kind b) := by
  cases b <;> rfl

private theorem target_addParams (s : Shape) :
    addSupportedDeclarationParams? s.source s.target =
      some [(y, kind s.taggedParam), (x, .tobject)] := by
  cases s with
  | mk tp tb =>
    cases tp <;> cases tb <;> cbv

private theorem caller_addParams (s : Shape) :
    addSupportedDeclarationParams? s.source s.caller =
      some [(p, .tobject), (u, .tobject)] := by
  cases s with
  | mk tp tb =>
    cases tp <;> cases tb <;> cbv

private theorem target_supportedDecl (s : Shape) :
    supportedDecl s.source s.target = true := by
  have hVal : s.target.value = .code (.return y) := rfl
  simp only [supportedDecl, hVal, target_addParams, target_effectiveDeclarationResultKind?]
  cases s with
  | mk tp _ =>
    cases tp <;> cbv

private theorem caller_supportedCode (s : Shape) :
    supportedCode s.source [(p, .tobject), (u, .tobject)]
      (some (kind s.taggedBinder)) s.code = true := by
  have hCapture :
      supportedLetDeclKind? s.source [(p, .tobject), (u, .tobject)] capture = some .tobject := by
    have hFind : s.source.findDecl? `project = some s.target := rfl
    have hArgs :
        (#[LCNF.Arg.fvar u].mapM (supportedArgKind? [(p, .tobject), (u, .tobject)])) =
          some #[.tobject] := by
      simp [supportedArgKind?, findLocalKind?, u, p]
    simp only [supportedLetDeclKind?, capture, letDecl, ty, abiValueKind?, abiKind?_tobject,
      supportedPartialApply, hFind, hArgs, target_declarationParameterKinds?]
    cases s with
    | mk tp _ =>
      cases tp <;> cbv
  have hCall :
      supportedLetDeclKind? s.source [(c, .tobject), (p, .tobject), (u, .tobject)] s.call =
        some (kind s.taggedBinder) := by
    have hCand :
        (compileClosureCandidateAt c c (kind s.taggedBinder) [] #[.tobject]
          s.target #[.tobject, kind s.taggedParam] 0).isSome = true := by
      cases s with
      | mk tp tb =>
        cases tp <;> cases tb <;> cbv
    have hProj :
        (match declarationParameterKinds? s.source s.target with
        | some paramKinds =>
            #[AbiKind.tobject].size <= paramKinds.size &&
              (List.range (paramKinds.size - #[AbiKind.tobject].size + 1)).any fun fixed =>
                (compileClosureCandidateAt c c (kind s.taggedBinder) [] #[.tobject]
                  s.target paramKinds fixed).isSome
        | none => false) = true := by
      rw [target_declarationParameterKinds?]
      simp [List.range_succ, hCand]
    have hAny :
        (s.source.decls.any fun d =>
          match declarationParameterKinds? s.source d with
          | some paramKinds =>
              #[AbiKind.tobject].size <= paramKinds.size &&
                (List.range (paramKinds.size - #[AbiKind.tobject].size + 1)).any fun fixed =>
                  (compileClosureCandidateAt c c (kind s.taggedBinder) [] #[.tobject]
                    d paramKinds fixed).isSome
          | none => false) = true := by
      refine Array.any_eq_true'.mpr ⟨s.target, ?_, hProj⟩
      simp [source]
    have hFindC :
        findLocalKind? [(c, .tobject), (p, .tobject), (u, .tobject)] c = some .tobject := rfl
    have hArgs :
        (#[LCNF.Arg.fvar p].mapM
          (supportedArgKind? [(c, .tobject), (p, .tobject), (u, .tobject)])) =
          some #[.tobject] := by
      simp [supportedArgKind?, findLocalKind?, c, p]
    have hNonEmpty : (#[(.fvar p : LCNF.Arg .impure)]).isEmpty = false := rfl
    simp only [supportedLetDeclKind?, call, letDecl, abiValueKind?_receiver,
      Bind.bind, Option.bind, supportedClosureCall, hFindC, hArgs, hNonEmpty,
      Bool.false_eq_true, ↓reduceIte, AbiKind.isObjectLike, Bool.true_and]
    exact ite_eq_left hAny
  unfold supportedCode code
  rw [supportedCodeWithJoins, hCapture]
  dsimp only [capture, letDecl]
  have hInsertC :
      insertLocal [(p, .tobject), (u, .tobject)] c .tobject =
        [(c, .tobject), (p, .tobject), (u, .tobject)] := rfl
  rw [hInsertC, supportedCodeWithJoins, hCall]
  dsimp only [call, letDecl]
  have hInsertR :
      insertLocal [(c, .tobject), (p, .tobject), (u, .tobject)] r (kind s.taggedBinder) =
        [(r, kind s.taggedBinder), (c, .tobject), (p, .tobject), (u, .tobject)] := rfl
  rw [hInsertR]
  unfold supportedCodeWithJoins
  cases s with
  | mk _ tb =>
    cases tb <;> cbv

private theorem caller_supportedDecl (s : Shape) :
    supportedDecl s.source s.caller = true := by
  have hVal : s.caller.value = .code s.code := rfl
  simp only [supportedDecl, hVal, caller_addParams, caller_effectiveDeclarationResultKind?, caller_supportedCode]
  cases s with
  | mk _ tb =>
    cases tb <;> cbv

private theorem target_reuseSafe :
    reuseCapacitySafeCode [] (.return y) = true := by
  rw [reuseCapacitySafeCode]

private theorem caller_reuseSafe (s : Shape) :
    reuseCapacitySafeCode [] s.code = true := by
  cases s with
  | mk _ tb =>
    cases tb <;> cbv

private theorem target_valid (s : Shape) :
    validateSupportedDecl s.source s.target = .ok () := by
  have hVal : s.target.value = .code (.return y) := rfl
  simp only [validateSupportedDecl, hVal, target_supportedDecl, target_reuseSafe]
  rfl

private theorem caller_valid (s : Shape) :
    validateSupportedDecl s.source s.caller = .ok () := by
  have hVal : s.caller.value = .code s.code := rfl
  simp only [validateSupportedDecl, hVal, caller_supportedDecl, caller_reuseSafe]
  rfl

private theorem closureFlowSafe (s : Shape) :
    closureFlowSafeProgram s.source = true := by
  have hDecls : s.source.decls = #[s.target, s.caller] := rfl
  have hTarget : closureFlowSafeCode s.source [] (.return y) = true := by
    simp
  have hCaller : closureFlowSafeCode s.source [] s.code = true := by
    unfold code
    rw [closureFlowSafeCode_let]
    have hSafeCap : closureApplicationSafe [] capture.value = true := rfl
    have hShapeCap :
        closureResultShape? s.source [] capture.value =
          some { function := `project, arity := 2, fixed := 1 } := by
      have hFind : s.source.findDecl? `project = some s.target := rfl
      have hSize : s.target.params.size = 2 := rfl
      simp [closureResultShape?, capture, letDecl, hFind, hSize]
    rw [hSafeCap, hShapeCap, Bool.true_and, closureFlowSafeCode_let]
    have hSafeCall :
        closureApplicationSafe
          (insertClosureShape [] capture.fvarId
            (some { function := `project, arity := 2, fixed := 1 }))
          s.call.value = true := rfl
    rw [hSafeCall, Bool.true_and]
    simp
  rw [closureFlowSafeProgram_iff, hDecls]
  intro d hd
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact hTarget
  · exact hCaller

/-- All four parameter/binder tagging shapes pass the supported-fragment
validator. -/
theorem validated (s : Shape) : validateSupported s.source = .ok () := by
  have hDecls : s.source.decls = #[s.target, s.caller] := rfl
  rw [validateSupported, hDecls]
  simp [Array.forM, Array.foldlM, Array.foldlM.loop, target_valid, caller_valid,
    Bind.bind, Except.bind, pure, Except.pure]

/-- All four parameter/binder tagging shapes satisfy `WasmSupported`. -/
theorem supported (s : Shape) : WasmSupported s.source := by
  have hDecls : s.source.decls = #[s.target, s.caller] := rfl
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true]
  refine ⟨⟨?_, closureFlowSafe s⟩, ?_⟩
  · rw [hDecls, Array.all_eq_true']
    intro d hd
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact target_supportedDecl s
    · exact caller_supportedDecl s
  · rw [reuseCapacitySafeProgram, hDecls, Array.all_eq_true']
    intro d hd
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact target_reuseSafe
    · exact caller_reuseSafe s

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

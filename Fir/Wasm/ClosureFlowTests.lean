module

public import Fir.Wasm.WellFormed
public import Fir.LeanIR.InterpreterExamples
public import Fir.Compiler.LCNF.Reify
public import Fir.Validation.Corpus

/-! Regression proofs for the total production closure-flow traversal.
These are kernel checks, not native decisions or a semantic soundness theorem
for closure analysis. The actual capture test uses the production reifier. -/

@[expose] public section

namespace Fir.Wasm.ClosureFlowTests

open Lean Lean.Compiler Elab Command
open Fir.LeanIR.InterpreterExamples

example (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes)
    (object : FVarId) (arg : LCNF.Arg .impure) (continuation : LCNF.Code .impure) :
    closureFlowSafeCode program shapes (.oset object 0 arg continuation) =
      closureFlowSafeCode program shapes continuation := by
  rw [closureFlowSafeCode]

example (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes)
    (object value : FVarId) (continuation : LCNF.Code .impure) :
    closureFlowSafeCode program shapes (.uset object 0 value continuation) =
      closureFlowSafeCode program shapes continuation := by
  rw [closureFlowSafeCode]

example (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes)
    (object value : FVarId) (continuation : LCNF.Code .impure) :
    closureFlowSafeCode program shapes
        (.sset object 0 0 value LCNF.ImpureType.uint8 continuation) =
      closureFlowSafeCode program shapes continuation := by
  rw [closureFlowSafeCode]

example (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes)
    (object : FVarId) (continuation : LCNF.Code .impure) :
    closureFlowSafeCode program shapes (.setTag object 7 continuation) =
      closureFlowSafeCode program shapes continuation := by
  rw [closureFlowSafeCode]

example (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes)
    (object : FVarId) (continuation : LCNF.Code .impure) :
    closureFlowSafeCode program shapes (.inc object 1 true false continuation) =
      closureFlowSafeCode program shapes continuation := by
  rw [closureFlowSafeCode]

example (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes)
    (object : FVarId) (continuation : LCNF.Code .impure) :
    closureFlowSafeCode program shapes (.dec object 1 true false none continuation) =
      closureFlowSafeCode program shapes continuation := by
  rw [closureFlowSafeCode]

example (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes)
    (object : FVarId) (continuation : LCNF.Code .impure) :
    closureFlowSafeCode program shapes (.del object continuation) =
      closureFlowSafeCode program shapes continuation := by
  rw [closureFlowSafeCode]

/-- Unknown closure provenance must still be rejected, even for an empty
application argument array. -/
theorem unknownClosureRejected (program : Fir.LeanIR.ImpureProgram) :
    closureFlowSafeCode program []
      (.let (letDecl x objType (.fvar p #[])) (.return x)) = false := by
  rw [closureFlowSafeCode_let]
  simp [closureApplicationSafe, letDecl, findClosureShape?]

/-- A tracked closure with one argument remaining cannot consume two. -/
theorem oversaturatedClosureRejected (program : Fir.LeanIR.ImpureProgram) :
    closureFlowSafeCode program [(p, { function := `callee, arity := 1, fixed := 0 })]
      (.let (letDecl x objType (.fvar p #[.erased, .erased])) (.return x)) = false := by
  rw [closureFlowSafeCode_let]
  simp [closureApplicationSafe, letDecl, findClosureShape?]

/-- Join parameters erase stale closure provenance in the join body, while
the surrounding continuation retains its original shape environment. -/
theorem joinParameterShadowing (program : Fir.LeanIR.ImpureProgram) :
    closureFlowSafeCode program [(p, { function := `callee, arity := 1, fixed := 0 })]
      (.jp (.mk j `shadow #[param p] objType
        (.let (letDecl x objType (.fvar p #[])) (.return x))) (.return p)) =
      false := by
  rw [closureFlowSafeCode_jp]
  simp only [LCNF.FunDecl.params, LCNF.FunDecl.value]
  rw [closureFlowSafeCode_let]
  simp [closureApplicationSafe, insertClosureShape, findClosureShape?, param, letDecl]

/-- A rejected default alternative must not disappear behind an earlier
accepted constructor branch. -/
theorem casesRetainRejectedAlternative (program : Fir.LeanIR.ImpureProgram)
    (info : LCNF.CtorInfo) :
    closureFlowSafeCode program []
      (.cases (.mk `T objType p #[
        .ctorAlt info (.return p),
        .default (.let (letDecl x objType (.fvar p #[])) (.return x))])) = false := by
  rw [closureFlowSafeCode_cases]
  simp [LCNF.Cases.alts, closureFlowSafeAlt_default, closureFlowSafeAlt_ctorAlt,
    closureFlowSafeCode_return, closureFlowSafeCode_let,
    closureApplicationSafe, letDecl, findClosureShape?]

run_cmd do
  let captured ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``Fir.Validation.Corpus.Source.idUInt64
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact
    `Fir.Wasm.ClosureFlowTests.identityProgram captured
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    `Fir.Wasm.ClosureFlowTests.identityProgram
    ``Fir.Validation.Corpus.Source.idUInt64
    `Fir.Wasm.ClosureFlowTests.identityDeclaration

/-- The actual production capture's return body now discharges the real
production check by the public equations, with no native/bv/bridge premise. -/
theorem capturedIdentitySafe : closureFlowSafeProgram identityProgram = true := by
  rw [closureFlowSafeProgram_singleton_code identityProgram identityDeclaration rfl
    (.return (identityDeclaration.params[0]!).fvarId) rfl]
  exact closureFlowSafeCode_return _ _ _

end Fir.Wasm.ClosureFlowTests

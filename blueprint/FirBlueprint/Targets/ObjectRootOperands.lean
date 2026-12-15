import FirBlueprint.Targets.ObjectBoundaryReached
import FirBlueprint.Targets.PairEntryBudget
import FirBlueprint.Targets.PipelineStack
import FirBlueprint.Targets.UnifiedFragmentFunctions

/-! Physical root operands and exact entry local reads for any generated
`ConcreteGeneratedInternalDeclaration` of `s.source`'s `s.caller` (`main`)
declaration at an arbitrary symbolic module `sym`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

variable (s : Shape)

/-- For any generated internal declaration row of `s.caller` (in particular at
`fn = s.callerRow`), the lowered parameter bindings place `u` at slot `0` and
`p` at slot `1`, both typed as `.tobject`, with exact `getLocal` witnesses and
target parameter arity `2`. -/
theorem rootSlots
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {target : AdaptedModule}
    (row : ConcreteGeneratedInternalDeclaration s.source s.caller ctx
      s.code sym fn target) :
    fn.params.toList = [(u, .tobject), (p, .tobject)] ∧
    findFVar? (functionBindings fn) u = some 0 ∧
    (functionBindings fn)[0]?.map Prod.snd = some .tobject ∧
    getLocal ctx u = .ok (.localGet u, .tobject) ∧
    findFVar? (functionBindings fn) p = some 1 ∧
    (functionBindings fn)[1]?.map Prod.snd = some .tobject ∧
    getLocal ctx p = .ok (.localGet p, .tobject) ∧
    row.targetFunction.numParams = 2 := by
  have hParams : fn.params.toList = [(u, .tobject), (p, .tobject)] := by
    simpa [caller, decl, param] using
      row.sourceParameterBindings s.caller_declarationParameterKinds?
  have hBindings : functionBindings fn = (u, .tobject) :: (p, .tobject) :: fn.locals.toList := by
    simp [functionBindings, hParams]
  have hSlotU : findFVar? (functionBindings fn) u = some 0 := by
    rw [hBindings]
    simp [findFVar?, u]
  have hSlotP : findFVar? (functionBindings fn) p = some 1 := by
    rw [hBindings]
    simp [findFVar?, u, p]
  have hKindU : (functionBindings fn)[0]?.map Prod.snd = some .tobject := by
    rw [hBindings]
    rfl
  have hKindP : (functionBindings fn)[1]?.map Prod.snd = some .tobject := by
    rw [hBindings]
    rfl
  have hGetU : getLocal ctx u = .ok (.localGet u, .tobject) := by
    simp [getLocal, row.localKindsExact, hBindings, findLocalKind?, u]
  have hGetP : getLocal ctx p = .ok (.localGet p, .tobject) := by
    simp [getLocal, row.localKindsExact, hBindings, findLocalKind?, u, p]
  have hSig := function_preserves_signature row.functionAdapted
  have hNumParams : row.targetFunction.numParams = 2 := by
    simp [Wasm.Function.numParams, hSig.1, hParams]
  exact ⟨hParams, hSlotU, hKindU, hGetU, hSlotP, hKindP, hGetP, hNumParams⟩

/-- Physical entry operands and exact local reads for any generated
`ConcreteGeneratedInternalDeclaration` of `s.caller` (in particular at
`fn = s.callerRow`) at any symbolic module `sym` and any immediate-admissible
`a`, `b`.

Proves:
1. exact `bindParams` to `(pair a b).parameters`;
2. `ConstructorArgumentsRelated` at
   `initialWitness sym.closureDispatch sym.closureDescriptors` on two
   `.tobject` lanes and the reversed parameter stack `(pair a b).inputs.reverse`;
3. `LocalFrame`, parameter arity `(pair a b).inputs.length = row.targetFunction.numParams`,
   and exact target local reads of `u` (slot `0`) and `p` (slot `1`) as encoded
   payloads at `row.targetFunction.toLocals (pair a b).inputs.reverse`. -/
theorem rootOperands
    (a b : UInt64)
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {target : AdaptedModule}
    (row : ConcreteGeneratedInternalDeclaration s.source s.caller ctx
      s.code sym fn target)
    (ha : a.toNat ≤ maxImmediatePayload)
    (hb : b.toNat ≤ maxImmediatePayload) :
    let w := initialWitness sym.closureDispatch sym.closureDescriptors
    let wa : UInt32 := UInt32.ofNat (a.toNat * 2 + 1)
    let wb : UInt32 := UInt32.ofNat (b.toNat * 2 + 1)
    let locals : Wasm.Locals := row.targetFunction.toLocals (pair a b).inputs.reverse
    bindParams s.caller.params (pair a b).args = .ok (pair a b).parameters ∧
    (pair a b).inputs.reverse = [.i32 wa, .i32 wb] ∧
    ConstructorArgumentsRelated w [.tobject, .tobject]
      (pair a b).inputs.reverse (pair a b).args.toList ∧
    LocalFrame fn w (pair a b).parameters locals ∧
    (pair a b).inputs.length = row.targetFunction.numParams ∧
    findFVar? (functionBindings fn) u = some 0 ∧
    (functionBindings fn)[0]?.map Prod.snd = some .tobject ∧
    locals.get 0 = some (.i32 wa) ∧
    PhysicalValueRel w .tobject (.i32 wa) (pair a b).left ∧
    findFVar? (functionBindings fn) p = some 1 ∧
    (functionBindings fn)[1]?.map Prod.snd = some .tobject ∧
    locals.get 1 = some (.i32 wb) ∧
    PhysicalValueRel w .tobject (.i32 wb) (pair a b).right := by
  dsimp only
  obtain ⟨hRev, _, hArgs, hStack, hBind, _, _, _⟩ :=
    projection_two_inputs sym (p₁ := param u ty) (p₂ := param p ty) (by decide) a b ha hb
  obtain ⟨_, hSlotU, hKindU, _, hSlotP, hKindP, _, hNumParams⟩ := s.rootSlots row
  obtain ⟨hFrame, _⟩ :=
    generatedEntryFrame row s.caller_declarationParameterKinds? hBind hStack
  have hPointwise :
      PhysicalValueRel (initialWitness sym.closureDispatch sym.closureDescriptors)
          .tobject (.i32 (UInt32.ofNat (a.toNat * 2 + 1))) (pair a b).left ∧
        PhysicalValueRel (initialWitness sym.closureDispatch sym.closureDescriptors)
          .tobject (.i32 (UInt32.ofNat (b.toNat * 2 + 1))) (pair a b).right := by
    cases hArgs with
    | cons hLeft hRest =>
      cases hRest with
      | cons hRight _ => exact ⟨hLeft, hRight⟩
  have hReadU :
      (row.targetFunction.toLocals (pair a b).inputs.reverse).get 0 =
        some (.i32 (UInt32.ofNat (a.toNat * 2 + 1))) := by
    simp [Wasm.Locals.get, Wasm.Function.toLocals, Invocation.inputs, pair]
  have hReadP :
      (row.targetFunction.toLocals (pair a b).inputs.reverse).get 1 =
        some (.i32 (UInt32.ofNat (b.toNat * 2 + 1))) := by
    simp [Wasm.Locals.get, Wasm.Function.toLocals, Invocation.inputs, pair]
  have hArity : (pair a b).inputs.length = row.targetFunction.numParams := by
    simpa [Invocation.inputs, pair] using hNumParams.symm
  exact ⟨hBind, hRev, hStack, hFrame, hArity,
    hSlotU, hKindU, hReadU, hPointwise.1, hSlotP, hKindP, hReadP, hPointwise.2⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

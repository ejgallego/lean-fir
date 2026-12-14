import FirBlueprint.Targets.PairKinds
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PipelineStack
import FirBlueprint.Targets.UnifiedFragmentFunctions

/-! Physical root operands and exact entry local reads for any generated
`ConcreteGeneratedInternalDeclaration` of `q.source`'s `main` declaration at
an arbitrary symbolic module `sym`. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation


variable (q : Invocation)

/-- For any generated internal declaration row of `entry q.steps`, the lowered
parameter bindings place `u` at slot `0` and `p` at slot `1`, both typed as
`.tobject`, without assuming `fn = entryRow q.steps`. -/
theorem rootSlots
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {target : AdaptedModule}
    (row : ConcreteGeneratedInternalDeclaration q.source (entry q.steps) ctx
      (body q.steps) sym fn target) :
    fn.params.toList = [(u, .tobject), (p, .tobject)] ∧
    findFVar? (functionBindings fn) u = some 0 ∧
    (functionBindings fn)[0]?.map Prod.snd = some .tobject ∧
    getLocal ctx u = .ok (.localGet u, .tobject) ∧
    findFVar? (functionBindings fn) p = some 1 ∧
    (functionBindings fn)[1]?.map Prod.snd = some .tobject ∧
    getLocal ctx p = .ok (.localGet p, .tobject) ∧
    row.targetFunction.numParams = 2 := by
  have hParams : fn.params.toList = [(u, .tobject), (p, .tobject)] := by
    simpa [entry, decl, param] using row.sourceParameterBindings (entry_declarationParameterKinds? q.first q.steps)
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
`ConcreteGeneratedInternalDeclaration` of `entry q.steps` at any symbolic
module `sym` and any immediate-admissible `q.a`, `q.b`.

Proves:
1. exact `bindParams` to `q.parameters`;
2. `ConstructorArgumentsRelated` at `initialWitness sym.closureDispatch sym.closureDescriptors`
   on two `.tobject` lanes and the reversed parameter stack `inputs.reverse`;
3. `LocalFrame`, parameter arity, and exact target local reads of `u` (slot `0`)
   and `p` (slot `1`) as encoded payloads at `row.targetFunction.toLocals inputs.reverse`. -/
theorem rootOperands
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {target : AdaptedModule}
    (row : ConcreteGeneratedInternalDeclaration q.source (entry q.steps) ctx
      (body q.steps) sym fn target)
    (ha : q.a.toNat ≤ maxImmediatePayload)
    (hb : q.b.toNat ≤ maxImmediatePayload) :
    let w := initialWitness sym.closureDispatch sym.closureDescriptors
    let wa : UInt32 := UInt32.ofNat (q.a.toNat * 2 + 1)
    let wb : UInt32 := UInt32.ofNat (q.b.toNat * 2 + 1)
    let inputs : List Wasm.Value := [.i32 wb, .i32 wa]
    let locals : Wasm.Locals := row.targetFunction.toLocals inputs.reverse
    bindParams (entry q.steps).params q.args = .ok q.parameters ∧
    inputs.reverse = [.i32 wa, .i32 wb] ∧
    ConstructorArgumentsRelated w [.tobject, .tobject] inputs.reverse q.args.toList ∧
    LocalFrame fn w q.parameters locals ∧
    inputs.length = row.targetFunction.numParams ∧
    findFVar? (functionBindings fn) u = some 0 ∧
    (functionBindings fn)[0]?.map Prod.snd = some .tobject ∧
    locals.get 0 = some (.i32 wa) ∧
    PhysicalValueRel w .tobject (.i32 wa) q.left ∧
    findFVar? (functionBindings fn) p = some 1 ∧
    (functionBindings fn)[1]?.map Prod.snd = some .tobject ∧
    locals.get 1 = some (.i32 wb) ∧
    PhysicalValueRel w .tobject (.i32 wb) q.right := by
  dsimp only
  obtain ⟨hRev, _, hArgs, hStack, hBind, _, _, _⟩ :=
    projection_two_inputs sym (p₁ := param u ty) (p₂ := param p ty) (by decide) q.a q.b ha hb
  obtain ⟨_, hSlotU, hKindU, _, hSlotP, hKindP, _, hNumParams⟩ := q.rootSlots row
  obtain ⟨hFrame, _⟩ := generatedEntryFrame row (entry_declarationParameterKinds? q.first q.steps) hBind hStack
  have hPointwise :
      PhysicalValueRel (initialWitness sym.closureDispatch sym.closureDescriptors)
          .tobject (.i32 (UInt32.ofNat (q.a.toNat * 2 + 1))) q.left ∧
        PhysicalValueRel (initialWitness sym.closureDispatch sym.closureDescriptors)
          .tobject (.i32 (UInt32.ofNat (q.b.toNat * 2 + 1))) q.right := by
    cases hArgs with
    | cons hLeft hRest =>
      cases hRest with
      | cons hRight _ => exact ⟨hLeft, hRight⟩
  have hReadU :
      (row.targetFunction.toLocals
        ([Wasm.Value.i32 (UInt32.ofNat (q.b.toNat * 2 + 1)),
          Wasm.Value.i32 (UInt32.ofNat (q.a.toNat * 2 + 1))]).reverse).get 0 =
        some (.i32 (UInt32.ofNat (q.a.toNat * 2 + 1))) := by
    simp [Wasm.Locals.get, Wasm.Function.toLocals]
  have hReadP :
      (row.targetFunction.toLocals
        ([Wasm.Value.i32 (UInt32.ofNat (q.b.toNat * 2 + 1)),
          Wasm.Value.i32 (UInt32.ofNat (q.a.toNat * 2 + 1))]).reverse).get 1 =
        some (.i32 (UInt32.ofNat (q.b.toNat * 2 + 1))) := by
    simp [Wasm.Locals.get, Wasm.Function.toLocals]
  exact ⟨hBind, hRev, hStack, hFrame, by simpa using hNumParams.symm,
    hSlotU, hKindU, hReadU, hPointwise.1, hSlotP, hKindP, hReadP, hPointwise.2⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

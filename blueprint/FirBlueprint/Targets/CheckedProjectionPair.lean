import FirBlueprint.Targets.CheckedProjectionReturn
import FirBlueprint.Targets.PipelineStack
import FirBlueprint.Targets.PipelineFlow
import FirBlueprint.Targets.PipelineForwarding
import FirBlueprint.Targets.PipelineSelect
import FirBlueprint.Targets.PipelineLiveParam

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension


private theorem pair_parameters
    {program : Fir.LeanIR.ImpureProgram} {entry target : LCNF.Decl .impure}
    {pap decl : LCNF.LetDecl .impure} {steps : List (Bool × Nat)} {id : FVarId}
    {p q : LCNF.Param .impure}
    (params : entry.params = #[p, q])
    (pType : p.type = LCNF.ImpureType.tobject)
    (qType : q.type = LCNF.ImpureType.tobject)
    (code : entry.value = .code
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (producer : pap.value = .pap target.name #[.fvar p.fvarId])
    (found : program.findDecl? target.name = some target)
    (body : target.value = .code (.return id))
    (call : decl.value = .fvar pap.fvarId #[.fvar q.fvarId])
    (objects : ∀ t ∈ target.params.toList, t.type = LCNF.ImpureType.tobject) :
    declarationParameterKinds? program entry = some #[.tobject, .tobject] := by
  have hp := declarationParamKind?_pap_rc_apply_return_of_tobject
    code producer found body call objects (param := p) (kind := .tobject) (by rw [pType]; exact abiKind?_tobject)
  have hq := pipelineLiveParam_declarationParamKind? (kind := .tobject) (param := q) (program := program)
    code call (by simp) (by rw [qType]; exact abiKind?_tobject)
  unfold declarationParameterKinds?
  simp [params, Array.mapM_eq_mapM_toList, hp, hq]

/-- A two-declaration program closes over the first input, applies the
closure to the second and returns the selected input. The immediate
payloads may vary independently and the caller may leave any stack tail. -/
theorem checked_projection_pair
    {program : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {entry target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {p q x y : LCNF.Param .impure} {steps : List (Bool × Nat)} {owners : Nat}
    (provider : ConcreteExternalImpl) (first : Bool)
    (checked : checkUnifiedCompilation program = .ok compiled)
    (decls : program.decls = #[target, entry])
    (entryFound : program.findDecl? entry.name = some entry)
    (params : entry.params = #[p, q]) (distinct : p.fvarId.name ≠ q.fvarId.name)
    (pType : p.type = LCNF.ImpureType.tobject)
    (qType : q.type = LCNF.ImpureType.tobject)
    (entryCode : entry.value = .code
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (entryType : entry.type = LCNF.ImpureType.tobject)
    (producer : pap.value = .pap target.name #[.fvar p.fvarId])
    (call : decl.value = .fvar pap.fvarId #[.fvar q.fvarId])
    (papType : pap.type = LCNF.ImpureType.tobject)
    (declType : decl.type = LCNF.ImpureType.tobject)
    (targetFound : program.findDecl? target.name = some target)
    (projection : target.value = .code (.return (if first then x.fvarId else y.fvarId)))
    (targetType : target.type = LCNF.ImpureType.tobject)
    (targetParams : target.params = #[x, y]) (separate : x.fvarId.name ≠ y.fvarId.name)
    (xType : x.type = LCNF.ImpureType.tobject)
    (yType : y.type = LCNF.ImpureType.tobject)
    (balance : rcBalance 1 steps = some owners)
    (size : compiled.symbolic.imports.size ≤ UInt32.size)
    (a b : UInt64) (ha : a.toNat ≤ maxImmediatePayload) (hb : b.toNat ≤ maxImmediatePayload) :
    let actuals : Array Value := #[.object (.tagged a), .object (.tagged b)]
    let inputs : List Wasm.Value :=
      [.i32 (UInt32.ofNat (b.toNat * 2 + 1)), .i32 (UInt32.ofNat (a.toNat * 2 + 1))]
    let value : Value := .object (.tagged (if first then a else b))
    let final : RuntimeState :=
      { heap := [(0, { semanticClosureCell target.name 2 #[.object (.tagged a)] with
          rc := owners - 1, live := decide (1 < owners) })]
        nextLocation := 1 }
    ∃ (next : Wasm.Store Host) (nextWitness : RefinementWitness) (physical : Wasm.Value),
      ExecutionState provider final next nextWitness 0 ∧
      PhysicalValueRel nextWitness .tobject physical value ∧
      (∀ externals fuel obs,
        runProgram fuel externals program entry.name actuals = .done obs ↔
          steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
      (∀ externals fuel,
        (∃ state, runProgram fuel externals program entry.name actuals =
          .outOfFuel state) ↔ fuel < steps.length + 8) ∧
      ∀ callerTail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule entry.name.toString
        (initialStore compiled.symbolic compiled.target.wasmModule provider) (inputs ++ callerTail)
        (ExactReturnPost next physical callerTail) := by
  have objects : ∀ t ∈ target.params.toList, t.type = LCNF.ImpureType.tobject := by
    simp [targetParams, xType, yType]
  have targetKinds : ∀ t ∈ target.params, abiKind? t.type = .ok (some .tobject) := by
    intro t ht
    rw [objects t (Array.mem_toList_iff.mpr ht), abiKind?_tobject]
  have known := pair_parameters params pType qType entryCode producer targetFound projection call objects
  have saturated : 1 + 1 = target.params.size := by rw [targetParams]; rfl
  have flow := projection_flow_program (steps := steps) producer targetFound call rfl saturated (by
    intro d mem code eq
    simp [decls] at mem
    rcases mem with rfl | rfl
    · rw [projection] at eq
      cases eq
      exact .inr ⟨_, rfl⟩
    · rw [entryCode] at eq
      cases eq
      exact .inl rfl)
  obtain ⟨_, positive, _, related, bound, capture, supplied, _⟩ :=
    projection_two_inputs compiled.symbolic distinct a b ha hb
  obtain ⟨env, captures, values, bindEq, fresh, evaluated, arguments, value, next, witness, physical,
      projectionResult, state, _, relation, returned, cutoff, exported⟩ :=
    checked_projection_return (entryKind := .tobject) (callKind := .tobject) (reserve := 0)
      (provider := provider) checked flow entryFound entryCode
      (by rw [entryType]; rfl) producer call (by rw [papType]; rfl) (by rw [declType]; rfl)
      (fun _ => rfl) targetFound projection ⟨.tobject, by rw [targetType]; rfl, rfl⟩ rfl
      (object_call_row_fits (by
        intro t ht
        obtain ⟨i, _, rfl⟩ := Array.mem_extract_iff_getElem.mp ht
        exact declarationParamKind?_of_return projection (targetKinds _ (Array.getElem_mem _)))
        (by simp) (by simp) saturated.le)
      saturated known positive related balance
      (by rw [targetParams]; change 2 < UInt32.size; decide) size
      (by rw [show (#[LCNF.Arg.fvar p.fvarId] : Array (LCNF.Arg .impure)).size = 1 from rfl]
          decide)
  have position := projectionResult.position
  rw [params, bound] at bindEq
  cases bindEq
  rw [capture] at evaluated
  cases evaluated
  rw [evalArgs_bind_of_lookup_none _ supplied fresh] at arguments
  cases arguments
  have result : value = .object (.tagged (if first then a else b)) := by
    cases first
    · exact projection_selected_second targetParams separate rfl rfl rfl position
    · exact projection_selected_first targetParams separate rfl rfl position
  subst value
  have count : target.params.size = 2 := by rw [targetParams]; rfl
  rw [count] at state returned
  exact ⟨next, witness, physical, state, relation, returned, cutoff, exported⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

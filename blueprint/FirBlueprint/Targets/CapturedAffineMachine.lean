import FirBlueprint.Targets.UnifiedArrayExtension
import FirBlueprint.Targets.BinaryNaturalRequest

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension

open FirBlueprint.Targets.CapturedRealAlgorithms
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine

def affineBody : Wasm.Program :=
  [.localGet 0, .localGet 1, .call 2, .localSet 2,
   .call 0, .localSet 3,
   .localGet 0, .localGet 3, .call 2, .localSet 4,
   .localGet 2, .localGet 4, .call 2, .localSet 5,
   .localGet 4, .call 1,
   .localGet 2, .call 1,
   .localGet 5, .ret]

def affineFunction : Wasm.Function :=
  { params := [.i32, .i32]
    locals := [.i32, .i32, .i32, .i32]
    results := [.i32]
    body := affineBody }

def ImportAt (m : Wasm.Module) (env : Wasm.HostEnv Host) (idx : Nat)
    (moduleName : String) (fn : Wasm.HostFn Host)
    (parameters results : List Wasm.ValueType) : Prop :=
  (∃ imp, m.imports[idx]? = some imp ∧ imp.module = moduleName ∧
    imp.params = parameters ∧ imp.results = results) ∧
    env.funcs[idx]? = some fn

structure Layout (m : Wasm.Module) (env : Wasm.HostEnv Host) : Prop where
  exportIndex : m.findExport (``sourceAffineNat).toString = some 3
  importsCount : m.imports.length = 3
  function : m.funcs[0]? = some affineFunction
  literal : ImportAt m env 0 "fir"
    (naturalLiteralFn 1) [] [.i32]
  release : ImportAt m env 1 "fir"
    (decrementFn 1 true none) [.i32] []
  add : ImportAt m env 2 "lean.extern"
    (externalFn natAddExternalOperation .tobject) [.i32, .i32] [.i32]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def generated : {sym // lowerSupported capturedAffineNat = .ok sym} :=
  ⟨_, by conv_lhs => cbv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem capturedAffineLayout {sym target hosts}
    (compiled : Compiles capturedAffineNat sym target hosts) :
    Layout target.wasmModule hosts.env := by
  obtain ⟨lowered, valid, adapted, resolved⟩ := compiled
  cases Except.ok.inj (lowered.symm.trans generated.2)
  simp only [FirTalos.adapt, resolveHosts, valid, pure, Except.pure,
    Bind.bind, Except.bind] at adapted resolved
  have shape := Except.ok.inj (adapted.symm.trans (by conv_lhs => cbv))
  have links := Except.ok.inj (resolved.symm.trans (by rfl))
  subst target hosts
  refine ⟨by cbv, by cbv, ?_, ?_, ?_, ?_⟩
  · rfl
  · refine ⟨⟨_, rfl, rfl, rfl, rfl⟩, ?_⟩
    simp [ResolvedHosts.env]
  · refine ⟨⟨_, rfl, rfl, rfl, rfl⟩, ?_⟩
    simp [ResolvedHosts.env]
  · refine ⟨⟨_, rfl, rfl, rfl, rfl⟩, ?_⟩
    simp [ResolvedHosts.env]
    with_unfolding_all rfl

private abbrev addHost := externalFn natAddExternalOperation .tobject
private abbrev releaseHost := decrementFn 1 true none

private def frame (argA argB : Wasm.Value) : Wasm.Locals :=
  { params := [argA, argB]
    locals := [.i32 0, .i32 0, .i32 0, .i32 0]
    values := [] }

/-- Three successful calls through the actual generated affine export. The
Wasm operand stack is reversed at each import boundary; the host premises are
in source argument order. The two affine temporaries are released afterward. -/
theorem success {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {st firstState literalState secondState thirdState releasedOne finalState : Wasm.Store Host}
    {argA argB one sum aPlusOne result : Wasm.Value}
    (layout : Layout m env)
    (first : addHost.invoke st [argA, argB] = .Return [sum] firstState)
    (literal : (naturalLiteralFn 1).invoke firstState [] = .Return [one] literalState)
    (second : addHost.invoke literalState [argA, one] = .Return [aPlusOne] secondState)
    (third : addHost.invoke secondState [sum, aPlusOne] = .Return [result] thirdState)
    (releaseOne : releaseHost.invoke thirdState [aPlusOne] = .Return [] releasedOne)
    (releaseSum : releaseHost.invoke releasedOne [sum] = .Return [] finalState) :
    Wasm.run 1 m 3 st [argB, argA] env = .Success [result] finalState := by
  obtain ⟨⟨literalImport, literalIndex, literalModule, literalParams, literalResults⟩,
      literalFunction⟩ := layout.literal
  obtain ⟨⟨releaseImport, releaseIndex, releaseModule, releaseParams, releaseResults⟩,
      releaseFunction⟩ := layout.release
  obtain ⟨⟨addImport, addIndex, addModule, addParams, addResults⟩, addFunction⟩ := layout.add
  have firstCall : Wasm.run 0 m 2 st [argB, argA] env = .Success [sum] firstState := by
    simp [Wasm.run, addIndex, addFunction, addParams, addResults, first]
  have literalCall : Wasm.run 0 m 0 firstState [] env = .Success [one] literalState := by
    simp [Wasm.run, literalIndex, literalFunction, literalParams, literalResults, literal]
  have secondCall : Wasm.run 0 m 2 literalState [one, argA] env =
      .Success [aPlusOne] secondState := by
    simp [Wasm.run, addIndex, addFunction, addParams, addResults, second]
  have thirdCall : Wasm.run 0 m 2 secondState [aPlusOne, sum] env =
      .Success [result] thirdState := by
    simp [Wasm.run, addIndex, addFunction, addParams, addResults, third]
  have releaseOneCall : Wasm.run 0 m 1 thirdState [aPlusOne] env =
      .Success [] releasedOne := by
    simp [Wasm.run, releaseIndex, releaseFunction, releaseParams, releaseResults,
      releaseOne]
  have releaseSumCall : Wasm.run 0 m 1 releasedOne [sum] env =
      .Success [] finalState := by
    simp [Wasm.run, releaseIndex, releaseFunction, releaseParams, releaseResults,
      releaseSum]
  have bodyRun : Wasm.exec 1 m st (frame argA argB) affineBody env =
      .Return finalState [result] := by
    simp [Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get, Wasm.Locals.set?,
      frame, affineBody, firstCall, literalCall, secondCall, thirdCall,
      releaseOneCall, releaseSumCall]
  have importsLength := layout.importsCount
  have noFourthImport : m.imports[3]? = none :=
    List.getElem?_eq_none (by omega)
  have localStart : affineFunction.toLocals ([argB, argA].take affineFunction.numParams).reverse =
      frame argA argB := by
    simp [affineFunction, Wasm.Function.toLocals, Wasm.Function.numParams, frame]
    rfl
  have entryRun : Wasm.exec 1 m st
      (affineFunction.toLocals ([argB, argA].take affineFunction.numParams).reverse)
      affineFunction.body env = .Return finalState [result] := by
    rw [localStart]
    exact bodyRun
  simp only [Wasm.run, noFourthImport, layout.importsCount, layout.function]
  rw [entryRun]
  rfl

private theorem runTrapOfBody {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {st : Wasm.Store Host} {argA argB : Wasm.Value} {terminal : Wasm.Store Host}
    {msg : String} (layout : Layout m env)
    (bodyRun : Wasm.exec 1 m st (frame argA argB) affineBody env = .Trap terminal msg) :
    Wasm.run 1 m 3 st [argB, argA] env = .Trap terminal msg := by
  have importsLength := layout.importsCount
  have noFourthImport : m.imports[3]? = none :=
    List.getElem?_eq_none (by omega)
  have localStart : affineFunction.toLocals ([argB, argA].take affineFunction.numParams).reverse =
      frame argA argB := by
    simp [affineFunction, Wasm.Function.toLocals, Wasm.Function.numParams, frame]
    rfl
  have entryRun : Wasm.exec 1 m st
      (affineFunction.toLocals ([argB, argA].take affineFunction.numParams).reverse)
      affineFunction.body env = .Trap terminal msg := by
    rw [localStart]
    exact bodyRun
  simp only [Wasm.run, noFourthImport, layout.importsCount, layout.function]
  rw [entryRun]

/-- A trap from the first actual `Nat.add` import propagates to the export. -/
theorem trapAtFirstAddition {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {st terminal : Wasm.Store Host} {argA argB : Wasm.Value} {msg : String}
    (layout : Layout m env)
    (first : addHost.invoke st [argA, argB] = .Trap terminal msg) :
    Wasm.run 1 m 3 st [argB, argA] env = .Trap terminal msg := by
  obtain ⟨⟨_, addIndex, _, addParams, addResults⟩, addFunction⟩ := layout.add
  have firstCall : Wasm.run 0 m 2 st [argB, argA] env = .Trap terminal msg := by
    simp [Wasm.run, addIndex, addFunction, addParams, first]
  have bodyRun : Wasm.exec 1 m st (frame argA argB) affineBody env =
      .Trap terminal msg := by
    simp [Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get,
      frame, affineBody, firstCall]
  exact runTrapOfBody layout bodyRun

/-- A trap from the second `Nat.add` propagates after the first addition and
the tagged literal host call have succeeded. -/
theorem trapAtSecondAddition {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {st firstState literalState terminal : Wasm.Store Host}
    {argA argB sum one : Wasm.Value} {msg : String}
    (layout : Layout m env)
    (first : addHost.invoke st [argA, argB] = .Return [sum] firstState)
    (literal : (naturalLiteralFn 1).invoke firstState [] = .Return [one] literalState)
    (second : addHost.invoke literalState [argA, one] = .Trap terminal msg) :
    Wasm.run 1 m 3 st [argB, argA] env = .Trap terminal msg := by
  obtain ⟨⟨literalImport, literalIndex, _, literalParams, literalResults⟩,
      literalFunction⟩ := layout.literal
  obtain ⟨⟨_, addIndex, _, addParams, addResults⟩, addFunction⟩ := layout.add
  have firstCall : Wasm.run 0 m 2 st [argB, argA] env = .Success [sum] firstState := by
    simp [Wasm.run, addIndex, addFunction, addParams, addResults, first]
  have literalCall : Wasm.run 0 m 0 firstState [] env = .Success [one] literalState := by
    simp [Wasm.run, literalIndex, literalFunction, literalParams, literalResults, literal]
  have secondCall : Wasm.run 0 m 2 literalState [one, argA] env = .Trap terminal msg := by
    simp [Wasm.run, addIndex, addFunction, addParams, second]
  have bodyRun : Wasm.exec 1 m st (frame argA argB) affineBody env =
      .Trap terminal msg := by
    simp [Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get, Wasm.Locals.set?,
      frame, affineBody, firstCall, literalCall, secondCall]
  exact runTrapOfBody layout bodyRun

/-- A trap from the third `Nat.add` propagates after the first two additions
and the tagged literal host call have succeeded. -/
theorem trapAtThirdAddition {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {st firstState literalState secondState terminal : Wasm.Store Host}
    {argA argB sum one aPlusOne : Wasm.Value} {msg : String}
    (layout : Layout m env)
    (first : addHost.invoke st [argA, argB] = .Return [sum] firstState)
    (literal : (naturalLiteralFn 1).invoke firstState [] = .Return [one] literalState)
    (second : addHost.invoke literalState [argA, one] = .Return [aPlusOne] secondState)
    (third : addHost.invoke secondState [sum, aPlusOne] = .Trap terminal msg) :
    Wasm.run 1 m 3 st [argB, argA] env = .Trap terminal msg := by
  obtain ⟨⟨literalImport, literalIndex, _, literalParams, literalResults⟩,
      literalFunction⟩ := layout.literal
  obtain ⟨⟨_, addIndex, _, addParams, addResults⟩, addFunction⟩ := layout.add
  have firstCall : Wasm.run 0 m 2 st [argB, argA] env = .Success [sum] firstState := by
    simp [Wasm.run, addIndex, addFunction, addParams, addResults, first]
  have literalCall : Wasm.run 0 m 0 firstState [] env = .Success [one] literalState := by
    simp [Wasm.run, literalIndex, literalFunction, literalParams, literalResults, literal]
  have secondCall : Wasm.run 0 m 2 literalState [one, argA] env =
      .Success [aPlusOne] secondState := by
    simp [Wasm.run, addIndex, addFunction, addParams, addResults, second]
  have thirdCall : Wasm.run 0 m 2 secondState [aPlusOne, sum] env = .Trap terminal msg := by
    simp [Wasm.run, addIndex, addFunction, addParams, third]
  have bodyRun : Wasm.exec 1 m st (frame argA argB) affineBody env =
      .Trap terminal msg := by
    simp [Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get, Wasm.Locals.set?,
      frame, affineBody, firstCall, literalCall, secondCall, thirdCall]
  exact runTrapOfBody layout bodyRun

end FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine

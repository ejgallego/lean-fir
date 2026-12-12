import FirBlueprint.Targets.UnifiedGetFrame
import FirBlueprint.Targets.CapturedAffineMachine

/-! A compiled wrapper around Array.get!Internal. The request keeps
the erased type slot, and the entry takes three physical words. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Targets (NatArgument)
open FirBlueprint.Contracts.UnifiedFragment
open private getDecl param letValue arrayOperation from FirBlueprint.Targets.ArrayFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.RetainedRead

def entry : Name := `readRetaining
def body : LCNF.Code .impure :=
  letValue `result (.fap ``Array.get!Internal
    #[.erased, .fvar ⟨`fallback⟩, .fvar ⟨`array⟩, .fvar ⟨`index⟩]) <| .return ⟨`result⟩

def declaration : LCNF.Decl .impure :=
  { name := entry, type := LCNF.ImpureType.tobject, inlineAttr? := none, levelParams := [],
    params := #[param `fallback, param `array, param `index], value := .code body }

def program : ImpureProgram := ⟨#[declaration, getDecl]⟩

theorem admitted : UnifiedProgram program entry := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

def operation := arrayOperation ``Array.get!Internal getDecl

def machine : Wasm.Function :=
  { params := [.i32, .i32, .i32]
    locals := [.i32]
    results := [.i32]
    body := [.const 0, .localGet 0, .localGet 1, .localGet 2, .call 0,
      .localSet 3, .localGet 3, .ret] }

structure Layout (m : Wasm.Module) (env : Wasm.HostEnv Host) : Prop where
  exportIndex : m.findExport entry.toString = some 1
  importsCount : m.imports.length = 1
  function : m.funcs[0]? = some machine
  imported : FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine.ImportAt m env 0
    "lean.extern" (externalFn operation .tobject) [.i32, .i32, .i32, .i32] [.i32]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def generated : {sym // lowerSupported program = .ok sym} :=
  ⟨_, by conv_lhs => cbv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem compiled :
    ∃ c, checkUnifiedCompilation program = .ok c ∧
      validateModule c.symbolic = .ok () ∧ Layout c.target.wasmModule c.hosts.env := by
  obtain ⟨_, _, _, _, sym, target, hosts, lowered, valid, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly admitted
  refine ⟨⟨sym, target, hosts⟩, ?_, valid, ?_⟩
  · simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind,
      Except.bind, pure, Except.pure]
  cases Except.ok.inj (lowered.symm.trans generated.2)
  simp only [FirTalos.adapt, resolveHosts, valid, pure, Except.pure,
    Bind.bind, Except.bind] at adapted resolved
  have shape := Except.ok.inj (adapted.symm.trans (by conv_lhs => cbv))
  have links := Except.ok.inj (resolved.symm.trans (by rfl))
  subst target hosts
  refine ⟨by cbv, by cbv, ?_, ?_⟩
  · rfl
  · refine ⟨⟨_, rfl, rfl, rfl, rfl⟩, ?_⟩
    simp [ResolvedHosts.env]
    with_unfolding_all rfl

def request (f a i : Word32) : ConcreteExternalRequest :=
  concreteExternalRequest operation .tobject #[.word32 .zero, .word32 f, .word32 a, .word32 i]

abbrev physical (x : Word32) := physicalOfLane (.word32 x)

def arguments (f a i : Word32) := [physical i, physical a, physical f]

variable {f a i word : Word32} {m : Wasm.Module} {env : Wasm.HostEnv Host}
  {st last : Wasm.Store Host}

private theorem decode (f a i : Word32) :
    decodePhysicalLanes 0 operation.signature.params.toList
      [.i32 0, physical f, physical a, physical i] =
      .ok [.word32 .zero, .word32 f, .word32 a, .word32 i] := by
  have kinds : operation.signature.params.toList = [.erased, .tobject, .tobject, .tobject] := by cbv
  simp [kinds, decodePhysicalLanes, decodePhysicalLane, physical, physicalOfLane,
    AbiKind.valueType, Word32.zero, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem returned (layout : Layout m env)
    (call : (externalFn operation .tobject).invoke st [.i32 0, physical f, physical a, physical i] =
      .Return [physical word] last) :
    Wasm.run 1 m 1 st (arguments f a i) env = .Success [physical word] last := by
  obtain ⟨⟨_, index, _, params, results⟩, fn⟩ := layout.imported
  have host : Wasm.run 0 m 0 st [physical i, physical a, physical f, .i32 0] env =
      .Success [physical word] last := by
    simp [Wasm.run, index, fn, params, results, call]
  have absent : m.imports[1]? = none := List.getElem?_eq_none (by rw [layout.importsCount])
  simp only [Wasm.run, absent, layout.importsCount, layout.function]
  simp [Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get, Wasm.Locals.set?, machine,
    Wasm.Function.toLocals, Wasm.Function.numParams, arguments, host]

private theorem trapped {msg : String} (layout : Layout m env)
    (call : (externalFn operation .tobject).invoke st [.i32 0, physical f, physical a, physical i] =
      .Trap last msg) :
    Wasm.run 1 m 1 st (arguments f a i) env = .Trap last msg := by
  obtain ⟨⟨_, index, _, params, _⟩, fn⟩ := layout.imported
  have host : Wasm.run 0 m 0 st [physical i, physical a, physical f, .i32 0] env =
      .Trap last msg := by
    simp [Wasm.run, index, fn, params, call]
  have absent : m.imports[1]? = none := List.getElem?_eq_none (by rw [layout.importsCount])
  simp only [Wasm.run, absent, layout.importsCount, layout.function]
  simp [Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get, machine,
    Wasm.Function.toLocals, Wasm.Function.numParams, arguments, host]

def advance (st : Wasm.Store Host) (req : ConcreteExternalRequest) (heap : MemoryState)
    (word : Word32) : Wasm.Store Host :=
  replaceRuntime st (st.host.runtime.applyExternalResponse req
    (concreteNaturalExternalResponse st.host.runtime heap word))

theorem success {heap} (layout : Layout m env) (installed : st.host.externals = unifiedProvider)
    (call : unifiedProvider.call (request f a i) st.host.runtime =
      .ok (concreteNaturalExternalResponse st.host.runtime heap word)) :
    Wasm.run 1 m 1 st (arguments f a i) env =
      .Success [physical word] (advance st (request f a i) heap word) := by
  apply returned layout
  change externalStep operation .tobject st _ = _
  rw [externalStep, decode]
  simp only [installed, ConcreteExternalImpl.invoke]
  unfold request at call
  simp only [call, Bind.bind, Except.bind]
  rfl

theorem failure (layout : Layout m env) (installed : st.host.externals = unifiedProvider)
    (call : unifiedProvider.call (request f a i) st.host.runtime =
      .error (.target IncrementFirstOverflow.overflowError)) :
    ∃ last msg, Wasm.run 1 m 1 st (arguments f a i) env = .Trap last msg ∧
      last.host.failure? = some IncrementFirstOverflow.overflowFailure ∧
      last.host.runtime = st.host.runtime ∧ last.host.externals = unifiedProvider := by
  have host : (externalFn operation .tobject).invoke st [.i32 0, physical f, physical a, physical i] =
      trap (clearFailure st) IncrementFirstOverflow.overflowFailure := by
    change externalStep operation .tobject st _ = _
    rw [externalStep, decode]
    simp only [installed, ConcreteExternalImpl.invoke]
    unfold request at call
    simp only [call, Bind.bind, Except.bind]
    rfl
  exact ⟨_, _, trapped layout host, rfl, rfl, installed⟩


end FirBlueprint.Targets.UnifiedFragment.RetainedRead

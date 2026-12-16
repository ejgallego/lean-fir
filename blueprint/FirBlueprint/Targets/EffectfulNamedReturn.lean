import FirBlueprint.Targets.NamedEvidence
import FirTalos.ConcreteResolver
import Fir.LeanIR.InterpreterExamples

/-! Parametric effectful named-return preservation for an actual compiled
two-call effectful program (`r := tick x; s := tick r; return s`).

Targets the effectful-handler seam of `compiler-return-preservation`:
- Any pair `(I : ExternalImpl, J : ConcreteExternalImpl)` satisfying the
  explicit local pair-refinement law `EffectfulHandlerRefines J I` (allowing
  arbitrary `world` updates and witness-extending heap changes, with no purity
  assumption and no `targetRun` user premise) preserves returning source runs
  through the actual compiled Wasm export, including full `RefinedReturnPost`,
  exact final `world`, exact ordered 2-event trace, and arbitrary caller stack
  suffix (via `NamedEvidence.namedReturn_of_entryTrace`).
- Instantiates the theorem with a real world-reading and world-mutating counter
  handler (`counterSourceImpl` / `counterConcreteImpl`) proved to change the
  world on a successful call (`counter_not_pure`).
- Includes two negative controls: a shared nondeterministic specification
  satisfied by mismatched handlers fails `RefinedReturnPost`
  (`nondeterministic_spec_insufficient`), and swapping the two recorded events
  violates `ConcreteTraceRel` (`swapped_trace_rejected`). -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace FirBlueprint.Targets.EffectfulNamedReturn

def tickDecl : LCNF.Decl .impure :=
  decl `tick #[param x u64Type] u64Type (.extern { entries := [] })

def mainBody : LCNF.Code .impure :=
  .let (letDecl r u64Type (.fap `tick #[.fvar x])) <|
  .let (letDecl s u64Type (.fap `tick #[.fvar r])) <|
  .return s

def mainDecl : LCNF.Decl .impure :=
  decl `main #[param x u64Type] u64Type (.code mainBody)

def effectProgram : Fir.LeanIR.ImpureProgram :=
  ⟨#[tickDecl, mainDecl]⟩

def tickRequest (arg : UInt64) : ExternalRequest :=
  { name := `tick
    paramTypes := #[u64Type]
    resultType := u64Type
    args := #[.scalar (.uint64 arg)] }

def tickConcreteRequest (arg : UInt64) : ConcreteExternalRequest :=
  { name := `tick
    paramTypes := #[u64Type]
    resultType := u64Type
    paramKinds := #[.uint64]
    resultKind := .uint64
    args := #[.word64 arg] }

def tickOperation : ExternalOperation :=
  { name := `tick
    paramTypes := #[u64Type]
    resultType := u64Type
    signature := { params := #[.uint64], results := #[.uint64] } }

def physicalMain : _root_.Wasm.Function :=
  { params := [.i64]
    locals := [.i64, .i64]
    results := [.i64]
    body := [.localGet 0, .call 0, .localSet 1, .localGet 1, .call 0, .localSet 2, .localGet 2, .ret] }

def physicalModule : _root_.Wasm.Module :=
  { funcs := [physicalMain]
    imports := [{ module := "lean.extern", name := "tick", params := [.i64], results := [.i64] }]
    exports := [{ name := "main", funcIdx := 1 }]
    memory := none
    memoryExports := []
    globals := [] }

private theorem sameBoolRec (b : Bool) :
    Bool.rec (motive := fun _ => Bool) true true b = true := by
  cases b <;> rfl

private theorem namePrinted {n : Name} {s : String}
    (render : ∀ escape : Bool, Name.toStringWithSep "." escape n = s) : n.toString = s := by
  unfold Name.toString Name.toStringWithToken
  exact render _

private theorem tickPrinted : (`tick : Name).toString = "tick" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

private theorem mainPrinted : (`main : Name).toString = "main" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

private def symbolicWith (tickItem : String) : Fir.Wasm.Module :=
  { imports := #[{
      key := .external `tick
      moduleName := "lean.extern"
      itemName := tickItem
      signature := { params := #[.uint64], results := #[.uint64] }
      externalTypes? := some { params := #[u64Type], result := u64Type } }]
    functions := #[{
      name := `main
      params := #[(x, .uint64)]
      locals := #[(r, .uint64), (s, .uint64)]
      results := #[.uint64]
      body := [.localGet x, .call (.declaration `tick), .localSet r,
               .localGet r, .call (.declaration `tick), .localSet s,
               .localGet s, .ret] }]
    exports := #[`main]
    initializers := #[]
    runtimeOperations := #[] }

private def expectedSymbolic : Fir.Wasm.Module :=
  symbolicWith (`tick : Name).toString

private theorem expectedSymbolic_eq_clean :
    expectedSymbolic = symbolicWith "tick" := by
  simp only [expectedSymbolic, tickPrinted]

attribute [local cbv_opaque] Lean.Name.toString in
private theorem lowered_eq : lowerSupported effectProgram = .ok expectedSymbolic := by
  cbv

private theorem validated_clean : validateModule (symbolicWith "tick") = .ok () := by
  cbv

private theorem validated_eq : validateModule expectedSymbolic = .ok () := by
  rw [expectedSymbolic_eq_clean]
  exact validated_clean

private def physicalWith (mainExport : String) : _root_.Wasm.Module :=
  { physicalModule with exports := [{ name := mainExport, funcIdx := 1 }] }

attribute [local cbv_opaque] Lean.Name.toString in
private theorem adapt_clean :
    FirTalos.adapt (symbolicWith "tick") =
      .ok { wasmModule := physicalWith (`main : Name).toString
            sourceMap := { functionOrigins := #[.import (.external `tick), .definition `main] } } := by
  cbv

private theorem adapted_eq :
    ∃ target, FirTalos.adapt expectedSymbolic = .ok target ∧
      target.wasmModule = physicalModule := by
  rw [expectedSymbolic_eq_clean]
  have hMod := adapt_clean
  rw [mainPrinted] at hMod
  exact ⟨_, hMod, rfl⟩

/-- Full 4-stage compilation of `effectProgram`, with exact physical module
`physicalModule`, `"main"` export at index `1`, and resolved host environment
satisfying `externalContract tickOperation .uint64` at import `0`. -/
theorem compiled :
    ∃ (sym : Fir.Wasm.Module) (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts),
      lowerSupported effectProgram = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      target.wasmModule = physicalModule ∧
      target.wasmModule.findExport "main" = some 1 ∧
      hosts.env.Satisfies physicalModule hosts.spec ∧
      hosts.spec.contracts[0]? = some (externalContract tickOperation .uint64) := by
  obtain ⟨target, hAdapt, hMod⟩ := adapted_eq
  let hosts : FirTalos.Concrete.ResolvedHosts :=
    { hosts := [{ key := .external `tick, function := externalFn tickOperation .uint64 }] }
  have hRes : FirTalos.Concrete.resolveHosts expectedSymbolic = .ok hosts := by
    unfold FirTalos.Concrete.resolveHosts
    rw [validated_eq]
    rfl
  refine ⟨expectedSymbolic, target, hosts, lowered_eq, validated_eq, hAdapt, hRes, hMod, ?_, ?_, ?_⟩
  · rw [hMod]; rfl
  · exact hosts.satisfies physicalModule rfl
  · rfl

/-! ### Explicit parametric local pair-refinement handler law -/

/-- Local pair-refinement law relating a source external implementation `I` and
a concrete target implementation `J` on `tick : UInt64 → UInt64`.
Allows arbitrary `world` transitions and witness-extending heap changes; makes
no purity assumption and no target-run assumption. -/
def EffectfulHandlerRefines (J : ConcreteExternalImpl) (I : ExternalImpl) : Prop :=
  ∀ (crt : ConcreteRuntimeState) (w : RefinementWitness) (rt : RuntimeState)
    (arg : UInt64) (sResp : ExternalResponse),
    ConcreteRuntimeRel crt w rt →
    I.call (tickRequest arg) rt = .ok sResp →
    ∃ (w' : RefinementWitness) (cResp : ConcreteExternalResponse),
      J.call (tickConcreteRequest arg) crt = .ok cResp ∧
      ConcreteExternalResponseRel w w' (tickRequest arg) rt .uint64 cResp sResp

private theorem valueRel_uint64_inv
    {w : RefinementWitness} {lane : LaneValue} {val : Value}
    (h : Fir.Wasm.Concrete.ValueRel w .uint64 lane val) :
    ∃ n : UInt64, lane = .word64 n ∧ val = .scalar (.uint64 n) := by
  cases h with
  | uint64 => exact ⟨_, rfl, rfl⟩

private theorem tickRequestRel (w : RefinementWitness) (arg : UInt64) :
    ConcreteExternalRequestRel w (tickConcreteRequest arg) (tickRequest arg) := by
  refine {
    name := rfl
    paramTypes := rfl
    resultType := rfl
    paramTypesSize := rfl
    paramKindsSize := rfl
    argsSize := rfl
    arguments := ?_ }
  intro idx kind lane val hk hl hv
  cases idx with
  | zero =>
      have hk0 : kind = .uint64 := Option.some.inj (hk.symm.trans rfl)
      have hl0 : lane = .word64 arg := Option.some.inj (hl.symm.trans rfl)
      have hv0 : val = .scalar (.uint64 arg) := Option.some.inj (hv.symm.trans rfl)
      subst hk0 hl0 hv0
      exact .uint64
  | succ idx =>
      simp [tickConcreteRequest] at hk

/-! ### Exact source machine states and step equations -/

private def stateAtMain (a : UInt64) (rt : RuntimeState) : MachineState :=
  { program := effectProgram, control := .code mainBody,
    env := bind [] x (.scalar (.uint64 a)), runtime := rt }

private def frame1 (a : UInt64) : Frame :=
  .bind r (.let (letDecl s u64Type (.fap `tick #[.fvar r])) (.return s))
    (bind [] x (.scalar (.uint64 a))) []

private def stateInvoke1 (a : UInt64) (rt : RuntimeState) : MachineState :=
  { program := effectProgram, control := .invokeName `tick #[.scalar (.uint64 a)],
    env := bind [] x (.scalar (.uint64 a)), frames := [frame1 a], runtime := rt }

private def waiting1 (a : UInt64) (rt : RuntimeState) : MachineState :=
  { program := effectProgram, control := .invokeName `tick #[.scalar (.uint64 a)],
    env := bind [] x (.scalar (.uint64 a)), joins := [], frames := [frame1 a], runtime := rt }

private def stateAfter1 (a v1 : UInt64) (rt1 : RuntimeState) : MachineState :=
  { program := effectProgram,
    control := .code (.let (letDecl s u64Type (.fap `tick #[.fvar r])) (.return s)),
    env := bind (bind [] x (.scalar (.uint64 a))) r (.scalar (.uint64 v1)),
    runtime := rt1 }

private def frame2 (a v1 : UInt64) : Frame :=
  .bind s (.return s) (bind (bind [] x (.scalar (.uint64 a))) r (.scalar (.uint64 v1))) []

private def stateInvoke2 (a v1 : UInt64) (rt1 : RuntimeState) : MachineState :=
  { program := effectProgram, control := .invokeName `tick #[.scalar (.uint64 v1)],
    env := bind (bind [] x (.scalar (.uint64 a))) r (.scalar (.uint64 v1)),
    frames := [frame2 a v1], runtime := rt1 }

private def waiting2 (a v1 : UInt64) (rt1 : RuntimeState) : MachineState :=
  { program := effectProgram, control := .invokeName `tick #[.scalar (.uint64 v1)],
    env := bind [] x (.scalar (.uint64 v1)),
    joins := [], frames := [frame2 a v1], runtime := rt1 }

private def stateAfter2 (a v1 v2 : UInt64) (rt2 : RuntimeState) : MachineState :=
  { program := effectProgram,
    control := .code (.return s),
    env := bind (bind (bind [] x (.scalar (.uint64 a))) r (.scalar (.uint64 v1)))
      s (.scalar (.uint64 v2)),
    runtime := rt2 }

private def stateFinished (a v1 v2 : UInt64) (rt2 : RuntimeState) : MachineState :=
  { stateAfter2 a v1 v2 rt2 with control := .yielded (.scalar (.uint64 v2)) }

private theorem step0 (I : ExternalImpl) (a : UInt64) (rt : RuntimeState) :
    executeStep I (initialState effectProgram `main #[.scalar (.uint64 a)] rt) =
      .next (stateAtMain a rt) := rfl

private theorem step1 (I : ExternalImpl) (a : UInt64) (rt : RuntimeState) :
    executeStep I (stateAtMain a rt) = .next (stateInvoke1 a rt) := by
  have hArgs : evalArgs (bind [] x (.scalar (.uint64 a))) #[.fvar x] =
      .ok #[.scalar (.uint64 a)] := by
    simp [evalArgs, evalArg, show lookup (bind [] x (.scalar (.uint64 a))) x =
      some (.scalar (.uint64 a)) from rfl]
  simp only [executeStep, coreStep, stateAtMain, stateInvoke1, mainBody, evalLetValue,
    hArgs, pushBindFrame, frame1, letDecl, Bind.bind, Except.bind]
  rfl

private theorem findTick : effectProgram.findDecl? `tick = some tickDecl := rfl

private theorem coreStep_invoke1 (a : UInt64) (rt : RuntimeState) :
    coreStep (stateInvoke1 a rt) = .external (tickRequest a) (waiting1 a rt) := by
  simp [coreStep, invokeDecl, stateInvoke1, waiting1, findTick, tickDecl, tickRequest,
    param, decl, bindParams]

private theorem step3 (I : ExternalImpl) (a v1 : UInt64) (rt1 : RuntimeState) :
    executeStep I { waiting1 a rt1 with control := .yielded (.scalar (.uint64 v1)) } =
      .next (stateAfter1 a v1 rt1) := rfl

private theorem step4 (I : ExternalImpl) (a v1 : UInt64) (rt1 : RuntimeState) :
    executeStep I (stateAfter1 a v1 rt1) = .next (stateInvoke2 a v1 rt1) := by
  have hArgs : evalArgs (bind (bind [] x (.scalar (.uint64 a))) r (.scalar (.uint64 v1))) #[.fvar r] =
      .ok #[.scalar (.uint64 v1)] := by
    simp [evalArgs, evalArg,
      show lookup (bind (bind [] x (.scalar (.uint64 a))) r (.scalar (.uint64 v1))) r =
        some (.scalar (.uint64 v1)) from rfl]
  simp only [executeStep, coreStep, stateAfter1, stateInvoke2, evalLetValue,
    hArgs, pushBindFrame, frame2, letDecl, Bind.bind, Except.bind]
  rfl

private theorem coreStep_invoke2 (a v1 : UInt64) (rt1 : RuntimeState) :
    coreStep (stateInvoke2 a v1 rt1) = .external (tickRequest v1) (waiting2 a v1 rt1) := by
  simp [coreStep, invokeDecl, stateInvoke2, waiting2, findTick, tickDecl, tickRequest,
    param, decl, bindParams]

private theorem step6 (I : ExternalImpl) (a v1 v2 : UInt64) (rt2 : RuntimeState) :
    executeStep I { waiting2 a v1 rt2 with control := .yielded (.scalar (.uint64 v2)) } =
      .next (stateAfter2 a v1 v2 rt2) := rfl

private theorem step7 (I : ExternalImpl) (a v1 v2 : UInt64) (rt2 : RuntimeState) :
    executeStep I (stateAfter2 a v1 v2 rt2) = .next (stateFinished a v1 v2 rt2) := rfl

private theorem step8_done (I : ExternalImpl) (a v1 v2 : UInt64) (rt2 : RuntimeState) :
    executeStep I (stateFinished a v1 v2 rt2) =
      .done (ReturnedObservation rt2 (.scalar (.uint64 v2))) := rfl

private theorem run_succ_step {I : ExternalImpl} {fuel : Nat} {s t : MachineState}
    {obs : Observation}
    (hStep : executeStep I s = .next t)
    (hRun : run fuel I s = .done obs) :
    ∃ fuel', fuel = fuel' + 1 ∧ run fuel' I t = .done obs := by
  cases fuel with
  | zero => simp [run] at hRun
  | succ k =>
      simp only [run, hStep] at hRun
      exact ⟨k, rfl, hRun⟩

private theorem run_external_returned {I : ExternalImpl} {fuel : Nat}
    {s waiting : MachineState} {req : ExternalRequest}
    {obs : Observation} {v : Value}
    (hCore : coreStep s = .external req waiting)
    (hRun : run fuel I s = .done obs)
    (hRet : obs.outcome = .returned v) :
    ∃ (fuel' : Nat) (resp : ExternalResponse),
      fuel = fuel' + 1 ∧
      I.call req waiting.runtime = .ok resp ∧
      executeStep I s = .next (resumeExternal req waiting resp) ∧
      run fuel' I (resumeExternal req waiting resp) = .done obs := by
  cases fuel with
  | zero => simp [run] at hRun
  | succ k =>
      simp only [run, executeStep, hCore] at hRun
      cases hCall : I.call req waiting.runtime with
      | error fault =>
          rw [hCall] at hRun
          cases hRun
          simp [observe] at hRet
      | ok resp =>
          rw [hCall] at hRun
          refine ⟨k, resp, rfl, rfl, ?_, hRun⟩
          simp [executeStep, hCore, hCall]

/-! ### Target Wasm WP derivation from `EffectfulHandlerRefines` (zero `targetRun` premise) -/

private theorem wpReturnLocal {m : _root_.Wasm.Module} {env : _root_.Wasm.HostEnv Host}
    {st : _root_.Wasm.Store Host} {locals : _root_.Wasm.Locals}
    {index : Nat} {value : _root_.Wasm.Value}
    (loaded : locals.get index = some value) (stack : locals.values = []) :
    _root_.Wasm.wp m [.localGet index, .ret] (ExactReturnControlPost st value) st locals env := by
  rw [_root_.Wasm.wp_localGet_cons, loaded]
  change _root_.Wasm.wp m (.ret :: []) _ st { locals with values := value :: locals.values } env
  rw [_root_.Wasm.wp_ret_cons, stack]
  rfl

private theorem wpTickLet {hosts : FirTalos.Concrete.ResolvedHosts}
    {initial final : _root_.Wasm.Store Host} {locals updated : _root_.Wasm.Locals}
    {argSlot resSlot : Nat} {argVal resVal : _root_.Wasm.Value}
    {rest : _root_.Wasm.Program} {post : _root_.Wasm.Assertion Host}
    (hSat : hosts.env.Satisfies physicalModule hosts.spec)
    (hContract : hosts.spec.contracts[0]? = some (externalContract tickOperation .uint64))
    (hGet : locals.get argSlot = some argVal)
    (hStack : locals.values = []) (hUpdStack : updated.values = [])
    (hStep : externalStep tickOperation .uint64 initial [argVal] = .Return [resVal] final)
    (hSet : locals.set? resSlot resVal = some updated)
    (hRest : _root_.Wasm.wp physicalModule rest post final updated hosts.env) :
    _root_.Wasm.wp physicalModule
      (.localGet argSlot :: .call 0 :: .localSet resSlot :: rest)
      post initial locals hosts.env := by
  have hEmpty (l : _root_.Wasm.Locals) (hl : l.values = []) : { l with values := [] } = l := by
    cases l; cases hl; rfl
  rw [← hEmpty locals hStack]
  have hGets : List.Forall₂ (fun idx val => locals.get idx = some val) [argSlot] [argVal] :=
    .cons hGet .nil
  have hMain := wp_external_let (module := physicalModule) (env := hosts.env) (spec := hosts.spec)
    (id := 0) (imp := { module := "lean.extern", name := "tick", params := [.i64], results := [.i64] })
    tickOperation .uint64 [] hGets rfl hSat (by decide) hContract rfl rfl hStep hSet
    (hEmpty updated hUpdStack ▸ hRest)
  simpa using hMain

private theorem target_export_of_two_steps
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {st st1 st2 : _root_.Wasm.Store Host} {a v1 v2 : UInt64}
    {rt2 : RuntimeState} {w2 : RefinementWitness}
    (hSat : hosts.env.Satisfies physicalModule hosts.spec)
    (hContract : hosts.spec.contracts[0]? = some (externalContract tickOperation .uint64))
    (hStep1 : externalStep tickOperation .uint64 st [.i64 a] = .Return [.i64 v1] st1)
    (hStep2 : externalStep tickOperation .uint64 st1 [.i64 v1] = .Return [.i64 v2] st2)
    (hRel2 : ConcreteRuntimeRel st2.host.runtime w2 rt2)
    (hClear2 : st2.host.failure? = none)
    {extra : _root_.Wasm.Store Host → Prop} (hExtra : extra st2) :
    ConcreteExportTerminatesWith hosts.env physicalModule "main" st [.i64 a]
      (fun last vs => RefinedReturnPost rt2 (.scalar (.uint64 v2)) .uint64 [] last vs ∧ extra last) := by
  let l0 : _root_.Wasm.Locals := physicalMain.toLocals [.i64 a]
  let l1 : _root_.Wasm.Locals := { l0 with locals := [.i64 v1, .i64 0] }
  let l2 : _root_.Wasm.Locals := { l1 with locals := [.i64 v1, .i64 v2] }
  have hSet1 : l0.set? 1 (.i64 v1) = some l1 := rfl
  have hSet2 : l1.set? 2 (.i64 v2) = some l2 := rfl
  have hWp : _root_.Wasm.wp physicalModule physicalMain.body
      (ExactReturnControlPost st2 (.i64 v2)) st l0 hosts.env := by
    apply wpTickLet hSat hContract (argSlot := 0) (resSlot := 1) rfl rfl rfl hStep1 hSet1
    apply wpTickLet hSat hContract (argSlot := 1) (resSlot := 2) rfl rfl rfl hStep2 hSet2
    exact wpReturnLocal (index := 2) rfl rfl
  have hTerm : _root_.Wasm.TerminatesWith hosts.env physicalModule 1 st [.i64 a]
      (ExactReturnPost st2 (.i64 v2) []) := by
    apply terminatesWith_of_wp_body_at (module := physicalModule) (function := physicalMain)
      (functionIndex := 1) rfl rfl
    have hArity : physicalMain.numParams = 1 := rfl
    have hResLen : physicalMain.results.length = 1 := rfl
    simpa only [hArity, List.take_succ_cons, List.take_zero, List.reverse_singleton] using
      (_root_.Wasm.wp.conseq
        (Q' := FunctionBodyPost physicalMain [.i64 a] (ExactReturnPost st2 (.i64 v2) []))
        (by
          intro cont hCont
          change cont = .Return st2 [.i64 v2] at hCont
          subst cont
          simp [FunctionBodyPost, ExactReturnPost, hArity, hResLen])
        hWp)
  refine ⟨1, rfl, ?_⟩
  obtain ⟨bound, hRun⟩ := hTerm
  refine ⟨bound, fun fuel hFuel => ?_⟩
  obtain ⟨vs, last, hOk, rfl, rfl⟩ := hRun fuel hFuel
  exact ⟨_, _, hOk, ⟨w2, .i64 v2, hRel2, hClear2, .word64 .uint64, rfl⟩, hExtra⟩

/-! ### Main parametric effectful named-return preservation theorem -/

/-- Parametric effectful return preservation on the actual compiled two-call
program `effectProgram`. Given ANY `(I, J)` satisfying `EffectfulHandlerRefines J I`,
ANY related `(rt, st, w)` with `st.host.externals = J`, ANY `a : UInt64`, and
ANY returning source run under `I`, this derives:
1. the exact two source responses, final world, and ordered 2-event source trace;
2. the exact 8-step source trace and least fuel threshold `9`; and
3. the compiled Wasm export execution across EVERY caller stack suffix `tail`
   (derived from `Wasm.wp` + `NamedEvidence.namedReturn_of_entryTrace`, with NO
   `targetRun` user premise), preserving `RefinedReturnPost`, exact final
   `world`, and exact ordered 2-event concrete trace. -/
theorem effectful_return_preservation
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (hMod : target.wasmModule = physicalModule)
    (hSat : hosts.env.Satisfies physicalModule hosts.spec)
    (hContract : hosts.spec.contracts[0]? = some (externalContract tickOperation .uint64))
    (I : ExternalImpl) (J : ConcreteExternalImpl)
    (hHandler : EffectfulHandlerRefines J I)
    (rt : RuntimeState) (st : _root_.Wasm.Store Host) (w : RefinementWitness)
    (hRel : ConcreteRuntimeRel st.host.runtime w rt)
    (hInstalled : st.host.externals = J)
    (a : UInt64) {fuel : Nat} {obs : Observation} {v : Value}
    (hSource : runProgram fuel I effectProgram `main #[.scalar (.uint64 a)] rt = .done obs)
    (hRet : obs.outcome = .returned v) :
    ∃ (sResp1 sResp2 : ExternalResponse) (v1 v2 : UInt64) (src : MachineState),
      let rt1 := semanticExternalRuntimeAfter (tickRequest a) rt sResp1
      let rt2 := semanticExternalRuntimeAfter (tickRequest v1) rt1 sResp2
      I.call (tickRequest a) rt = .ok sResp1 ∧
      sResp1.value = .scalar (.uint64 v1) ∧
      I.call (tickRequest v1) rt1 = .ok sResp2 ∧
      sResp2.value = .scalar (.uint64 v2) ∧
      v = .scalar (.uint64 v2) ∧
      src.runtime = rt2 ∧
      rt2.world = sResp2.world ∧
      rt2.trace = (rt.trace.push (semanticExternalEvent (tickRequest a) (.scalar (.uint64 v1)))).push
        (semanticExternalEvent (tickRequest v1) (.scalar (.uint64 v2))) ∧
      ExecSteps I 8 (initialState effectProgram `main #[.scalar (.uint64 a)] rt) src ∧
      executeStep I src = .done obs ∧
      obs = ReturnedObservation rt2 (.scalar (.uint64 v2)) ∧
      (∀ k actual,
        runProgram k I effectProgram `main #[.scalar (.uint64 a)] rt = .done actual ↔
          9 ≤ k ∧ actual = obs) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule "main" st
        (.i64 a :: tail)
        (fun last vs =>
          RefinedReturnPost rt2 (.scalar (.uint64 v2)) .uint64 tail last vs ∧
          last.host.runtime.world = sResp2.world ∧
          last.host.runtime.trace =
            (st.host.runtime.trace.push ((tickConcreteRequest a).event (.word64 v1))).push
              ((tickConcreteRequest v1).event (.word64 v2))) := by
  -- Unwind source steps 0, 1, and external call 1
  obtain ⟨f1, _, hR1⟩ := run_succ_step (step0 I a rt) hSource
  obtain ⟨f2, _, hR2⟩ := run_succ_step (step1 I a rt) hR1
  obtain ⟨f3, sResp1, _, hCall1, hStep2, hR3⟩ :=
    run_external_returned (coreStep_invoke1 a rt) hR2 hRet
  -- Apply local pair-refinement handler law at call 1
  obtain ⟨w1, cResp1, hCCall1, hRespRel1⟩ := hHandler st.host.runtime w rt a sResp1 hRel hCall1
  obtain ⟨v1, hCLane1, hSVal1⟩ := valueRel_uint64_inv hRespRel1.value
  let rt1 := semanticExternalRuntimeAfter (tickRequest a) rt sResp1
  have hRes1Eq :
      resumeExternal (tickRequest a) (waiting1 a rt) sResp1 =
        { waiting1 a rt1 with control := .yielded (.scalar (.uint64 v1)) } := by
    simp [resumeExternal, MachineState.withValue, waiting1, rt1, semanticExternalRuntimeAfter,
      semanticExternalEvent, hSVal1]
  rw [hRes1Eq] at hR3 hStep2
  -- Concrete external step 1
  have hReqEq1 : tickOperation.request #[.scalar (.uint64 a)] = tickRequest a := rfl
  have hCReqEq1 : concreteExternalRequest tickOperation .uint64 #[.word64 a] =
      tickConcreteRequest a := rfl
  have hExt1 := externalStep_of_refines tickOperation .uint64 st [.i64 a] [.word64 a]
    #[.scalar (.uint64 a)] w rt I w1 cResp1 sResp1
    rfl hRel (by rw [hReqEq1, hCReqEq1]; exact tickRequestRel w a)
    (by rw [hCReqEq1, hInstalled]; exact hCCall1)
    (by rw [hReqEq1]; exact hCall1)
    (by rw [hReqEq1]; exact hRespRel1)
  have hExtStep1 : externalStep tickOperation .uint64 st [.i64 a] =
      .Return [.i64 v1]
        (replaceRuntime st (st.host.runtime.applyExternalResponse (tickConcreteRequest a) cResp1)) := by
    simpa [hCLane1, physicalOfLane, hCReqEq1] using hExt1.1
  let st1 := replaceRuntime st (st.host.runtime.applyExternalResponse (tickConcreteRequest a) cResp1)
  have hRel1 : ConcreteRuntimeRel st1.host.runtime w1 rt1 := by
    simpa [st1, replaceRuntime, hCReqEq1, hReqEq1, rt1] using hExt1.2.2.1
  have hInst1 : st1.host.externals = J := by
    simpa [st1, replaceRuntime, clearFailure] using hInstalled
  -- Unwind source steps 3, 4, and external call 2
  obtain ⟨f4, _, hR4⟩ := run_succ_step (step3 I a v1 rt1) hR3
  obtain ⟨f5, _, hR5⟩ := run_succ_step (step4 I a v1 rt1) hR4
  obtain ⟨f6, sResp2, _, hCall2, hStep5, hR6⟩ :=
    run_external_returned (coreStep_invoke2 a v1 rt1) hR5 hRet
  -- Apply local pair-refinement handler law at call 2
  obtain ⟨w2, cResp2, hCCall2, hRespRel2⟩ := hHandler st1.host.runtime w1 rt1 v1 sResp2 hRel1 hCall2
  obtain ⟨v2, hCLane2, hSVal2⟩ := valueRel_uint64_inv hRespRel2.value
  let rt2 := semanticExternalRuntimeAfter (tickRequest v1) rt1 sResp2
  have hRes2Eq :
      resumeExternal (tickRequest v1) (waiting2 a v1 rt1) sResp2 =
        { waiting2 a v1 rt2 with control := .yielded (.scalar (.uint64 v2)) } := by
    simp [resumeExternal, MachineState.withValue, waiting2, rt2, semanticExternalRuntimeAfter,
      semanticExternalEvent, hSVal2]
  rw [hRes2Eq] at hR6 hStep5
  -- Concrete external step 2
  have hReqEq2 : tickOperation.request #[.scalar (.uint64 v1)] = tickRequest v1 := rfl
  have hCReqEq2 : concreteExternalRequest tickOperation .uint64 #[.word64 v1] =
      tickConcreteRequest v1 := rfl
  have hExt2 := externalStep_of_refines tickOperation .uint64 st1 [.i64 v1] [.word64 v1]
    #[.scalar (.uint64 v1)] w1 rt1 I w2 cResp2 sResp2
    rfl hRel1 (by rw [hReqEq2, hCReqEq2]; exact tickRequestRel w1 v1)
    (by rw [hCReqEq2, hInst1]; exact hCCall2)
    (by rw [hReqEq2]; exact hCall2)
    (by rw [hReqEq2]; exact hRespRel2)
  have hExtStep2 : externalStep tickOperation .uint64 st1 [.i64 v1] =
      .Return [.i64 v2]
        (replaceRuntime st1 (st1.host.runtime.applyExternalResponse (tickConcreteRequest v1) cResp2)) := by
    simpa [hCLane2, physicalOfLane, hCReqEq2] using hExt2.1
  let st2 := replaceRuntime st1
    (st1.host.runtime.applyExternalResponse (tickConcreteRequest v1) cResp2)
  have hRel2 : ConcreteRuntimeRel st2.host.runtime w2 rt2 := by
    simpa [st2, replaceRuntime, hCReqEq2, hReqEq2, rt2] using hExt2.2.2.1
  have hClear2 : st2.host.failure? = none := by
    simp [st2, replaceRuntime, clearFailure]
  -- Finish unwinding source steps 6, 7, 8
  obtain ⟨f7, _, hR7⟩ := run_succ_step (step6 I a v1 v2 rt2) hR6
  obtain ⟨f8, _, hR8⟩ := run_succ_step (step7 I a v1 v2 rt2) hR7
  have hObsEq : obs = ReturnedObservation rt2 (.scalar (.uint64 v2)) := by
    cases f8 with
    | zero => simp [run] at hR8
    | succ k =>
        simp only [run, step8_done] at hR8
        exact (RunResult.done.inj hR8).symm
  have hVEq : v = .scalar (.uint64 v2) := by
    rw [hObsEq] at hRet
    simp [ReturnedObservation] at hRet
    exact hRet.symm
  let src := stateFinished a v1 v2 rt2
  have hSteps : ExecSteps I 8 (initialState effectProgram `main #[.scalar (.uint64 a)] rt) src :=
    .step (step0 I a rt) <|
    .step (step1 I a rt) <|
    .step hStep2 <|
    .step (step3 I a v1 rt1) <|
    .step (step4 I a v1 rt1) <|
    .step hStep5 <|
    .step (step6 I a v1 v2 rt2) <|
    .step (step7 I a v1 v2 rt2) <|
    .refl src
  have hDone : executeStep I src = .done obs := by
    rw [hObsEq]
    exact step8_done I a v1 v2 rt2
  have hExtraSt2 :
      st2.host.runtime.world = sResp2.world ∧
      st2.host.runtime.trace =
        (st.host.runtime.trace.push ((tickConcreteRequest a).event (.word64 v1))).push
          ((tickConcreteRequest v1).event (.word64 v2)) := by
    refine ⟨?_, ?_⟩
    · simpa [st2, replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using hRespRel2.world
    · simp [st2, st1, replaceRuntime, ConcreteRuntimeState.applyExternalResponse, hCLane1, hCLane2]
  have hTargetEmpty :
      ConcreteExportTerminatesWith hosts.env physicalModule "main" st [.i64 a]
        (fun last vs =>
          RefinedReturnPost src.runtime (.scalar (.uint64 v2)) .uint64 [] last vs ∧
          (last.host.runtime.world = sResp2.world ∧
           last.host.runtime.trace =
             (st.host.runtime.trace.push ((tickConcreteRequest a).event (.word64 v1))).push
               ((tickConcreteRequest v1).event (.word64 v2)))) :=
    target_export_of_two_steps hSat hContract hExtStep1 hExtStep2 hRel2 hClear2 hExtraSt2
  obtain ⟨_, _, _, hRuns, hSuffixes⟩ :=
    namedReturn_of_entryTrace (n := 7) (v := .scalar (.uint64 v2))
      hSteps hDone (by rw [hObsEq]; rfl)
      (exported := show physicalModule.findExport "main" = some 1 from rfl)
      (internal := rfl) (found := rfl) (arity := rfl) hTargetEmpty
  have hTraceEq :
      rt2.trace = (rt.trace.push (semanticExternalEvent (tickRequest a) (.scalar (.uint64 v1)))).push
        (semanticExternalEvent (tickRequest v1) (.scalar (.uint64 v2))) := by
    simp [rt2, rt1, semanticExternalRuntimeAfter, hSVal1, hSVal2]
  refine ⟨sResp1, sResp2, v1, v2, src, hCall1, hSVal1, hCall2, hSVal2, hVEq, rfl, rfl,
    hTraceEq, hSteps, hDone, hObsEq, hRuns, ?_⟩
  intro tail
  rw [hMod]
  obtain ⟨idx, hExp, bound, hRun⟩ := hSuffixes tail
  refine ⟨idx, hExp, bound, fun k hk => ?_⟩
  obtain ⟨vs, last, hOk, hPost, hW, hTr⟩ := hRun k hk
  exact ⟨vs, last, hOk, hPost, hW, hTr⟩

/-! ### Concrete world-reading & world-mutating instantiation (strictly non-pure) -/

/-- Source effectful handler: `tick x` reads `rt.world`, returns
`x + UInt64.ofNat rt.world`, and increments `world` by `1`. -/
def counterSourceImpl : ExternalImpl where
  call req rt :=
    if req.name == `tick then
      match (req.args[0]? : Option Value) with
      | some (.scalar (.uint64 n)) =>
          .ok { value := .scalar (.uint64 (n + UInt64.ofNat rt.world))
                heap := rt.heap
                nextLocation := rt.nextLocation
                world := rt.world + 1 }
      | _ => .error (.externalFailure req.name "expected uint64")
    else .error (.externalFailure req.name "unknown external")

/-- Matching concrete target handler on `tick`. -/
def counterConcreteImpl : ConcreteExternalImpl where
  call req crt :=
    if req.name == `tick then
      match (req.args[0]? : Option LaneValue) with
      | some (.word64 n) =>
          .ok { value := .word64 (n + UInt64.ofNat crt.world)
                heap := crt.heap
                world := crt.world + 1 }
      | _ => .error (.source (.externalFailure req.name "expected word64"))
    else .error (.source (.externalFailure req.name "unknown external"))

/-- Below-frame concrete response and refinement law for `counterConcreteImpl` /
`counterSourceImpl` on a single `tick` call: requires only `ConcreteRuntimeRel`
and a successful source call (no `AddressSpaceBudget`, `failure? = none`, or
compiler `Focus` invariants). Shared by both the direct `EffectfulHandlerRefines`
proof (`counter_handler_refines`) and the paid-external handler proof. -/
theorem counter_response_refines
    {crt : ConcreteRuntimeState} {w : RefinementWitness} {rt : RuntimeState}
    {arg : UInt64} {sResp : ExternalResponse}
    (hRel : ConcreteRuntimeRel crt w rt)
    (hCall : counterSourceImpl.call (tickRequest arg) rt = .ok sResp) :
    let cResp : ConcreteExternalResponse :=
      { value := .word64 (arg + UInt64.ofNat crt.world)
        heap := crt.heap
        world := crt.world + 1 }
    sResp =
      { value := .scalar (.uint64 (arg + UInt64.ofNat rt.world))
        heap := rt.heap
        nextLocation := rt.nextLocation
        world := rt.world + 1 } ∧
    counterConcreteImpl.call (tickConcreteRequest arg) crt = .ok cResp ∧
    ConcreteExternalResponseRel w w (tickRequest arg) rt .uint64 cResp sResp := by
  have hOk : counterSourceImpl.call (tickRequest arg) rt =
      .ok { value := .scalar (.uint64 (arg + UInt64.ofNat rt.world))
            heap := rt.heap
            nextLocation := rt.nextLocation
            world := rt.world + 1 } := rfl
  have hEq : sResp = { value := .scalar (.uint64 (arg + UInt64.ofNat rt.world))
                       heap := rt.heap
                       nextLocation := rt.nextLocation
                       world := rt.world + 1 } :=
    Except.ok.inj (hCall.symm.trans hOk)
  subst hEq
  refine ⟨rfl, rfl, {
    witnessExtension := .refl w
    heap := hRel.heap.auxiliary rfl rfl
    value := by rw [hRel.world]; exact .uint64
    world := by rw [hRel.world] }⟩

theorem counter_handler_refines :
    EffectfulHandlerRefines counterConcreteImpl counterSourceImpl := by
  intro crt w rt arg sResp hRel hCall
  obtain ⟨_, hConc, hResp⟩ := counter_response_refines hRel hCall
  exact ⟨w, _, hConc, hResp⟩

/-- `counterSourceImpl` has a successful response that changes the world. -/
theorem counter_not_pure :
    ¬ (∀ req rt resp, counterSourceImpl.call req rt = .ok resp → resp.world = rt.world) := by
  intro hPure
  have hCall : counterSourceImpl.call (tickRequest 0) ({} : RuntimeState) =
      .ok { value := .scalar (.uint64 0), heap := [], nextLocation := 0, world := 1 } := rfl
  have hEq := hPure (tickRequest 0) {} _ hCall
  cases hEq

/-- End-to-end world-mutating instantiation for arbitrary `(rt, st, w)` and
arbitrary `a : UInt64`: advances `world` by `2`, returns
`(a + w₀) + (w₀ + 1)`, and preserves full runtime + ordered 2-event trace
across every caller stack suffix. -/
theorem counter_effectful_invocation
    (rt : RuntimeState) (st : _root_.Wasm.Store Host) (w : RefinementWitness)
    (hRel : ConcreteRuntimeRel st.host.runtime w rt)
    (hInstalled : st.host.externals = counterConcreteImpl)
    (a : UInt64) :
    let v1 := a + UInt64.ofNat rt.world
    let v2 := v1 + UInt64.ofNat (rt.world + 1)
    let rt1 : RuntimeState :=
      { rt with
        world := rt.world + 1
        trace := rt.trace.push (semanticExternalEvent (tickRequest a) (.scalar (.uint64 v1))) }
    let rt2 : RuntimeState :=
      { rt1 with
        world := rt.world + 2
        trace := rt1.trace.push (semanticExternalEvent (tickRequest v1) (.scalar (.uint64 v2))) }
    ∃ sym target hosts,
      lowerSupported effectProgram = .ok sym ∧
      validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      (∀ k actual,
        runProgram k counterSourceImpl effectProgram `main #[.scalar (.uint64 a)] rt = .done actual ↔
          9 ≤ k ∧ actual = ReturnedObservation rt2 (.scalar (.uint64 v2))) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule "main" st
        (.i64 a :: tail)
        (fun last vs =>
          RefinedReturnPost rt2 (.scalar (.uint64 v2)) .uint64 tail last vs ∧
          last.host.runtime.world = rt.world + 2 ∧
          last.host.runtime.trace =
            (st.host.runtime.trace.push ((tickConcreteRequest a).event (.word64 v1))).push
              ((tickConcreteRequest v1).event (.word64 v2))) := by
  intro v1 v2 rt1 rt2
  obtain ⟨sym, target, hosts, hLow, hVal, hAdapt, hRes, hMod, _, hSat, hContract⟩ := compiled
  have hCall1 : counterSourceImpl.call (tickRequest a) rt =
      .ok { value := .scalar (.uint64 v1), heap := rt.heap, nextLocation := rt.nextLocation,
            world := rt.world + 1 } := rfl
  have hCall2 : counterSourceImpl.call (tickRequest v1) rt1 =
      .ok { value := .scalar (.uint64 v2), heap := rt.heap, nextLocation := rt.nextLocation,
            world := rt.world + 2 } := rfl
  have hRun9 :
      runProgram 9 counterSourceImpl effectProgram `main #[.scalar (.uint64 a)] rt =
        .done (ReturnedObservation rt2 (.scalar (.uint64 v2))) := by
    have hS2 :
        executeStep counterSourceImpl (stateInvoke1 a rt) =
          .next { waiting1 a rt1 with control := .yielded (.scalar (.uint64 v1)) } := by
      simp [executeStep, coreStep_invoke1, hCall1, resumeExternal, MachineState.withValue,
        waiting1, rt1, semanticExternalEvent]
    have hS5 :
        executeStep counterSourceImpl (stateInvoke2 a v1 rt1) =
          .next { waiting2 a v1 rt2 with control := .yielded (.scalar (.uint64 v2)) } := by
      rw [executeStep, coreStep_invoke2]
      dsimp only [waiting2]
      rw [hCall2]
      simp [resumeExternal, MachineState.withValue, rt2, rt1, semanticExternalEvent]
    simp only [runProgram, run, step0, step1, hS2, step3, step4, hS5, step6, step7, step8_done]
  obtain ⟨sResp1, sResp2, u1, u2, src, hC1, hSV1, hC2, hSV2, _, _, _, _, _, _, _, hRuns, hExp⟩ :=
    effectful_return_preservation hMod hSat hContract counterSourceImpl counterConcreteImpl
      counter_handler_refines rt st w hRel hInstalled a hRun9 rfl
  have hEq1 :
      sResp1 =
        { value := .scalar (.uint64 v1)
          heap := rt.heap
          nextLocation := rt.nextLocation
          world := rt.world + 1 } :=
    Except.ok.inj (hC1.symm.trans hCall1)
  subst hEq1
  have hu1 : u1 = v1 := by
    have := hSV1.symm
    cases this
    rfl
  subst hu1
  have hRt1Eq :
      semanticExternalRuntimeAfter (tickRequest a) rt
        { value := .scalar (.uint64 v1)
          heap := rt.heap
          nextLocation := rt.nextLocation
          world := rt.world + 1 } = rt1 := rfl
  rw [hRt1Eq] at hC2
  have hEq2 :
      sResp2 =
        { value := .scalar (.uint64 v2)
          heap := rt.heap
          nextLocation := rt.nextLocation
          world := rt.world + 2 } :=
    Except.ok.inj (hC2.symm.trans hCall2)
  subst hEq2
  have hu2 : u2 = v2 := by
    have := hSV2.symm
    cases this
    rfl
  subst hu2
  exact ⟨sym, target, hosts, hLow, hVal, hAdapt, hRes, hRuns, hExp⟩

/-! ### Negative controls: nondeterministic spec insufficiency & trace order -/

/-- A shared nondeterministic specification on `tick`: advances `world` by `1`,
preserves `heap`, and returns some `UInt64` value. -/
def tickNondetSpec (req : ExternalRequest) (rt : RuntimeState) (resp : ExternalResponse) : Prop :=
  req.name = `tick ∧ resp.heap = rt.heap ∧ resp.nextLocation = rt.nextLocation ∧
    resp.world = rt.world + 1 ∧ ∃ n : UInt64, resp.value = .scalar (.uint64 n)

/-- Every successful source counter call conforms to `tickNondetSpec`: it targets
`tick`, leaves `heap` and `nextLocation` unchanged, increments `world` by `1`,
and returns a `UInt64` scalar. -/
theorem counterSourceImpl_satisfies_tickNondetSpec
    (req : ExternalRequest) (rt : RuntimeState) (resp : ExternalResponse)
    (hCall : counterSourceImpl.call req rt = .ok resp) :
    tickNondetSpec req rt resp := by
  unfold counterSourceImpl at hCall
  dsimp only at hCall
  split at hCall
  · rename_i hName
    cases hArg : (req.args[0]? : Option Value) with
    | none => simp [hArg] at hCall
    | some val =>
        cases val with
        | scalar sv =>
            cases sv with
            | uint64 n =>
                simp only [hArg, Except.ok.injEq] at hCall
                subst resp
                exact ⟨beq_iff_eq.mp hName, rfl, rfl, rfl, ⟨_, rfl⟩⟩
            | _ => simp [hArg] at hCall
        | _ => simp [hArg] at hCall
  · simp at hCall

/-- A concrete handler satisfying the same nondeterministic specification as
`counterSourceImpl`, but shifted by `+ 1` on each call. -/
def shiftedConcreteImpl : ConcreteExternalImpl where
  call req crt :=
    if req.name == `tick then
      match (req.args[0]? : Option LaneValue) with
      | some (.word64 n) =>
          .ok { value := .word64 (n + UInt64.ofNat crt.world + 1)
                heap := crt.heap
                world := crt.world + 1 }
      | _ => .error (.source (.externalFailure req.name "expected word64"))
    else .error (.source (.externalFailure req.name "unknown external"))

/-- Matching shifted source implementation witnessing that `shiftedConcreteImpl`
implements the same nondeterministic specification `tickNondetSpec`. -/
def shiftedSourceImpl : ExternalImpl where
  call req rt :=
    if req.name == `tick then
      match (req.args[0]? : Option Value) with
      | some (.scalar (.uint64 n)) =>
          .ok { value := .scalar (.uint64 (n + UInt64.ofNat rt.world + 1))
                heap := rt.heap
                nextLocation := rt.nextLocation
                world := rt.world + 1 }
      | _ => .error (.externalFailure req.name "expected uint64")
    else .error (.externalFailure req.name "unknown external")

/-- Negative control for the local pair-refinement premise of
`compiler-return-preservation`: both `counterSourceImpl` and `shiftedSourceImpl`
(refined by `shiftedConcreteImpl`) conform to the same nondeterministic
specification `tickNondetSpec`, yet installing `shiftedConcreteImpl` against
`counterSourceImpl` violates `RefinedReturnPost` on `effectProgram`. -/
theorem nondeterministic_spec_insufficient :
    (∀ req rt resp, counterSourceImpl.call req rt = .ok resp → tickNondetSpec req rt resp) ∧
    (∀ req rt resp, shiftedSourceImpl.call req rt = .ok resp → tickNondetSpec req rt resp) ∧
    EffectfulHandlerRefines shiftedConcreteImpl shiftedSourceImpl ∧
    ∃ (sym : Fir.Wasm.Module) (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts)
      (st : _root_.Wasm.Store Host) (w : RefinementWitness) (rt2 : RuntimeState),
      lowerSupported effectProgram = .ok sym ∧
      FirTalos.adapt sym = .ok target ∧
      FirTalos.Concrete.resolveHosts sym = .ok hosts ∧
      ConcreteRuntimeRel st.host.runtime w ({} : RuntimeState) ∧
      st.host.failure? = none ∧
      st.host.externals = shiftedConcreteImpl ∧
      runProgram 9 counterSourceImpl effectProgram `main #[.scalar (.uint64 0)] {} =
        .done (ReturnedObservation rt2 (.scalar (.uint64 1))) ∧
      ¬ ConcreteExportTerminatesWith hosts.env target.wasmModule "main" st [.i64 0]
          (RefinedReturnPost rt2 (.scalar (.uint64 1)) .uint64 []) := by
  have hSpecCounter : ∀ req rt resp,
      counterSourceImpl.call req rt = .ok resp → tickNondetSpec req rt resp :=
    counterSourceImpl_satisfies_tickNondetSpec
  have hSpecShifted : ∀ req rt resp,
      shiftedSourceImpl.call req rt = .ok resp → tickNondetSpec req rt resp := by
    intro req rt resp hCall
    unfold shiftedSourceImpl at hCall
    dsimp only at hCall
    split at hCall
    · rename_i hName
      cases hArg : (req.args[0]? : Option Value) with
      | none => simp [hArg] at hCall
      | some val =>
          cases val with
          | scalar sv =>
              cases sv with
              | uint64 n =>
                  simp only [hArg, Except.ok.injEq] at hCall
                  subst resp
                  exact ⟨beq_iff_eq.mp hName, rfl, rfl, rfl, ⟨_, rfl⟩⟩
              | _ => simp [hArg] at hCall
          | _ => simp [hArg] at hCall
    · simp at hCall
  have hShiftedRef : EffectfulHandlerRefines shiftedConcreteImpl shiftedSourceImpl := by
    intro crt w rt arg sResp hRel hCall
    have hOk : shiftedSourceImpl.call (tickRequest arg) rt =
        .ok { value := .scalar (.uint64 (arg + UInt64.ofNat rt.world + 1))
              heap := rt.heap
              nextLocation := rt.nextLocation
              world := rt.world + 1 } := rfl
    have hEq : sResp = { value := .scalar (.uint64 (arg + UInt64.ofNat rt.world + 1))
                         heap := rt.heap
                         nextLocation := rt.nextLocation
                         world := rt.world + 1 } :=
      Except.ok.inj (hCall.symm.trans hOk)
    subst hEq
    refine ⟨w, { value := .word64 (arg + UInt64.ofNat crt.world + 1), heap := crt.heap,
                 world := crt.world + 1 }, rfl, ?_⟩
    exact {
      witnessExtension := .refl w
      heap := hRel.heap.auxiliary rfl rfl
      value := by rw [hRel.world]; exact .uint64
      world := by rw [hRel.world] }
  obtain ⟨sym, target, hosts, hLow, _, hAdapt, hRes, hMod, _, hSat, hContract⟩ := compiled
  let st : _root_.Wasm.Store Host :=
    { physicalModule.initialStore (α := Host) with
      host := { externals := shiftedConcreteImpl } }
  have hInitRel : ConcreteRuntimeRel st.host.runtime (initialWitness #[] #[]) ({} : RuntimeState) :=
    ConcreteRuntimeRel.moduleInitial #[] #[] []
  let rt1 : RuntimeState :=
    { ({} : RuntimeState) with
      world := 1
      trace := #[semanticExternalEvent (tickRequest 0) (.scalar (.uint64 0))] }
  let rt2 : RuntimeState :=
    { rt1 with
      world := 2
      trace := rt1.trace.push (semanticExternalEvent (tickRequest 0) (.scalar (.uint64 1))) }
  have hCounterRun :
      runProgram 9 counterSourceImpl effectProgram `main #[.scalar (.uint64 0)] {} =
        .done (ReturnedObservation rt2 (.scalar (.uint64 1))) := by
    have hS2 :
        executeStep counterSourceImpl (stateInvoke1 0 {}) =
          .next { waiting1 0 rt1 with control := .yielded (.scalar (.uint64 0)) } := by
      simp [executeStep, coreStep_invoke1, counterSourceImpl, tickRequest, resumeExternal,
        MachineState.withValue, waiting1, rt1, semanticExternalEvent]
    have hS5 :
        executeStep counterSourceImpl (stateInvoke2 0 0 rt1) =
          .next { waiting2 0 0 rt2 with control := .yielded (.scalar (.uint64 1)) } := by
      simp [executeStep, coreStep_invoke2, counterSourceImpl, tickRequest, resumeExternal,
        MachineState.withValue, waiting2, rt2, rt1, semanticExternalEvent]
    simp only [runProgram, run, step0, step1, hS2, step3, step4, hS5, step6, step7, step8_done]
  let srt1 : RuntimeState :=
    { ({} : RuntimeState) with
      world := 1
      trace := #[semanticExternalEvent (tickRequest 0) (.scalar (.uint64 1))] }
  let srt2 : RuntimeState :=
    { srt1 with
      world := 2
      trace := srt1.trace.push (semanticExternalEvent (tickRequest 1) (.scalar (.uint64 3))) }
  have hShiftedRun :
      runProgram 9 shiftedSourceImpl effectProgram `main #[.scalar (.uint64 0)] {} =
        .done (ReturnedObservation srt2 (.scalar (.uint64 3))) := by
    have hS2 :
        executeStep shiftedSourceImpl (stateInvoke1 0 {}) =
          .next { waiting1 0 srt1 with control := .yielded (.scalar (.uint64 1)) } := by
      simp [executeStep, coreStep_invoke1, shiftedSourceImpl, tickRequest, resumeExternal,
        MachineState.withValue, waiting1, srt1, semanticExternalEvent]
    have hS5 :
        executeStep shiftedSourceImpl (stateInvoke2 0 1 srt1) =
          .next { waiting2 0 1 srt2 with control := .yielded (.scalar (.uint64 3)) } := by
      simp [executeStep, coreStep_invoke2, shiftedSourceImpl, tickRequest, resumeExternal,
        MachineState.withValue, waiting2, srt2, srt1, semanticExternalEvent]
    simp only [runProgram, run, step0, step1, hS2, step3, step4, hS5, step6, step7, step8_done]
  obtain ⟨_, _, _, u2, _, _, _, _, _, hVEq, _, _, _, _, _, _, _, hShiftedExp⟩ :=
    effectful_return_preservation hMod hSat hContract shiftedSourceImpl shiftedConcreteImpl
      hShiftedRef {} st (initialWitness #[] #[]) hInitRel rfl 0 hShiftedRun rfl
  have hu2 : u2 = 3 := by
    cases hVEq
    rfl
  subst hu2
  refine ⟨hSpecCounter, hSpecShifted, hShiftedRef, sym, target, hosts, st, initialWitness #[] #[],
    rt2, hLow, hAdapt, hRes, hInitRel, rfl, rfl, hCounterRun, ?_⟩
  intro hCounterExp
  obtain ⟨idx1, hExp1, bound1, hRun1⟩ := hCounterExp
  obtain ⟨idx2, hExp2, bound2, hRun2⟩ := hShiftedExp []
  rw [hExp1] at hExp2
  cases Option.some.inj hExp2
  let k := max bound1 bound2
  obtain ⟨vs1, last1, hOk1, hPost1⟩ := hRun1 k (Nat.le_max_left _ _)
  obtain ⟨vs2, last2, hOk2, hPost2, _, _⟩ := hRun2 k (Nat.le_max_right _ _)
  rw [hOk1] at hOk2
  cases hOk2
  obtain ⟨_, _, _, _, hVal1, hVs1⟩ := hPost1
  obtain ⟨_, _, _, _, hVal2, hVs2⟩ := hPost2
  rw [hVs1] at hVs2
  cases hVs2
  cases hVal1 with
  | word32 vr1 => cases vr1
  | float32Bits vr1 => cases vr1
  | float64Bits vr1 => cases vr1
  | word64 vr1 =>
      cases vr1
      cases hVal2 with
      | word64 vr2 => cases vr2

/-- The three pure result laws in the compiler frame are conditional.
Every successful source tick changes the world, so even the shifted
implementation satisfies all three laws while failing to refine tick. -/
theorem pure_laws_do_not_select_tick :
    (∀ J : ConcreteExternalImpl,
      J.IntegerResultRefines counterSourceImpl ∧
      FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines J counterSourceImpl ∧
      FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines J counterSourceImpl) ∧
    ¬ EffectfulHandlerRefines shiftedConcreteImpl counterSourceImpl := by
  have changes {req : ExternalRequest} {rt : RuntimeState} {resp : ExternalResponse}
      (ok : counterSourceImpl.call req rt = .ok resp) : resp.world ≠ rt.world := by
    have next := (counterSourceImpl_satisfies_tickNondetSpec req rt resp ok).2.2.2.1
    rw [next]
    exact Nat.succ_ne_self _
  constructor
  · intro J
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ ok
      exact False.elim (changes ok rfl)
    · intro _ _ _ _ _ _ _ _ _ _ ok
      exact False.elim (changes ok rfl)
    · intro _ _ _ _ _ _ _ _ ok
      exact False.elim (changes ok rfl)
  · intro refines
    let st : _root_.Wasm.Store Host :=
      { physicalModule.initialStore (α := Host) with
        host := { externals := shiftedConcreteImpl } }
    have rel : ConcreteRuntimeRel st.host.runtime (initialWitness #[] #[]) ({} : RuntimeState) :=
      ConcreteRuntimeRel.moduleInitial #[] #[] []
    let resp : ExternalResponse :=
      { value := .scalar (.uint64 0), heap := [], nextLocation := 0, world := 1 }
    obtain ⟨_, concrete, call, related⟩ := refines _ _ _ 0 resp rel rfl
    obtain ⟨v, lane, value⟩ := valueRel_uint64_inv related.value
    have shifted : concrete = { value := .word64 1, heap := st.host.runtime.heap, world := 1 } :=
      Except.ok.inj call.symm
    rw [shifted] at lane
    change Value.scalar (.uint64 0) = .scalar (.uint64 v) at value
    cases value
    exact (by decide : (1 : UInt64) ≠ 0) (LaneValue.word64.inj lane)

/-- Swapping the two recorded external events at `(a = 0, world = 0)` violates
`ConcreteTraceRel`: the return postcondition genuinely enforces ordered effects. -/
theorem swapped_trace_rejected (w : RefinementWitness) :
    let ev1 := semanticExternalEvent (tickRequest 0) (.scalar (.uint64 0))
    let ev2 := semanticExternalEvent (tickRequest 0) (.scalar (.uint64 1))
    let cev1 := (tickConcreteRequest 0).event (.word64 0)
    let cev2 := (tickConcreteRequest 0).event (.word64 1)
    ConcreteTraceRel w #[cev1, cev2] #[ev1, ev2] ∧
    ¬ ConcreteTraceRel w #[cev2, cev1] #[ev1, ev2] := by
  intro ev1 ev2 cev1 cev2
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro idx ce se hce hse
    cases idx with
    | zero =>
        have hce0 : ce = cev1 := Option.some.inj (hce.symm.trans rfl)
        have hse0 : se = ev1 := Option.some.inj (hse.symm.trans rfl)
        subst hce0 hse0
        exact (tickRequestRel w 0).event (.refl w) .uint64
    | succ idx =>
        cases idx with
        | zero =>
            have hce1 : ce = cev2 := Option.some.inj (hce.symm.trans rfl)
            have hse1 : se = ev2 := Option.some.inj (hse.symm.trans rfl)
            subst hce1 hse1
            exact (tickRequestRel w 0).event (.refl w) .uint64
        | succ _ => simp at hce
  · intro hSwap
    have hEv0 := hSwap.events 0 cev2 ev1 rfl rfl
    have hRes := hEv0.result
    cases hRes

end FirBlueprint.Targets.EffectfulNamedReturn

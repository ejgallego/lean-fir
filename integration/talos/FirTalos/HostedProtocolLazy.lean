module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.ExportRoutingRefinementTransfer
public import FirTalos.HostedGeneralLazyEntry
public import FirTalos.HostedGeneralEntry
public import FirTalos.HostedCompileResolves
public import FirTalos.HostedCacheGenuine
import all FirTalos.HostedCacheStep
import all FirTalos.HostedDirectCall
import all Fir.Wasm.Validate
import all FirTalos.HostedBackend

/-!
# Plain protocol cold-miss reachability for routed lazy exports

Derives the reached pre-tail evaluator state on a cold cache miss directly on
`ExportRoutingRefinement.protocolStep` over BOTH allocators (`{reuse : FirTalos.Concrete.Hosting}`),
using ONLY the plain lowering (`Fir.Wasm.lower mod.program = .ok m`),
symbolic validation (`validateModule m = .ok ()`), and `AdaptedLayout` (NO
`hLower` on routed code and NO assumed successful `adapt` of the raw lowering):

1. `resolveHostsIn_of_lowerProgram`: unconditional `resolveHostsIn reuse m`
   for any typed `bits32` program lowered by `Fir.Wasm.lower`.
2. `protocol_lowered_evaluator`: recovers the exact pre-tail lowered symbolic
   function `fnSym`, adapted Wasm function `fOrig`, instruction body
   `evalProg ++ functionTerminal m fnSym`, result soundness, validation flow,
   and local-name uniqueness directly from `lower + validateModule + AdaptedLayout`.
3. `protocol_slot_hit`, `protocol_slot_miss_step`, `protocol_path_miss_to_original`,
   and `protocol_slot_publish_step`: exact protocol-machine stepping on
   `protocolStep` for arbitrary guard-nesting depth `k ≥ 0` (handling repeated
   export requests cleanly without relying on opaque `BEq` reflexivity), plus
   8-step cache publication over `{reuse : FirTalos.Concrete.Hosting}` using only `Tables m pre`.
4. `ProtocolColdMissReached` and `protocol_coldMiss_reached`: bundles the
   complete reached pre-tail evaluator state at `(n = 2, time = 3 * guards.length)`
   on a cold miss (`input.rt.globals.lookup entry = none`), with `InstanceImage`,
   `CacheRows`, `MemRel`, `LocalImage`, `KindSound`, and `BinderNamesUnique`.
5. `compiled_meetsContract_of_closedLazy_protocol`: consuming theorem wired
   directly into `ExportRoutingRefinement.compiled_meetsContract_of_protocol`
   over `{reuse : FirTalos.Concrete.Hosting}`, exposing the exact remaining protocol-step
   continuation and warm-hit premises explicitly.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement

open private cache_atomic_get cache_atomic_set cache_atomic_const_one
  cacheSetStep_preserves_globals from FirTalos.HostedCacheStep
open private findDecl_of_nameUnique_mem
  from FirTalos.HostedBackend
open private validateFunction_checked from FirTalos.HostedDirectCall
open private declarationNames_nodup from Fir.Wasm.Validate

/-! ## 1. Protocol Machine Abbreviation & Host Resolution on Plain Lowering -/

/-- Exact step function used by `protocolRawFromIn` / `ProtocolBehaves`. -/
abbrev protocolMachine (p : Plan) (pre : Wasm.Module) (env : Wasm.HostEnv Host)
    (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome) :
    Nat → StructuredWasmState Host →
      Sum HostedOutcome (StructuredWasmState Host) :=
  protocolStep p pre env (fun s => s.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap)

/-- Unconditional concrete host resolution on the plain lowering `m` over BOTH
allocators (`reuse = .frontier` and `reuse = .lists _`). -/
theorem resolveHostsIn_of_lowerProgram (reuse : FirTalos.Concrete.Hosting)
    {program : ImpureProgram} {m : Fir.Wasm.Module}
    (typed : Spec.TypedImpureProgram .bits32 program)
    (lowered : Fir.Wasm.lower program = .ok m)
    (valid : validateModule m = .ok ()) :
    ∃ hosts, FirTalos.Concrete.resolveHostsIn reuse m = .ok hosts := by
  obtain ⟨hosts, hRes⟩ :=
    FirTalos.HostedCompileResolves.resolveHosts_of_lowerProgram typed lowered valid
  cases reuse with
  | frontier => exact ⟨hosts, hRes⟩
  | lists _ => exact FirTalos.Concrete.resolveHosts_reuse hRes

/-- Any compiled artifact whose plain lowering equals `m` matches `reordered_of_compile`
at that exact `m` (by determinism of `Fir.Wasm.lower`). -/
theorem reordered_of_compile_eq {program : ImpureProgram} {entries : Array Name} {entry : Name}
    {m : Fir.Wasm.Module}
    (art : CompiledArtifact FirTalos.hostedBackend program entries entry)
    (lowered : Fir.Wasm.lower program = .ok m) :
    ∃ n r, Reordered art m n r := by
  obtain ⟨m', n, r, hReord⟩ := reordered_of_compile art
  have hMEq : m' = m := Option.some.inj (by
    have h1 := hReord.lowered.symm.trans lowered
    exact congrArg Except.toOption h1)
  subst m'
  exact ⟨n, r, hReord⟩

/-- The compiler refuses the names of apply functions and closure tables that do not resolve. Every compiled program
therefore has what a run needs for its closures. -/
theorem closuresReady_of_compile {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry) : ClosuresReady mod := by
  have known := closuresResolve_of_compile art.compiled
  obtain ⟨_, _, _, order⟩ := reordered_of_compile art
  obtain ⟨_, _, _, _, noApply, _⟩ := lowerWithClosureTargetFilter_ok_iff.mp order.lowered
  refine ⟨noApply, fun m lowered => ?_⟩
  obtain ⟨n, r, order⟩ := reordered_of_compile_eq art lowered
  have routed := (route_image order.valid order.routed).1.data
  have tails := (eliminateDirectSelfCalls_module_eq order.elim).2.2
  have dispatch : r.module.closureDispatch = m.closureDispatch := by rw [tails, routed]
  have descriptors : r.module.closureDescriptors = m.closureDescriptors := by rw [tails, routed]
  have ops : r.module.runtimeOperations = m.runtimeOperations := by rw [tails, routed]
  rw [order.output] at known
  exact known.of_tables dispatch.symm descriptors.symm ops.symm

/-- Closure tables and cache declarations of the compiled artifact agree with
the plain lowering `m`. -/
theorem reordered_tables_and_start {program : ImpureProgram} {entries : Array Name} {entry : Name}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result} {pre : AdaptedModule}
    {art : CompiledArtifact FirTalos.hostedBackend program entries entry}
    (reord : Reordered art m n r)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (init : TargetInit) (externals : ConcreteExternalImpl) :
    ClosureTables.ofModule art.artifact.symbolic = ClosureTables.ofModule m ∧
    initializeInstance art.artifact init externals =
      (plan m entries).reserve pre.wasmModule.imports.length
        (restoreInput m pre.wasmModule init externals) ∧
    readInstance art.artifact init = projectInput m init ∧
    Available m entries.toList := by
  obtain ⟨img, avail⟩ := route_image reord.valid reord.routed
  obtain ⟨_, _, hModEq⟩ := eliminateDirectSelfCalls_module_eq reord.elim
  obtain ⟨hInit, hProj⟩ := route_tail_start reord.valid reord.routed reord.elim
    reord.output layout init externals
  have hTables : ClosureTables.ofModule art.artifact.symbolic = ClosureTables.ofModule m := by
    have hDisp : art.artifact.symbolic.closureDispatch = m.closureDispatch := by
      rw [reord.output, hModEq, img.data]
    have hDesc : art.artifact.symbolic.closureDescriptors = m.closureDescriptors := by
      rw [reord.output, hModEq, img.data]
    have hOps : art.artifact.symbolic.runtimeOperations = m.runtimeOperations := by
      rw [reord.output, hModEq, img.data]
    simp [ClosureTables.ofModule, hDisp, hDesc, hOps]
  exact ⟨hTables, hInit, hProj, avail⟩

/-! ## 2. Recovering the Original Pre-Tail Evaluator from `lower + validateModule + AdaptedLayout` -/

private theorem protocol_atIndex_of_layout
    {m : Fir.Wasm.Module} {pre : AdaptedModule} {i : Nat}
    (valid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hi : i < m.functions.size) :
    ∃ f, pre.wasmModule.funcs[i]? = some f ∧
      FirTalos.function m m.functions[i]! = .ok f :=
  (Tables.of_layout valid layout).atIndex hi

/-- From the plain lowering `Fir.Wasm.lower mod.program = .ok m`, symbolic
validation `validateModule m = .ok ()`, and `AdaptedLayout m spell pre`, recover
every evaluator compilation/validation/adaptation fact for a `.code` declaration
at its original index `origIdx` (NO `hLower` on routed code, NO `adapt m`). -/
theorem protocol_lowered_evaluator
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code}
    {evalTy : ImpureType} {m : Fir.Wasm.Module} {pre : AdaptedModule} {origIdx : Nat}
    (checked : Spec.checkModule .bits32 mod = true)
    (lowered : Fir.Wasm.lower mod.program = .ok m)
    (valid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (found : mod.program.findDecl? entry = some decl)
    (declCode : decl.value = .code body)
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (hNotVoid : evalTy ≠ .void)
    (foundIdx : m.functions.findIdx? (·.name == entry) = some origIdx) :
    let fnSym := m.functions[origIdx]!
    m.functions[origIdx]? = some fnSym ∧
    fnSym.name = entry ∧
    lowerDeclWithClosureCandidates mod.program (cachedDeclarationNames mod.program) none decl =
      .ok (some fnSym) ∧
    (∃ fOrig, pre.wasmModule.funcs[origIdx]? = some fOrig ∧
      FirTalos.function m fnSym = .ok fOrig) ∧
    (∃ kRet, fnSym.results = #[kRet] ∧
      ∀ ky v, kRet.leanCompatible ky = true → v.matchesType evalTy = true →
        ValueMatchesKind ky v) ∧
    ((fnSym.params.toList ++ fnSym.locals.toList).map fun r => r.fst.name).Nodup ∧
    (∃ fl, checkInstructions (fnCheckContextWithLabels m fnSym []) (some []) fnSym.body =
      .ok fl) := by
  have hi : origIdx < m.functions.size := (selected foundIdx).1
  have hNameEq : m.functions[origIdx]!.name = entry := beq_iff_eq.mp (selected foundIdx).2.1
  have hAtSym : m.functions[origIdx]? = some m.functions[origIdx]! :=
    Array.getElem?_eq_some_getElem! m.functions origIdx hi
  have hMemSym : m.functions[origIdx]! ∈ m.functions := Array.mem_of_getElem? hAtSym
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have hDeclName : decl.name = entry := by simpa [Program.findDecl?] using Array.find?_some found
  have hDecl'Lower := lowered_row_of_name (Spec.checkModule_sound checked).typed.names lowered
    hMemSym hDeclMem (hNameEq.trans hDeclName.symm)
  obtain ⟨fOrig, hOrigRow, hOrigAdapted⟩ := protocol_atIndex_of_layout valid layout hi
  obtain ⟨kRet, hRes, hRetSound⟩ :=
    lowerDeclWithClosureCandidates_resultKind_sound_not_void declCode declTy hNotVoid hDecl'Lower
  have hNd := validateFunction_localsNodup valid hMemSym
  have hFlow : ∃ fl, checkInstructions (fnCheckContextWithLabels m m.functions[origIdx]! [])
      (some []) m.functions[origIdx]!.body = .ok fl :=
    validateFunction_checked valid hMemSym
  exact ⟨hAtSym, hNameEq, hDecl'Lower, ⟨fOrig, hOrigRow, hOrigAdapted⟩,
    ⟨kRet, hRes, hRetSound⟩, hNd, hFlow⟩

/-! ## 3. Protocol-Machine Stepping for Guards, Chains, and Publication -/

private theorem proto_step_atTime
    {p : Plan} {pre : Wasm.Module} {env : Wasm.HostEnv Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {start before after : StructuredWasmState Host} {time : Nat}
    (reached : atTime (protocolMachine p pre env cache trap) start time = .inr before)
    (next : protocolMachine p pre env cache trap time before = .inr after) :
    atTime (protocolMachine p pre env cache trap) start (time + 1) = .inr after := by
  simp only [atTime_succ, reached, next]

private theorem protocolStep_nonCall
    {p : Plan} {pre : Wasm.Module} {env : Wasm.HostEnv Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {time : Nat} {st : StructuredWasmState Host}
    (hNonCall : ∀ l id rest, st.control ≠ .running l (.call id :: rest)) :
    protocolMachine p pre env cache trap time st =
      returnMachine cache trap pre env time st := by
  unfold protocolMachine protocolStep returnMachine
  cases hCtrl : st.control with
  | returning _ | breaking _ _ | halted _ => rfl
  | running ls prog =>
      cases prog with
      | nil => rfl
      | cons inst rest =>
          cases inst with
          | call id => exact False.elim (hNonCall ls id rest hCtrl)
          | _ => rfl

/-- Warm cache hit on `protocolMachine`: five steps return `[value]` with
unchanged store and frames (no `.call` is executed, so the hit path is
independent of how many nested guards sit behind the outermost guard). -/
theorem protocol_slot_hit
    (p : Plan) (pre : Wasm.Module) (env : Wasm.HostEnv Host)
    (s : Slot) (cache : CacheProjection)
    (trap : Nat → Wasm.Store Host → HostedOutcome)
    {start : StructuredWasmState Host} {store : Wasm.Store Host}
    {locals : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {time : Nat}
    {flag : UInt32} {value : Wasm.Value}
    (empty : locals.values = [])
    (nonzero : flag ≠ 0)
    (flagPresent : store.globals.globals[2 * s.slot]? = some (.i32 flag))
    (valuePresent : store.globals.globals[2 * s.slot + 1]? = some value)
    (reached : atTime (protocolMachine p pre env cache trap) start time = .inr
      ⟨store, .running locals
        (.globalGet (2 * s.slot) ::
          .iff 0 0 []
            (.call (pre.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩) :
    atTime (protocolMachine p pre env cache trap) start (time + 5) =
      .inr ⟨store, .returning [value], frames⟩ := by
  let afterFlag : StructuredWasmState Host :=
    ⟨store, .running {locals with values := .i32 flag :: []}
      (.iff 0 0 [] (.call (pre.imports.length + s.evaluator) :: s.publish) ::
        .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩
  let afterIf : StructuredWasmState Host :=
    ⟨store, .running locals [],
      .label 0 [] (.globalGet (2 * s.slot + 1) :: .ret :: rest) :: frames⟩
  let afterLabel : StructuredWasmState Host :=
    ⟨store, .running locals (.globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩
  let afterValue : StructuredWasmState Host :=
    ⟨store, .running {locals with values := value :: []} (.ret :: rest), frames⟩
  have s1 : protocolMachine p pre env cache trap time
      ⟨store, .running locals
        (.globalGet (2 * s.slot) ::
          .iff 0 0 [] (.call (pre.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩ = .inr afterFlag := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    change targetStepWithTerminal hostedAtomic (fun st : Wasm.Store Host => st.host.runtime.trace)
      (readReturn cache) (classifyHeapTrap (viewEvents id) trap) pre env time _ = .inr afterFlag
    simpa [afterFlag, empty] using
      (cache_atomic_get (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        (module := pre) (env := env) (index := 2 * s.slot) (store := store)
        (locals := locals) (rest := .iff 0 0 []
          (.call (pre.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest)
        (frames := frames) (value := .i32 flag) (n := time) rfl flagPresent)
  have at1 := proto_step_atTime reached s1
  have s2 : protocolMachine p pre env cache trap (time + 1) afterFlag = .inr afterIf := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    cases locals
    simp_all [returnMachine, targetStepWithTerminal, afterFlag, afterIf]
  have at2 := proto_step_atTime at1 s2
  have s3 : protocolMachine p pre env cache trap (time + 2) afterIf = .inr afterLabel := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    cases locals
    simp_all [returnMachine, targetStepWithTerminal, afterIf, afterLabel]
  have at3 := proto_step_atTime at2 s3
  have s4 : protocolMachine p pre env cache trap (time + 3) afterLabel = .inr afterValue := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    change targetStepWithTerminal hostedAtomic (fun st : Wasm.Store Host => st.host.runtime.trace)
      (readReturn cache) (classifyHeapTrap (viewEvents id) trap) pre env (time + 3)
      afterLabel = .inr afterValue
    simpa [afterLabel, afterValue, empty] using
      (cache_atomic_get (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        (module := pre) (env := env) (index := 2 * s.slot + 1) (store := store)
        (locals := locals) (rest := .ret :: rest) (frames := frames) (value := value)
        (n := time + 3) rfl valuePresent)
  have at4 := proto_step_atTime at3 s4
  have s5 : protocolMachine p pre env cache trap (time + 4) afterValue =
      .inr ⟨store, .returning [value], frames⟩ := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    cases locals
    simp_all [returnMachine, targetStepWithTerminal, afterValue]
  simpa [Nat.add_assoc] using proto_step_atTime at4 s5

/-- Single cold-miss step on `protocolMachine`: a zero flag dispatches through
`p.lookup pre s.evaluator` in three steps, pushing `s.publish` and `s.read`. -/
theorem protocol_slot_miss_step
    (p : Plan) (pre : Wasm.Module) (env : Wasm.HostEnv Host)
    (s : Slot) (cache : CacheProjection)
    (trap : Nat → Wasm.Store Host → HostedOutcome)
    {start : StructuredWasmState Host} {store : Wasm.Store Host}
    {locals : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {time : Nat}
    {f : Wasm.Function}
    (evalLookup : p.lookup pre s.evaluator = some f)
    (params : f.params = [])
    (results : f.results = [abiKind s.kind])
    (flagPresent : store.globals.globals[2 * s.slot]? = some (.i32 0))
    (reached : atTime (protocolMachine p pre env cache trap) start time = .inr
      ⟨store, .running locals
        (.globalGet (2 * s.slot) ::
          .iff 0 0 []
            (.call (pre.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩) :
    atTime (protocolMachine p pre env cache trap) start (time + 3) =
      .inr ⟨store, .running (f.toLocals []) f.body,
        .call 1 locals.values locals s.publish ::
        .label 0 locals.values (s.read ++ rest) :: frames⟩ := by
  let afterFlag : StructuredWasmState Host :=
    ⟨store, .running {locals with values := .i32 0 :: locals.values}
      (.iff 0 0 [] (.call (pre.imports.length + s.evaluator) :: s.publish) ::
        .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩
  let afterIf : StructuredWasmState Host :=
    ⟨store, .running locals (.call (pre.imports.length + s.evaluator) :: s.publish),
      .label 0 locals.values (s.read ++ rest) :: frames⟩
  let evalAfter : StructuredWasmState Host :=
    ⟨store, .running (f.toLocals []) f.body,
      .call 1 locals.values locals s.publish ::
      .label 0 locals.values (s.read ++ rest) :: frames⟩
  have s1 : protocolMachine p pre env cache trap time
      ⟨store, .running locals
        (.globalGet (2 * s.slot) ::
          .iff 0 0 [] (.call (pre.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩ = .inr afterFlag := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    change targetStepWithTerminal hostedAtomic (fun st : Wasm.Store Host => st.host.runtime.trace)
      (readReturn cache) (classifyHeapTrap (viewEvents id) trap) pre env time _ = .inr afterFlag
    simpa [afterFlag] using
      (cache_atomic_get (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        (module := pre) (env := env) (index := 2 * s.slot) (store := store)
        (locals := locals) (rest := .iff 0 0 []
          (.call (pre.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest)
        (frames := frames) (value := .i32 0) rfl flagPresent)
  have at1 := proto_step_atTime reached s1
  have s2 : protocolMachine p pre env cache trap (time + 1) afterFlag = .inr afterIf := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    cases locals with
    | mk ps ls stack =>
        simp [returnMachine, targetStepWithTerminal, afterFlag, afterIf, Slot.read]
  have at2 := proto_step_atTime at1 s2
  have hNotImp : pre.imports[pre.imports.length + s.evaluator]? = none :=
    List.getElem?_eq_none (Nat.le_add_right _ _)
  have hSub : pre.imports.length + s.evaluator - pre.imports.length = s.evaluator :=
    Nat.add_sub_cancel_left _ _
  have hNumParams : f.numParams = 0 := by simp [Wasm.Function.numParams, params]
  have hResLen : f.results.length = 1 := by simp [results]
  have s3 : protocolMachine p pre env cache trap (time + 2) afterIf = .inr evalAfter := by
    unfold protocolMachine protocolStep
    dsimp only [afterIf]
    rw [hNotImp, hSub, evalLookup]
    simp [evalAfter, hNumParams, hResLen]
  simpa [Nat.add_assoc] using proto_step_atTime at2 s3

/-- Exact frame stack pushed by unwinding a chain of `guards` (outermost first)
in `protocolMachine` on a cold miss. When `guards = []`, the stack is empty;
when `guards = [s]`, it is `[.call 1 [] (guardLocals s) s.publish, .label 0 [] s.read]`. -/
def protocolGuardFrames (imports : Nat) : List Slot → List StructuredWasmFrame
  | [] => []
  | s :: rest =>
      protocolGuardFrames imports rest ++
        [.call 1 [] ((s.entry imports).toLocals []) s.publish,
         .label 0 [] s.read]

private theorem protocol_row_signature
    {m : Fir.Wasm.Module} {pre : Wasm.Module} {entries : Array Name} {origIdx : Nat}
    {s : Slot} {r : Row}
    (before : Tables m pre)
    (available : Available m entries.toList)
    (entry : ForEntry m entries.toList origIdx s)
    (walk : Path m entries.toList (plan m entries) origIdx r) :
    ∀ idx, (plan m entries).row idx = r →
      ∃ f, (plan m entries).lookup pre idx = some f ∧
        f.params = [] ∧ f.results = [abiKind s.kind] := by
  intro idx hRow
  rw [Plan.lookup, hRow]
  cases walk with
  | original =>
      obtain ⟨f, hAt, hOk⟩ := before.atIndex (selected entry.selected).1
      obtain ⟨hP, _, hR⟩ := function_preserves_signature hOk
      have hArgs := (valid_initializer before.valid entry.initializer entry.selected).1
      obtain ⟨kind, _, hOne, _⟩ := available s.name entry.requested s.slot origIdx
        entry.valid.slot entry.selected
      have hSame := entry.kind
      rw [hOne] at hSame
      have hEq : kind = s.kind := Option.some.inj hSame
      exact ⟨f, hAt, by simp [hP, hArgs], by simp [hR, hOne, hEq]⟩
  | @cached t _ other =>
      exact ⟨_, rfl, rfl, by rw [(entry.unique other).2.2.1]; rfl⟩

/-- **Arbitrary-depth protocol cold-miss unwinding (`protocol_path_miss_to_original`):**
Inducts over `Path m entries.toList (plan m entries) origIdx r`, handling ANY
number of repeated guard wrappers `k ≥ 0` WITHOUT relying on `BEq` reflexivity.
Reaches the exact original pre-tail evaluator `pre.funcs[origIdx]? = some fOrig`
in `3 * guards.length` steps, with `protocolGuardFrames pre.imports.length guards ++ frames`. -/
theorem protocol_path_miss_to_original
    {m : Fir.Wasm.Module} {pre : Wasm.Module} {entries : Array Name}
    {env : Wasm.HostEnv Host} {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome}
    {start : StructuredWasmState Host} {store : Wasm.Store Host}
    {origIdx : Nat} {r : Row}
    (before : Tables m pre)
    (available : Available m entries.toList)
    (hi : origIdx < m.functions.size)
    (walk : Path m entries.toList (plan m entries) origIdx r)
    (cold : ∀ slot, m.initializers.findIdx? (· == m.functions[origIdx]!.name) = some slot →
      store.globals.globals[2 * slot]? = some (.i32 0)) :
    ∀ {curIdx time : Nat} {curFn : Wasm.Function} {frames : List StructuredWasmFrame},
      (plan m entries).row curIdx = r →
      (plan m entries).lookup pre curIdx = some curFn →
      atTime (protocolMachine (plan m entries) pre env cache trap) start time =
        .inr ⟨store, .running (curFn.toLocals []) curFn.body, frames⟩ →
      ∃ fOrig guards,
        pre.funcs[origIdx]? = some fOrig ∧
        FirTalos.function m m.functions[origIdx]! = .ok fOrig ∧
        (∀ s ∈ guards, ForEntry m entries.toList origIdx s) ∧
        (guards = [] ↔ r = .original origIdx) ∧
        atTime (protocolMachine (plan m entries) pre env cache trap) start
          (time + 3 * guards.length) =
          .inr ⟨store, .running (fOrig.toLocals []) fOrig.body,
            protocolGuardFrames pre.imports.length guards ++ frames⟩ := by
  induction walk with
  | original =>
      intro curIdx time curFn frames hRow hLook hReached
      obtain ⟨fOrig, hAt, hOk⟩ := before.atIndex hi
      rw [Plan.lookup, hRow] at hLook
      have hFnEq : curFn = fOrig := Option.some.inj (hLook.symm.trans hAt)
      subst curFn
      exact ⟨fOrig, [], hAt, hOk, (fun _ h => nomatch h), ⟨fun _ => rfl, fun _ => rfl⟩,
        by simpa [protocolGuardFrames] using hReached⟩
  | @cached s aliasName entry privIdx inTable restWalk ih =>
      intro curIdx time curFn frames hRow hLook hReached
      rw [Plan.lookup, hRow] at hLook
      have hFnEq : curFn = s.entry pre.imports.length := Option.some.inj hLook.symm
      subst curFn
      obtain ⟨nextFn, hNextLook, hNextParams, hNextResults⟩ :=
        protocol_row_signature before available entry restWalk s.evaluator rfl
      have hSlotEq : m.initializers.findIdx? (· == m.functions[origIdx]!.name) = some s.slot := by
        rw [entry.name_eq]
        exact entry.valid.slot
      have hFlag0 : store.globals.globals[2 * s.slot]? = some (.i32 0) := cold s.slot hSlotEq
      have hStep3 : atTime (protocolMachine (plan m entries) pre env cache trap) start (time + 3) =
          .inr ⟨store, .running (nextFn.toLocals []) nextFn.body,
            .call 1 [] ((s.entry pre.imports.length).toLocals []) s.publish ::
            .label 0 [] s.read :: frames⟩ := by
        have hMiss := protocol_slot_miss_step (plan m entries) pre env s cache trap
          (start := start) (store := store)
          (locals := (s.entry pre.imports.length).toLocals [])
          (rest := []) (frames := frames) (time := time)
          hNextLook hNextParams hNextResults hFlag0 (by
            simpa [Slot.entry, Slot.read] using hReached)
        simpa [Wasm.Function.toLocals] using hMiss
      obtain ⟨fOrig, tailGuards, hOrigRow, hOrigOk, hTailValid, _, hTailReached⟩ :=
        ih rfl hNextLook hStep3
      refine ⟨fOrig, s :: tailGuards, hOrigRow, hOrigOk, ?_, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | hMem
        · exact entry
        · exact hTailValid t hMem
      · simp
      · simp only [protocolGuardFrames, List.length_cons, List.append_assoc, List.cons_append,
          List.nil_append]
        have hTimeEq : time + 3 * (tailGuards.length + 1) = time + 3 + 3 * tailGuards.length := by
          omega
        rw [hTimeEq]
        exact hTailReached

/-- Protocol-level import call step using ONLY `Tables m pre` and
`resolveHostsIn reuse m = .ok hosts` (NO `adapt m` required!). -/
theorem protocol_runtime_return_step
    {reuse : FirTalos.Concrete.Hosting} {m : Fir.Wasm.Module} {pre : Wasm.Module}
    {p : Plan} {hosts : FirTalos.Concrete.ResolvedHosts}
    {op : RuntimeOp} {id : Nat} {hf : Wasm.HostFn Host}
    {initial final : Wasm.Store Host} {args results : List Wasm.Value}
    (before : Tables m pre)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse m = .ok hosts)
    (called : callIndex? m (.runtime op) = some id)
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some hf)
    (params : op.signature.params.size = args.length)
    (output : op.signature.results.size = results.length)
    (invoke : hf.invoke initial args = .Return results final)
    (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (ls : Wasm.Locals) (below : List Wasm.Value) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (time : Nat) :
    protocolMachine p pre hosts.env cache trap time
      ⟨initial, .running {ls with values := args.reverse ++ below} (.call id :: rest), frames⟩ =
      .inr ⟨final, .running {ls with values := results ++ below} rest, frames⟩ := by
  obtain ⟨si, found, key⟩ := runtimeImport_at_of_callIndex called
  obtain ⟨host, placed, picked, signature⟩ := resolveHostsIn_runtime_at resolved found key
  rw [selected] at picked
  have hHfEq : host.function = hf := (Option.some.inj picked).symm
  have hImpAt : pre.imports[id]? = some (importDecl si) := by
    rw [before.imports, List.getElem?_map, Array.getElem?_toList, found]
    rfl
  have hEnvAt : hosts.env.funcs[id]? = some hf := by
    simp [FirTalos.Concrete.ResolvedHosts.env, placed, hHfEq]
  have hArity : (importDecl si).params.length = args.length := by
    simp [importDecl, signature, params]
  have hCount : (importDecl si).results.length = results.length := by
    simp [importDecl, signature, output]
  have hExec : Wasm.execOne 1 pre initial {ls with values := args.reverse ++ below}
      (.call id) hosts.env = .Fallthrough final {ls with values := results ++ below} := by
    have hTake : (args.reverse ++ below).take args.length = args.reverse := by simp
    have hDrop : (args.reverse ++ below).drop args.length = below := by simp
    simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, hImpAt, hEnvAt, hArity, hTake, hDrop,
      List.reverse_reverse, invoke, hCount, List.take_length]
  unfold protocolMachine protocolStep
  dsimp only
  rw [hImpAt]
  simp only [targetStepWithTerminal, hImpAt, hExec]

/-- Eight-step publication of a returned value in `protocolMachine` over BOTH
allocators (`{reuse : FirTalos.Concrete.Hosting}`) using ONLY `Tables m pre` and `resolveHostsIn reuse m`
(NO `adapt m` required!). -/
theorem protocol_slot_publish_step
    {reuse : FirTalos.Concrete.Hosting} {m : Fir.Wasm.Module} {pre : Wasm.Module}
    {p : Plan} {hosts : FirTalos.Concrete.ResolvedHosts}
    (s : Slot) (cache : CacheProjection)
    (trap : Nat → Wasm.Store Host → HostedOutcome)
    (before : Tables m pre)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse m = .ok hosts)
    (called : callIndex? m (.runtime (.cacheSet s.name s.kind)) = some s.mark)
    {start : StructuredWasmState Host} {store afterCacheStore : Wasm.Store Host}
    {locals : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {time : Nat} {physical : Wasm.Value}
    {valueCellValue flagCellValue : Wasm.Value}
    (valueCell : store.globals.globals[2 * s.slot + 1]? = some valueCellValue)
    (flagCell : store.globals.globals[2 * s.slot]? = some flagCellValue)
    {memTables : ClosureTables} {memHeap : Spec.Heap .bits32} {memMap : AddrMap}
    (hMem : MemRel reuse memTables memHeap store.host.runtime.heap memMap)
    (fine : FirTalos.Concrete.Fine memTables memHeap memMap store [physical] (.cacheSet s.name s.kind))
    (operation : cacheSetStep s.name s.kind store [physical] =
      .Return [physical] afterCacheStore)
    (reached : atTime (protocolMachine p pre hosts.env cache trap) start time = .inr
      ⟨store, .returning [physical],
        .call 1 [] locals s.publish :: .label 0 [] (s.read ++ rest) :: frames⟩) :
    atTime (protocolMachine p pre hosts.env cache trap) start (time + 8) =
      .inr ⟨writeWasmGlobal
        (writeWasmGlobal afterCacheStore (2 * s.slot + 1) physical)
        (2 * s.slot) (.i32 1),
        .returning [physical], frames⟩ := by
  let valueIndex := 2 * s.slot + 1
  let flagIndex := 2 * s.slot
  let readRest := s.read ++ rest
  let branchFrames := .label 0 [] readRest :: frames
  let publishRest : Wasm.Program :=
    [.globalSet valueIndex, .const 1, .globalSet flagIndex]
  let afterEvaluatorReturn : StructuredWasmState Host :=
    ⟨store, .running {locals with values := [physical]} s.publish, branchFrames⟩
  let afterCacheReturn : StructuredWasmState Host :=
    ⟨afterCacheStore, .running {locals with values := [physical]} publishRest, branchFrames⟩
  let valueStore := writeWasmGlobal afterCacheStore valueIndex physical
  let afterValue : StructuredWasmState Host :=
    ⟨valueStore, .running {locals with values := []} (.const 1 :: .globalSet flagIndex :: []),
      branchFrames⟩
  let afterConst : StructuredWasmState Host :=
    ⟨valueStore, .running {locals with values := [.i32 1]} (.globalSet flagIndex :: []),
      branchFrames⟩
  let publishedStore := writeWasmGlobal valueStore flagIndex (.i32 1)
  let afterPublished : StructuredWasmState Host :=
    ⟨publishedStore, .running {locals with values := []} [], branchFrames⟩
  let afterLabel : StructuredWasmState Host :=
    ⟨publishedStore, .running {locals with values := []} readRest, frames⟩
  let afterRead : StructuredWasmState Host :=
    ⟨publishedStore, .running {locals with values := [physical]} (.ret :: rest), frames⟩
  have s1 : protocolMachine p pre hosts.env cache trap time
      ⟨store, .returning [physical],
        .call 1 [] locals s.publish :: branchFrames⟩ = .inr afterEvaluatorReturn := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    simp [returnMachine, targetStepWithTerminal, afterEvaluatorReturn, branchFrames]
  have at1 := proto_step_atTime reached s1
  have hHostSel : FirTalos.Concrete.hostFnIn? reuse (.cacheSet s.name s.kind) =
      some (reuse.wrap (.cacheSet s.name s.kind) (cacheSetFn s.name s.kind)) :=
    (hostFnIn?_plain (op := .cacheSet s.name s.kind) rfl reuse).trans rfl
  have s2 : protocolMachine p pre hosts.env cache trap (time + 1)
      afterEvaluatorReturn = .inr afterCacheReturn := by
    have hStep := protocol_runtime_return_step (p := p) before resolved called hHostSel
      rfl rfl ((FirTalos.Concrete.Hosting.wrap_cacheSet hMem fine).trans (by simpa [cacheSetFn] using operation)) cache trap locals [] publishRest
      branchFrames (time + 1)
    simpa [afterEvaluatorReturn, afterCacheReturn, branchFrames, publishRest,
      valueIndex, flagIndex, Slot.publish, List.reverse_cons, List.reverse_nil,
      List.nil_append] using hStep
  have at2 := proto_step_atTime at1 s2
  have valueFound : afterCacheStore.globals.globals[valueIndex]? = some valueCellValue := by
    rw [cacheSetStep_preserves_globals operation]
    simpa [valueIndex] using valueCell
  have s3 : protocolMachine p pre hosts.env cache trap (time + 2)
      afterCacheReturn = .inr afterValue := by
    rw [protocolStep_nonCall (by intro _ _ _ h; dsimp only [afterCacheReturn, publishRest] at h; cases h)]
    change targetStepWithTerminal hostedAtomic
      (fun st : Wasm.Store Host => st.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) pre hosts.env (time + 2)
      afterCacheReturn = .inr afterValue
    simpa [afterCacheReturn, afterValue, valueStore, publishRest, valueIndex, flagIndex] using
      (cache_atomic_set (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        pre hosts.env (index := valueIndex) (store := afterCacheStore)
        (locals := locals) (below := []) (rest := .const 1 :: .globalSet flagIndex :: [])
        (frames := branchFrames) (value := physical) (old := valueCellValue)
        (n := time + 2) rfl valueFound)
  have at3 := proto_step_atTime at2 s3
  have s4 : protocolMachine p pre hosts.env cache trap (time + 3)
      afterValue = .inr afterConst := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    change targetStepWithTerminal hostedAtomic
      (fun st : Wasm.Store Host => st.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) pre hosts.env (time + 3)
      afterValue = .inr afterConst
    simpa [afterValue, afterConst] using
      (cache_atomic_const_one (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        pre hosts.env (store := valueStore)
        (locals := {locals with values := []})
        (rest := .globalSet flagIndex :: []) (frames := branchFrames)
        (n := time + 3) rfl)
  have at4 := proto_step_atTime at3 s4
  have flagFound : valueStore.globals.globals[flagIndex]? = some flagCellValue := by
    change (writeWasmGlobal afterCacheStore valueIndex physical).globals.globals[flagIndex]? =
      some flagCellValue
    rw [writeWasmGlobal_get_ne (by simp [valueIndex, flagIndex])]
    rw [cacheSetStep_preserves_globals operation]
    simpa [flagIndex] using flagCell
  have s5 : protocolMachine p pre hosts.env cache trap (time + 4)
      afterConst = .inr afterPublished := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    change targetStepWithTerminal hostedAtomic
      (fun st : Wasm.Store Host => st.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) pre hosts.env (time + 4)
      afterConst = .inr afterPublished
    simpa [afterConst, afterPublished, publishedStore, valueStore, flagIndex] using
      (cache_atomic_set (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        pre hosts.env (index := flagIndex) (store := valueStore)
        (locals := locals) (below := []) (rest := []) (frames := branchFrames)
        (value := .i32 1) (old := flagCellValue) (n := time + 4) rfl flagFound)
  have at5 := proto_step_atTime at4 s5
  have s6 : protocolMachine p pre hosts.env cache trap (time + 5)
      afterPublished = .inr afterLabel := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    simp [returnMachine, targetStepWithTerminal, afterPublished, afterLabel,
      branchFrames, readRest, Slot.read]
  have at6 := proto_step_atTime at5 s6
  have publishedValue : publishedStore.globals.globals[valueIndex]? = some physical := by
    change (writeWasmGlobal valueStore flagIndex (.i32 1)).globals.globals[valueIndex]? =
      some physical
    rw [writeWasmGlobal_get_ne (by simp [valueIndex, flagIndex])]
    exact writeWasmGlobal_get_self valueFound
  have s7 : protocolMachine p pre hosts.env cache trap (time + 6)
      afterLabel = .inr afterRead := by
    rw [protocolStep_nonCall (by intro _ _ _ h; dsimp only [afterLabel, readRest, Slot.read] at h; cases h)]
    change targetStepWithTerminal hostedAtomic
      (fun st : Wasm.Store Host => st.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) pre hosts.env (time + 6)
      afterLabel = .inr afterRead
    simpa [afterLabel, afterRead, readRest, Slot.read] using
      (cache_atomic_get (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        pre hosts.env (index := valueIndex) (store := publishedStore)
        (locals := {locals with values := []}) (rest := .ret :: rest) (frames := frames)
        (value := physical) (n := time + 6) rfl publishedValue)
  have at7 := proto_step_atTime at6 s7
  have s8 : protocolMachine p pre hosts.env cache trap (time + 7)
      afterRead = .inr ⟨publishedStore, .returning [physical], frames⟩ := by
    rw [protocolStep_nonCall (by intro _ _ _ h; cases h)]
    simp [returnMachine, targetStepWithTerminal, afterRead]
  simpa [publishedStore, valueStore, valueIndex, flagIndex, Nat.add_assoc] using
    proto_step_atTime at7 s8

/-! ## 4. Complete Reached Pre-Tail Evaluator State on Cold Miss -/

/-- Complete reached pre-tail evaluator state on a cold cache miss
(`input.rt.globals.lookup entry = none`) in `protocolMachine (plan m entries) pre.wasmModule`,
for arbitrary `{reuse : FirTalos.Concrete.Hosting}`, using ONLY `Fir.Wasm.lower mod.program = .ok m`,
`validateModule m = .ok ()`, and `AdaptedLayout m Fir.Wasm.Symbol.spelling pre`.
Bundles EVERY invariant required to drive a `protocolStep` source-step simulation
induction from `(n = 2, time = 3 * guards.length)`. -/
structure ProtocolColdMissReached
    (reuse : FirTalos.Concrete.Hosting) (mod : Spec.Module) (entries : Array Name) (entry : Name)
    (decl : Spec.Decl) (body : Spec.Code) (evalTy : ImpureType)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (m : Fir.Wasm.Module) (pre : AdaptedModule)
    (services : HostServices) (srcOracle : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (input : SourceInput) (init : TargetInit) (am0 : AddrMap) where
  hosts : FirTalos.Concrete.ResolvedHosts
  resolved : FirTalos.Concrete.resolveHostsIn reuse m = .ok hosts
  store : Wasm.Store Host
  storeEq : store = (plan m entries).reserve pre.wasmModule.imports.length
    (restoreInput m pre.wasmModule init (services.externals tgt))
  storeInitEq : store = initializeInstance art.artifact init (services.externals tgt)
  readEq : projectInput m init = readInstance art.artifact init
  tablesEq : ClosureTables.ofModule art.artifact.symbolic = ClosureTables.ofModule m
  ready : store.host.failure? = none
  entryFn : Wasm.Function
  entryLookup : (plan m entries).lookup pre.wasmModule art.exportSymbol.sourceIndex = some entryFn
  fnSym : Fir.Wasm.Function
  fOrig : Wasm.Function
  evalProg : Wasm.Program
  retKind : AbiKind
  guards : List Slot
  fnSymAt : m.functions[art.exportSymbol.sourceIndex]? = some fnSym
  fnSymName : fnSym.name = entry
  loweredDecl : lowerDeclWithClosureCandidates mod.program
    (cachedDeclarationNames mod.program) none decl = .ok (some fnSym)
  origRow : pre.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some fOrig
  origAdapted : FirTalos.function m fnSym = .ok fOrig
  emitted : instructions m fnSym [] fnSym.body = .ok evalProg
  paramsNil : fOrig.params = []
  resultsEq : fOrig.results = [abiKind retKind]
  fnResultsEq : fnSym.results = #[retKind]
  bodyEq : fOrig.body = evalProg ++ functionTerminal m fnSym
  retSound : ∀ ky v, retKind.leanCompatible ky = true →
    v.matchesType evalTy = true → ValueMatchesKind ky v
  compiled : compileCode
    { program := mod.program
      localKinds := fnSym.params.toList ++ fnSym.locals.toList
      joins := []
      cachedDeclarations := cachedDeclarationNames mod.program
      closureCandidates? := none } body = .ok fnSym.body
  checkCode : ∃ g, Spec.Check.code g body = .ok ()
  validated : ∃ fl, checkInstructions (fnCheckContextWithLabels m fnSym [])
    (some []) fnSym.body = .ok fl
  nodup : ((fnSym.params.toList ++ fnSym.locals.toList).map fun r => r.fst.name).Nodup
  localImage : LocalImage am0 { env := [], result := some evalTy } (fun _ => True)
    fnSym (fOrig.toLocals [])
  kindSound : KindSound (fnSym.params.toList ++ fnSym.locals.toList)
    ({ env := [], result := some evalTy } : Spec.Scope .bits32)
  hygiene : ImpureHygiene.BinderNamesUnique
    (([] : List FVarId) ++ ([] : List FVarId) ++ ImpureHygiene.codeBinders body)
  guardsValid : ∀ s ∈ guards, ForEntry m entries.toList art.exportSymbol.sourceIndex s
  guardsEmptyIff : guards = [] ↔ (plan m entries).row art.exportSymbol.sourceIndex =
    .original art.exportSymbol.sourceIndex
  sourceAt2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) srcOracle
    (Spec.start mod entry input.args input.rt) 2 =
      .inr ⟨.code { env := [], result := some evalTy } body, [.cache entry], input.rt⟩
  targetAt : atTime
    (protocolMachine (plan m entries) pre.wasmModule hosts.env
      (projectInput m init) (services.trap tgt))
    (entryFrame store entryFn init) (3 * guards.length) =
      .inr ⟨store, .running (fOrig.toLocals []) (evalProg ++ functionTerminal m fnSym),
        protocolGuardFrames pre.wasmModule.imports.length guards⟩
  image : InstanceImage art.artifact init am0 input.rt.globals store
  rows : CacheRows mod art.artifact (cachedDeclarationNames mod.program)
  heapRel : MemRel reuse (ClosureTables.ofModule m) input.rt.heap store.host.runtime.heap am0
  traceEmpty : store.host.runtime.trace = #[]
  worldEq : store.host.runtime.world = input.rt.world
  descriptors : store.host.closureDescriptors = (ClosureTables.ofModule m).descriptors

/-- **Main cold-miss reachability theorem on the plain protocol (`protocol_coldMiss_reached`):**
For ANY `{reuse : FirTalos.Concrete.Hosting}`, ANY `services`, ANY `srcOracle` and `tgt`, given ONLY
`compiled_meetsContract_of_protocol`'s hypotheses (`lowered`, `valid`, `layout`,
`legal`, `start`) plus `accepted` and a cold `.closedLazy` entry
(`hMiss : input.rt.globals.lookup entry = none`), derives the complete
`ProtocolColdMissReached` state at the pre-tail evaluator `(n = 2, time = 3 * guards.length)`
with ZERO `hLower` on routed code and ZERO `adapt m`! -/
theorem protocol_coldMiss_reached
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {evalTy : ImpureType}
    {m : Fir.Wasm.Module} {pre : AdaptedModule}
    {services : HostServices} {legalOracle srcOracle : Spec.ExternalOracle .bits32}
    {tgt : TargetOracle} {input : SourceInput} {init : TargetInit}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (hNotVoid : evalTy ≠ .void)
    (lowered : Fir.Wasm.lower mod.program = .ok m)
    (valid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (legal : LegalInput mod entry ((hostedModelIn reuse services).slots art.artifact)
      legalOracle ((hostedModelIn reuse services).HeapRel art.artifact)
      HostedAbiMatches art.abi input)
    (start : RelatedStart ((hostedModelIn reuse services).HeapRel art.artifact) art input init)
    (hMiss : input.rt.globals.lookup entry = none) :
    let am0 := start.2.choose
    Nonempty (ProtocolColdMissReached reuse mod entries entry decl body evalTy art m pre
      services srcOracle tgt input init am0) := by
  let am0 := start.2.choose
  have hStartSpec := start.2.choose_spec
  have hWorld : init.world = input.rt.world := start.1
  have hRel : StateRel ((hostedModelIn reuse services).HeapRel art.artifact)
      am0 input.rt init.state input.base init.hostAddrs := hStartSpec.1
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨n, r, reord⟩ := reordered_of_compile_eq art lowered
  obtain ⟨hTablesEq, hStoreInitEq, hReadEq, hAvail⟩ :=
    reordered_tables_and_start reord layout init (services.externals tgt)
  obtain ⟨hRows, hImageInit⟩ := compiledCacheStart art accepted legal.caches hRel.caches
    (services.externals tgt)
  have hResEx := resolveHostsIn_of_lowerProgram reuse (Spec.checkModule_sound hChecked).typed
    lowered valid
  let hosts := hResEx.choose
  have hResolved : FirTalos.Concrete.resolveHostsIn reuse m = .ok hosts := hResEx.choose_spec
  let store := (plan m entries).reserve pre.wasmModule.imports.length
    (restoreInput m pre.wasmModule init (services.externals tgt))
  have hStoreEqInit : store = initializeInstance art.artifact init (services.externals tgt) :=
    hStoreInitEq.symm
  have hImage : InstanceImage art.artifact init am0 input.rt.globals store := by
    rw [hStoreEqInit]; exact hImageInit
  have hReady : store.host.failure? = none := by
    rw [hStoreEqInit]; exact hImageInit.initialReady
  have hFoundIdx : m.functions.findIdx? (·.name == entry) = some art.exportSymbol.sourceIndex :=
    reord.found
  have hi : art.exportSymbol.sourceIndex < m.functions.size := (selected hFoundIdx).1
  obtain ⟨hAtSym, hNameSym, hLowerDecl, ⟨fOrig, hOrigRow, hOrigAdapted⟩,
      ⟨retKind, hFnRes, hRetSound⟩, hNodup, hValidated⟩ :=
    protocol_lowered_evaluator hChecked lowered valid layout found declCode declTy hNotVoid hFoundIdx
  let fnSym := m.functions[art.exportSymbol.sourceIndex]!
  have hUniqueParams := checkedModule_declarationParams_nodup hChecked found
  obtain ⟨hParamOrder, hEvalCompiledRaw⟩ := regular_lower hUniqueParams declCode hLowerDecl
  have hEvalCompiled : compileCode
      { program := mod.program
        localKinds := fnSym.params.toList ++ fnSym.locals.toList
        joins := []
        cachedDeclarations := cachedDeclarationNames mod.program
        closureCandidates? := none } body = .ok fnSym.body := by
    simpa [entryContext] using hEvalCompiledRaw
  have hEmitEx : ∃ evalProg, instructions m fnSym [] fnSym.body = .ok evalProg ∧
      fOrig.params = [] ∧ fOrig.results = [abiKind retKind] ∧
      fOrig.body = evalProg ++ functionTerminal m fnSym := by
    have hAd : FirTalos.function m fnSym = .ok fOrig := hOrigAdapted
    unfold FirTalos.function at hAd
    cases hEmit : instructions m fnSym [] fnSym.body with
    | error err => simp [hEmit, bind, Except.bind] at hAd
    | ok evalProg =>
        simp only [hEmit, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAd
        have hParamsNil : fnSym.params.toList = [] := by
          have hMapNil : fnSym.params.toList.map Prod.fst = [] := by
            simpa [nullary] using hParamOrder
          cases hP : fnSym.params.toList with
          | nil => rfl
          | cons _ _ => simp [hP] at hMapNil
        refine ⟨evalProg, rfl, ?_, ?_, ?_⟩
        · rw [← hAd]; simp [hParamsNil]
        · rw [← hAd]; simp [fnSym, hFnRes]
        · rw [← hAd]
  let evalProg := hEmitEx.choose
  have hEmit : instructions m fnSym [] fnSym.body = .ok evalProg := hEmitEx.choose_spec.1
  have hWasmParams : fOrig.params = [] := hEmitEx.choose_spec.2.1
  have hWasmResults : fOrig.results = [abiKind retKind] := hEmitEx.choose_spec.2.2.1
  have hWasmBody : fOrig.body = evalProg ++ functionTerminal m fnSym := hEmitEx.choose_spec.2.2.2
  -- Cold flag in `store` whenever `entry` has an initializer slot in `m`
  have hColdFlag : ∀ slot, m.initializers.findIdx? (· == fnSym.name) = some slot →
      store.globals.globals[2 * slot]? = some (.i32 0) := by
    intro slot hInitSlot
    rw [hNameSym] at hInitSlot
    obtain ⟨hSlotLt, hSlotEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hInitSlot
    have hEntryMemInit : entry ∈ m.initializers := by
      rw [← beq_iff_eq.mp hSlotEq]; exact Array.getElem_mem hSlotLt
    have hDeclsEq : cacheDeclarations art.artifact.symbolic = cacheDeclarations m := by
      obtain ⟨img, _⟩ := route_image reord.valid reord.routed
      obtain ⟨hInValid, _, hModEq⟩ := eliminateDirectSelfCalls_module_eq reord.elim
      have hTailExt : Extends n r.module := by
        refine ⟨by rw [hModEq], by rw [hModEq]; simp, ?_, ?_, ?_⟩
        all_goals
          intro j hj
          have hAt : (n.functions.map fun f => (Fir.Wasm.Emit.TailCall.rewriteFunction f).1)[j]! =
              (Fir.Wasm.Emit.TailCall.rewriteFunction n.functions[j]!).1 := by
            have hSome : (n.functions.map fun f => (Fir.Wasm.Emit.TailCall.rewriteFunction f).1)[j]? =
                some (Fir.Wasm.Emit.TailCall.rewriteFunction n.functions[j]!).1 := by
              rw [Array.getElem?_map, Array.getElem?_eq_some_getElem! _ _ hj]; rfl
            rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hSome]; rfl
          rw [hModEq, hAt]
        · exact (Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader n.functions[j]!).1
        · exact (Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader n.functions[j]!).2.1
        · exact (Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader n.functions[j]!).2.2.1
      have hCacheExt : cacheDeclarations r.module = cacheDeclarations n := by
        unfold cacheDeclarations
        have hInits : r.module.initializers = n.initializers := by rw [hModEq]
        rw [hInits]
        refine List.filterMap_congr rfl ?_
        intro nm hnm
        obtain ⟨_, hSel⟩ := initializerResultKind_of_validateModule hInValid hnm
        rw [hTailExt.known (name := nm) (by intro hAbs; rw [hAbs] at hSel; contradiction)]
      rw [reord.output, hCacheExt, img.declarations reord.valid]
    have hDeclNames : (cacheDeclarations m).map Prod.fst = m.initializers.toList := by
      rw [← hDeclsEq]
      have hArtNames := cacheDeclarationNames art.artifact
      obtain ⟨img, _⟩ := route_image reord.valid reord.routed
      obtain ⟨_, _, hModEq⟩ := eliminateDirectSelfCalls_module_eq reord.elim
      rw [hArtNames, reord.output, hModEq, img.initializers]
    have hLen : slot < (cacheDeclarations m).length := by
      have hSz : (cacheDeclarations m).length = m.initializers.toList.length := by
        simpa [List.length_map] using congrArg List.length hDeclNames
      simpa [hSz] using hSlotLt
    let pair := (cacheDeclarations m)[slot]'hLen
    have hAtPair : (cacheDeclarations m)[slot]? = some pair :=
      List.getElem?_eq_getElem hLen
    have hPairName : pair.1 = entry := by
      have hMapAt : ((cacheDeclarations m).map Prod.fst)[slot]? = some pair.1 := by
        rw [List.getElem?_map, hAtPair]; rfl
      rw [hDeclNames] at hMapAt
      have hInitAt : m.initializers.toList[slot]? = some m.initializers[slot] := by
        simp
      rw [hInitAt] at hMapAt
      exact (Option.some.inj hMapAt).symm.trans (beq_iff_eq.mp hSlotEq)
    have hAtArt : (cacheDeclarations art.artifact.symbolic)[slot]? = some (entry, pair.2) := by
      rw [hDeclsEq, hAtPair, ← hPairName]
    exact (hImage.slot_miss hAtArt hMiss).flag
  -- Unwind the protocol guard chain from `plan_path`
  have hBefore : Tables m pre.wasmModule := Tables.of_layout valid layout
  have hWalk := plan_path m entries hi
  have hEntryLookEx : ∃ entryFn, (plan m entries).lookup pre.wasmModule art.exportSymbol.sourceIndex =
      some entryFn ∧ entryFn.params = [] := by
    generalize hR : (plan m entries).row art.exportSymbol.sourceIndex = r0 at hWalk
    rw [Plan.lookup, hR]
    cases hWalk with
    | original => exact ⟨fOrig, hOrigRow, hWasmParams⟩
    | @cached s _ _ _ _ _ => exact ⟨s.entry pre.wasmModule.imports.length, rfl, rfl⟩
  let entryFn := hEntryLookEx.choose
  have hEntryLookup : (plan m entries).lookup pre.wasmModule art.exportSymbol.sourceIndex =
      some entryFn := hEntryLookEx.choose_spec.1
  have hEntryParams : entryFn.params = [] := hEntryLookEx.choose_spec.2
  have hStartArgsEmpty : entryLocals entryFn init = entryFn.toLocals [] := by
    have hArgsEmpty : input.args = #[] := by
      obtain ⟨d', hLook, hInputs⟩ := legal.args.params
      rw [found] at hLook; cases hLook
      exact Array.eq_empty_of_size_eq_zero (by have := hInputs.length; simpa [nullary] using this.symm)
    have hInitEmpty : init.args.toList = [] := by
      have hSz : init.args.size = input.args.size := hStartSpec.2.1
      rw [hArgsEmpty] at hSz
      have hArr : init.args = #[] := Array.eq_empty_of_size_eq_zero hSz
      simp [hArr]
    simp [entryLocals, hInitEmpty]
  have hInitFrame : entryFrame store entryFn init =
      ⟨store, .running (entryFn.toLocals []) entryFn.body, []⟩ := by
    simp [entryFrame, hStartArgsEmpty]
  have hReachedEx := protocol_path_miss_to_original
    (env := hosts.env) (cache := projectInput m init) (trap := services.trap tgt)
    (start := entryFrame store entryFn init) (store := store)
    hBefore hAvail hi hWalk hColdFlag (curIdx := art.exportSymbol.sourceIndex) (time := 0)
    (curFn := entryFn) (frames := []) rfl hEntryLookup (by simp [atTime, hInitFrame])
  obtain ⟨fOrig', guards, hOrigRow', _, hGuardsValid, hGuardsEmptyIff, hTargetAtRaw⟩ := hReachedEx
  have hFOrigEq : fOrig' = fOrig := Option.some.inj (hOrigRow'.symm.trans hOrigRow)
  subst fOrig'
  -- Build remaining evaluator invariants
  have hSource2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) srcOracle
      (Spec.start mod entry input.args input.rt) 2 =
      .inr ⟨.code { env := [], result := some evalTy } body, [.cache entry], input.rt⟩ :=
    source_closedLazy_miss_atTwo accepted found nullary legal.args declTy lazy declCode hMiss
  have hCheckBody : ∃ g, Spec.Check.code g body = .ok () := by
    obtain ⟨_, g', _, _, hChk⟩ :=
      (Spec.checkModule_sound hChecked).typed.declarations decl hDeclMem
    rw [declCode] at hChk
    exact ⟨g', hChk⟩
  have hArgsRelEmpty : TraceRel (SpecValueRel am0)
      (#[] : Array ConcreteValue) (#[] : Array (Spec.Value .bits32)) :=
    ⟨rfl, fun i hi0 _ => by simp at hi0⟩
  have hLocalImage : LocalImage am0 { env := [], result := some evalTy } (fun _ => True)
      fnSym (fOrig.toLocals []) := by
    have hImg := callee_entry_locals (am := am0) (ty := evalTy) (cs := []) (bs := [])
      hParamOrder hUniqueParams (by simp [nullary]) hArgsRelEmpty hOrigAdapted
    have hImg' : Nonempty (LocalImage am0 { env := [], result := some evalTy }
        (fun _ => True) fnSym (fOrig.toLocals [])) := by
      simpa [nullary, Fir.LeanIR.Spec.RC.pairs] using hImg
    exact Classical.choice hImg'
  have hKindSound : KindSound (fnSym.params.toList ++ fnSym.locals.toList)
      ({ env := [], result := some evalTy } : Spec.Scope .bits32) := by
    intro x v k hGet _
    simp [Spec.Scope.get, Spec.need] at hGet
  have hHygiene : ImpureHygiene.BinderNamesUnique
      (([] : List FVarId) ++ ([] : List FVarId) ++ ImpureHygiene.codeBinders body) := by
    have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
      (Spec.checkModule_sound hChecked).typed.hygiene decl hDeclMem
    have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
    simpa [ImpureHygiene.declBinders, ImpureHygiene.paramIds, nullary, declCode] using hBNU
  have hStoreHeap : store.host.runtime.heap = init.state.mem := by
    rw [hStoreEqInit]; exact initializeInstance_heap art.artifact init (services.externals tgt)
  have hStoreTrace : store.host.runtime.trace = #[] := by
    rw [hStoreEqInit]; exact initializeInstance_trace art.artifact init (services.externals tgt)
  have hStoreWorld : store.host.runtime.world = init.world := by
    rw [hStoreEqInit]; exact initializeInstance_world art.artifact init (services.externals tgt)
  have hStoreDesc : store.host.closureDescriptors = (ClosureTables.ofModule m).descriptors := by
    rw [hStoreEqInit, ← hTablesEq]
    exact initializeInstance_closureDescriptors art.artifact init (services.externals tgt)
  have hHeapRel : MemRel reuse (ClosureTables.ofModule m) input.rt.heap store.host.runtime.heap am0 := by
    rw [hStoreHeap, ← hTablesEq]
    exact hRel.heap
  exact ⟨{
    hosts := hosts
    resolved := hResolved
    store := store
    storeEq := rfl
    storeInitEq := hStoreEqInit
    readEq := hReadEq.symm
    tablesEq := hTablesEq
    ready := hReady
    entryFn := entryFn
    entryLookup := hEntryLookup
    fnSym := fnSym
    fOrig := fOrig
    evalProg := evalProg
    retKind := retKind
    guards := guards
    fnSymAt := hAtSym
    fnSymName := hNameSym
    loweredDecl := hLowerDecl
    origRow := hOrigRow
    origAdapted := hOrigAdapted
    emitted := hEmit
    paramsNil := hWasmParams
    resultsEq := hWasmResults
    fnResultsEq := hFnRes
    bodyEq := hWasmBody
    retSound := hRetSound
    compiled := hEvalCompiled
    checkCode := hCheckBody
    validated := hValidated
    nodup := hNodup
    localImage := hLocalImage
    kindSound := hKindSound
    hygiene := hHygiene
    guardsValid := hGuardsValid
    guardsEmptyIff := hGuardsEmptyIff
    sourceAt2 := hSource2
    targetAt := by simpa [hWasmBody] using hTargetAtRaw
    image := hImage
    rows := hRows
    heapRel := hHeapRel
    traceEmpty := hStoreTrace
    worldEq := hStoreWorld.trans hWorld
    descriptors := hStoreDesc
  }⟩

/-! ## 5. Direct Consumer of `ExportRoutingRefinement.compiled_meetsContract_of_protocol` -/

/-- **Consuming theorem plugging directly into `ExportRoutingRefinement.compiled_meetsContract_of_protocol`:**
Over BOTH allocators (`{reuse : FirTalos.Concrete.Hosting}`), transfers `MeetsContract` for any
Tier-1 `Accepted` nullary `.closedLazy` export (with kept result `evalTy ≠ .void`)
using ONLY the plain lowering `m` and `AdaptedLayout m Fir.Wasm.Symbol.spelling pre`
(NO `hLower` on routed code and NO `adapt m`).

Exposes the exact minimal remaining premises explicitly:
1. `coldSimulation` / `coldFits`: the `protocolStep` source-step simulation and
   non-exhaustion continuation starting from the derived pre-tail evaluator state
   `ProtocolColdMissReached` (at `n = 2, time = 3 * guards.length`);
2. `warmSimulation` / `warmFits`: warm cache-hit (`input.rt.globals.lookup entry = some v`)
   discharging (handled separately alongside the compiled public guard). -/
theorem compiled_meetsContract_of_closedLazy_protocol {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {evalTy : ImpureType}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (cut : TargetInit → Array Observed → Nat → ExhaustionWitness → Prop)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (hNotVoid : evalTy ≠ .void)
    (coldSimulation : ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule)
      (input : SourceInput) (init : TargetInit) (am0 : AddrMap),
      Fir.Wasm.lower mod.program = .ok m → validateModule m = .ok () →
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre →
      LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
        ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
      input.rt.globals.lookup entry = none →
      ProtocolColdMissReached reuse mod entries entry decl body evalTy art m pre
        hostedServices src tgt input init am0 →
      ∀ b, ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init b →
      ∃ s, SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input s ∧
        Behavior.Refines Eq (ResultRel mod src ((hostedModelIn reuse hostedServices).HeapRel art.artifact))
          (cut init) b s)
    (warmSimulation : ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule)
      (input : SourceInput) (init : TargetInit) (v : Spec.Value .bits32),
      Fir.Wasm.lower mod.program = .ok m → validateModule m = .ok () →
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre →
      LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
        ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
      input.rt.globals.lookup entry = some v →
      ∀ b, ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init b →
      ∃ s, SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input s ∧
        Behavior.Refines Eq (ResultRel mod src ((hostedModelIn reuse hostedServices).HeapRel art.artifact))
          (cut init) b s)
    (coldFits : ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule)
      (input : SourceInput) (init : TargetInit) (am0 : AddrMap)
      (frugalOracle : Spec.ExternalOracle .bits32),
      Fir.Wasm.lower mod.program = .ok m → validateModule m = .ok () →
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre →
      LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
        ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
      (hostedModelIn reuse hostedServices).FitsHeadroom art.artifact src tgt mod entry input init →
      input.rt.globals.lookup entry = none →
      ProtocolColdMissReached reuse mod entries entry decl body evalTy art m pre
        hostedServices frugalOracle tgt input init am0 →
      ∀ tr w ev, ¬ ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init
        (.exhausted tr w ev))
    (warmFits : ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule)
      (input : SourceInput) (init : TargetInit) (v : Spec.Value .bits32),
      Fir.Wasm.lower mod.program = .ok m → validateModule m = .ok () →
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre →
      LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
        ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
      (hostedModelIn reuse hostedServices).FitsHeadroom art.artifact src tgt mod entry input init →
      input.rt.globals.lookup entry = some v →
      ∀ tr w ev, ¬ ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init
        (.exhausted tr w ev))
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  refine compiled_meetsContract_of_protocol (reuse := reuse) art src tgt cut ?_ ?_
  · intro m pre lowered valid layout input init legal start b beh
    cases hLook : input.rt.globals.lookup entry with
    | none =>
        obtain ⟨reached⟩ := protocol_coldMiss_reached (services := hostedServices)
          (legalOracle := src) (srcOracle := src) (tgt := tgt)
          art accepted found nullary declTy lazy declCode hNotVoid
          lowered valid layout legal start hLook
        exact coldSimulation m pre input init start.2.choose lowered valid layout legal start
          hLook reached b beh
    | some v =>
        exact warmSimulation m pre input init v lowered valid layout legal start hLook b beh
  · intro m pre lowered valid layout input init legal start budget tr w ev beh
    cases hLook : input.rt.globals.lookup entry with
    | none =>
        obtain ⟨reached⟩ := protocol_coldMiss_reached (services := hostedServices)
          (legalOracle := src) (srcOracle := src) (tgt := tgt)
          art accepted found nullary declTy lazy declCode hNotVoid
          lowered valid layout legal start hLook
        exact coldFits m pre input init start.2.choose src lowered valid layout legal start
          budget hLook reached tr w ev beh
    | some v =>
        exact warmFits m pre input init v lowered valid layout legal start budget hLook tr w ev beh

end FirTalos.HostedSteps

module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedProtocolCold
public import FirTalos.HostedAdapterCoverage
import all FirTalos.HostedProtocolCold

/-!
# Cold-miss exhaustion exclusion (`coldFits`) and closed consumer for routed lazy exports

Discharges the `coldFits` premise of
`HostedProtocolWarm.compiled_meetsContract_of_closedLazy_cold` (and
`HostedProtocolCold.compiled_meetsContract_of_closedLazy_cold_discharged`) across
BOTH `Hosting` modes (`.frontier` and `.lists guard`) for every slotted non-void
nullary `.closedLazy` export, using the actual `FitsHeadroom` (`chargedBudgetIn reuse`:
`WithinCharge`, `Hosts`, `Frugal`, `SmallRun`) and `HostedGeneralSimulation.general_noExhaustion`.

1. `protocol_cold_fits`: unpacks `FitsHeadroom` (`WithinCharge`, `Hosts`, `Frugal`,
   `SmallRun`), constructs the routed pre-tail `SimStateRel` with `GeneralFrameV2.cacheTop`
   and `budgetGuard := True` on the source oracle `src` (using `compiledCacheStart`
   for the oracle-independent `InstanceImage`), builds the complete `OpenStepObligations`
   via `routed_openStepObligations` with `frugalOfGuard := fun _ => hFrugalN`, and applies
   `general_noExhaustion` to exclude `.exhausted tr w ev` on `ProtocolBehaves`.
2. `compiled_meetsContract_of_closedLazy_cold_closed`: compiled consumer theorem plugging
   `protocol_cold_fits` directly into `compiled_meetsContract_of_closedLazy_cold_discharged`,
   closing BOTH `coldSimulation` and `coldFits` across BOTH `Hosting` modes.
3. `adapt_routed_of_targetValidate`: narrows `hAdaptN` via `HostedAdapterCoverage.adapt_of_checked`
   strictly to the Talos validator check `targetN.validate = .ok ()` (since symbolic
   validation `validateModule n = .ok ()` and `n.functions.toList.mapM (FirTalos.function n)`
   hold unconditionally from `validateInput_of_eliminateDirectSelfCalls` + `adapt_of_checked`).
4. `hAdaptN_of_noTailRewrites` and `compiled_meetsContract_of_closedLazy_cold_noTailRewrites`:
   discharges `hAdaptN` completely whenever `eliminateDirectSelfCalls` leaves every
   routed function unchanged (`∀ f ∈ n.functions, (rewriteFunction f).1 = f`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.TailCall
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement

open private routed_artN_facts routed_artN_protocolBehaves_iff routed_artN_cacheRows
  routed_artN_instanceImage routed_openStepObligations routed_entry_and_eval_of_reached
  from FirTalos.HostedProtocolCold

/-! ## 1. Discharging `coldFits` via `FitsHeadroom` + `general_noExhaustion` -/

/-- **Cold-miss exhaustion exclusion (`protocol_cold_fits`):**
Directly discharges the `coldFits` premise of
`HostedProtocolWarm.compiled_meetsContract_of_closedLazy_cold` and
`HostedProtocolCold.compiled_meetsContract_of_closedLazy_cold_discharged` across BOTH
`Hosting` modes (`reuse = .frontier` and `reuse = .lists guard`), using ONLY the actual
`FitsHeadroom` (`chargedBudgetIn reuse`: `WithinCharge`, `Hosts`, `Frugal`, `SmallRun`)
and `HostedGeneralSimulation.general_noExhaustion`. -/
theorem protocol_cold_fits {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {evalTy : ImpureType}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (request : entry ∈ entries)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (slotted : entry ∈ instanceSlots art.artifact)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (hAdaptN : ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule)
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
        (.exhausted tr w ev) := by
  intro m pre input init am0 frugalOracle lowered valid layout legal start fits hMiss reached
    tr w ev beh
  obtain ⟨hWithin, _, hHosts, hFrugal, hSmall⟩ := fits
  obtain ⟨n, r, reord⟩ := reordered_of_compile_eq art lowered
  obtain ⟨mid, hAdapt⟩ := hAdaptN m n lowered reord.routed
  let artN : HostedArtifact := ⟨n, mid, hAdapt⟩
  let expSymN : HostedExport := { art.exportSymbol with }
  obtain ⟨hTablesM, hTablesArt, _, _, hResEq, _, _, _, _⟩ :=
    routed_artN_facts (reuse := reuse) art reord layout hAdapt init (hostedServices.externals tgt)
  obtain ⟨s, hRoutedEntry, ⟨hRoutedEval⟩⟩ :=
    routed_entry_and_eval_of_reached art reord request slotted declCode lowered valid layout
      hAdapt reached
  have hResN : FirTalos.Concrete.resolveHostsIn reuse artN.symbolic = .ok reached.hosts :=
    hResEq.trans reached.resolved
  have hRowsN : CacheRows mod artN (cachedDeclarationNames mod.program) :=
    routed_artN_cacheRows art reord layout hAdapt reached.rows
  have hStartSpec := start.2.choose_spec
  have hRelN : StateRel (MemRel reuse (ClosureTables.ofModule artN.symbolic))
      start.2.choose input.rt init.state input.base init.hostAddrs := by
    rw [hTablesArt]
    exact hStartSpec.1
  obtain ⟨_, hImageArt'⟩ := compiledCacheStart art accepted legal.caches hStartSpec.1.caches
    (hostedServices.externals tgt)
  have hImageN' : InstanceImage artN init start.2.choose input.rt.globals
      (initializeInstance artN init (hostedServices.externals tgt)) :=
    routed_artN_instanceImage art reord layout hAdapt hImageArt'
  have hRelHostN : PaidOracleRel mod (MemRel reuse (ClosureTables.ofModule n)) src tgt := by
    simpa [hTablesArt] using hHosts.related.paid
  have hFrugalN : PaidFrugal mod (MemRel reuse (ClosureTables.ofModule n)) src tgt := by
    simpa [hTablesArt] using hFrugal.paid
  let st0 := entry_simStateRel_of_closedLazy_miss (reuse := reuse) (hosts := reached.hosts)
    (services := hostedServices) (oracle := src) (tgt := tgt) (budgetGuard := True)
    accepted hHosts.admissible found nullary declTy lazy declCode hRoutedEntry hRoutedEval
    legal.trace legal.args legal.owned start.1 hRelN hRowsN.withSlotPolicy hImageN' hMiss
  let openObs := routed_openStepObligations (reuse := reuse) (budgetGuard := True)
    (init := init) (am0 := start.2.choose)
    (entryFn := s.entry artN.adapted.wasmModule.imports.length)
    art reord lowered valid layout hAdapt accepted closures hHosts.admissible hResN
    legal.args legal.owned hRelHostN (fun _ => hFrugalN)
  have hBehN : (hostedModelIn reuse hostedServices).Behaves tgt artN expSymN init
      (.exhausted tr w ev) :=
    (routed_artN_protocolBehaves_iff art reord layout hAdapt hostedServices tgt init
      expSymN rfl (.exhausted tr w ev)).mp beh
  exact general_noExhaustion artN expSymN accepted hHosts.admissible hResN
    hRoutedEntry.publicRow hostedServices tgt legal.trace legal.args legal.owned
    trivial hWithin hSmall hImageN'.initialReady st0 openObs hBehN

/-! ## 2. Closed Compiled Consumer (`coldSimulation` and `coldFits` Both Discharged) -/

/-- **Closed compiled consumer (`compiled_meetsContract_of_closedLazy_cold_closed`):**
Plugs `protocol_cold_fits` directly into
`HostedProtocolCold.compiled_meetsContract_of_closedLazy_cold_discharged` across BOTH
`Hosting` modes (`reuse = .frontier` and `reuse = .lists guard`), eliminating BOTH
`coldSimulation` and `coldFits` completely. -/
theorem compiled_meetsContract_of_closedLazy_cold_closed {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {evalTy : ImpureType}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (request : entry ∈ entries)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (slotted : entry ∈ instanceSlots art.artifact)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (hNotVoid : evalTy ≠ .void)
    (hAdaptN : ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt :=
  compiled_meetsContract_of_closedLazy_cold_discharged art src tgt
    request accepted closures admissible relatedHost slotted found nullary declTy lazy
    declCode hNotVoid hAdaptN
    (protocol_cold_fits art src tgt request accepted closures slotted found nullary declTy
      lazy declCode hAdaptN)

/-! ## 3. Narrowing and Discharging `hAdaptN` -/

/-- For any routed module `n` produced during `CompiledArtifact` compilation,
`validateModule n = .ok ()` and `n.functions.toList.mapM (FirTalos.function n) = .ok rows`
hold unconditionally, so `FirTalos.adapt n Fir.Wasm.Symbol.spelling` succeeds iff the
resulting Talos `Wasm.Module` passes `Wasm.Module.validate`. -/
theorem adapt_routed_of_targetValidate
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    {m n : Fir.Wasm.Module}
    (art : CompiledArtifact FirTalos.hostedBackend program entries entry)
    (hLower : Fir.Wasm.lower program = .ok m)
    (hRouted : route m entries = .ok n) :
    validateModule n = .ok () ∧
    ∃ rows, n.functions.toList.mapM (FirTalos.function n) = .ok rows ∧
      let target : Wasm.Module := {
        funcs := rows
        imports := n.imports.toList.map FirTalos.importDecl
        exports := n.exports.toList.filterMap fun name =>
          (n.functions.findIdx? (·.name == name)).map fun index =>
            { name := Fir.Wasm.Symbol.spelling name
              funcIdx := n.imports.size + index : Wasm.Export }
        memory := n.memory.map fun memory =>
          { pagesMin := memory.pagesMin
            pagesMax := memory.pagesMax
            data := n.dataSegments.toList.map FirTalos.dataSegment }
        memoryExports := n.memory.toList.filterMap fun memory =>
          memory.exportName.map fun name => (name, 0)
        globals := FirTalos.globalDecls n }
      (target.validate = .ok () → ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid) := by
  obtain ⟨n', r, reord⟩ := reordered_of_compile_eq art hLower
  have hNEq : n' = n := Option.some.inj (by
    have h1 := reord.routed.symm.trans hRouted
    exact congrArg Except.toOption h1)
  subst hNEq
  have hValidN : validateModule n' = .ok () := validateInput_of_eliminateDirectSelfCalls reord.elim
  obtain ⟨rows, hMap, hEq⟩ := adapt_of_checked Fir.Wasm.Symbol.spelling hValidN
  refine ⟨hValidN, rows, hMap, ?_⟩
  dsimp only
  intro hVal
  rw [hEq, hVal]
  exact ⟨_, rfl⟩

/-- When `eliminateDirectSelfCalls` leaves every routed function unchanged
(`∀ f ∈ n.functions, (rewriteFunction f).1 = f`), `r.module = n`, so
`art.artifact.adaptedFromSource` directly discharges `hAdaptN`. -/
theorem hAdaptN_of_noTailRewrites
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact FirTalos.hostedBackend program entries entry)
    (noTail : ∀ m n, Fir.Wasm.lower program = .ok m → route m entries = .ok n →
      ∀ f ∈ n.functions, (rewriteFunction f).1 = f) :
    ∀ m n, Fir.Wasm.lower program = .ok m → route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid := by
  intro m n hLower hRouted
  obtain ⟨n', r, reord⟩ := reordered_of_compile_eq art hLower
  have hNEq : n' = n := Option.some.inj (by
    have h1 := reord.routed.symm.trans hRouted
    exact congrArg Except.toOption h1)
  subst hNEq
  obtain ⟨_, _, hModEq⟩ := eliminateDirectSelfCalls_module_eq reord.elim
  have hMapId : n'.functions.map (fun f => (rewriteFunction f).1) = n'.functions := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_map]
      exact noTail m n' hLower hRouted n'.functions[i] (Array.getElem_mem hi2)
  have hEqMod : art.artifact.symbolic = n' := by
    rw [reord.output, hModEq, hMapId]
  exact ⟨art.artifact.adapted, hEqMod ▸ art.artifact.adaptedFromSource⟩

/-- **Zero-tail-rewrite closed consumer (`compiled_meetsContract_of_closedLazy_cold_noTailRewrites`):**
For any routed module with no direct self-tail rewrites, discharges `coldSimulation`,
`coldFits`, AND `hAdaptN` completely across BOTH `Hosting` modes. -/
theorem compiled_meetsContract_of_closedLazy_cold_noTailRewrites
    {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {evalTy : ImpureType}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (request : entry ∈ entries)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (slotted : entry ∈ instanceSlots art.artifact)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (hNotVoid : evalTy ≠ .void)
    (noTail : ∀ m n, Fir.Wasm.lower mod.program = .ok m → route m entries = .ok n →
      ∀ f ∈ n.functions, (rewriteFunction f).1 = f)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt :=
  compiled_meetsContract_of_closedLazy_cold_closed art src tgt
    request accepted closures admissible relatedHost slotted found nullary declTy lazy
    declCode hNotVoid (hAdaptN_of_noTailRewrites art noTail)

end FirTalos.HostedSteps

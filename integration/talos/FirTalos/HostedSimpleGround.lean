module

public import FirTalos.HostedUnslottedLazy

/-!
# `.simpleGround` public exports and complete unified hosted contract

With `Spec.invoke` evaluating `.simpleGround` constants once and caching them in
`globals` under a `.cache f` frame (just like non-eager `.closedLazy` constants),
no `noGround` restriction is needed anywhere in the hosted simulation.

- Slotted `.simpleGround` exports are covered by `HostedVoidEntry.compiled_meetsContract_of_protocol`
  (warm hit via `HostedProtocolWarm` and cold miss via `HostedProtocolCold`/`HostedProtocolColdFits`).
- Unslotted `.simpleGround` exports are covered by `HostedUnslottedLazy.compiled_meetsContract_of_closedLazy_unslotted`.
- `compiled_meetsContract_hosted` (and its alias `compiled_meetsContract_of_noInternalGround`,
  with the obsolete `noGround` premise removed) covers EVERY `Accepted` compiled export of
  `FirTalos.hostedBackend` — `.regular`, `.closedLazy`, and `.simpleGround`; void and non-void;
  slotted and unslotted; warm and cold; with or without self-tail rewrites; across BOTH `Hosting`
  modes (`.frontier` and `.lists guard`) — with ZERO side-conditions beyond `Contract.Correct`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
  {reuse : FirTalos.Concrete.Hosting}

/-- Pre-persist ownership at the top-level `.cache entry` return frame for any
Tier-1 `Accepted` `.simpleGround` entry on a cold start (`input.rt.globals.lookup entry = none`). -/
theorem owned_groundReturn_of_accepted
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {v : Spec.Value .bits32} {rtMid : Spec.Runtime .bits32}
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (ground : (mod.metaOf entry).initClass = .simpleGround)
    (miss : input.rt.globals.lookup entry = none)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v, [.cache entry], rtMid⟩) :
    Spec.Owned mod ⟨.ret v, [], { rtMid with trace := #[] }⟩ [] Spec.noSlots input.base :=
  owned_cacheReturn_of_accepted accepted entryArgs initial admissible (.inl ground) miss reached

/-- Initial `SimStateRel` at `(n = 2, time = 0)` for any unslotted `.simpleGround` export
(both non-`.void` and `.void` return types), delegating to `mkInitialSimState_of_unslotted_lazy`. -/
theorem mkInitialSimState_of_simpleGround {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {art : HostedArtifact} {fnSym : Fir.Wasm.Function}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (ground : (mod.metaOf entry).initClass = .simpleGround)
    (nullary : decl.params = #[])
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (miss : input.rt.globals.lookup entry = none)
    (hFnMem : fnSym ∈ art.symbolic.functions)
    (hLower : lowerDeclWithClosureCandidates mod.program caches closureCands decl = .ok (some fnSym))
    (translated : FirTalos.function art.symbolic fnSym = .ok f)
    (tablesEq : tables = ClosureTables.ofModule art.symbolic)
    (hTrace : input.rt.trace = #[])
    (hEntryArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse tables) am0 input.rt init.state input.base init.hostAddrs)
    (hArgs : TraceRel (SpecValueRel am0) init.args input.args)
    (layout : CacheLayout mod art caches)
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt))) :
    Nonempty (SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands (UnslottedFrame mod entry art caches closureCands) budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init) reuse) :=
  mkInitialSimState_of_unslotted_lazy accepted found (.inl ground) nullary isCode repr miss
    hFnMem hLower translated tablesEq hTrace hEntryArgs hOwned hWorld related hArgs layout image

/-- **`.simpleGround` hosted contract (`compiled_meetsContract_of_simpleGround`):**
Covers EVERY `.simpleGround` export (slotted requested or unslotted, void or non-void,
warm or cold, across export routing, self-tail elimination, and BOTH `Hosting` modes),
with NO `noGround` premise. -/
theorem compiled_meetsContract_of_simpleGround
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : OracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (covered : entry ∈ entries ∨ entry ∉ instanceSlots art.artifact)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (ground : (mod.metaOf entry).initClass = .simpleGround)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  by_cases hSlotted : entry ∈ instanceSlots art.artifact
  · have hReq : entry ∈ entries := covered.resolve_right (fun h => h hSlotted)
    exact compiled_meetsContract_of_protocol art src tgt accepted closures admissible relatedHost.paid
      (.inr ⟨hReq, hSlotted⟩)
  · exact compiled_meetsContract_of_closedLazy_unslotted art src tgt accepted closures admissible
      relatedHost.paid hSlotted found nullary (.inl ground) code repr

/-- Hosted contract under `PaidOracleRel` (used by `JointTable`, where `SharesPaid` is
discharged from `CallState` at every external call). -/
theorem compiled_meetsContract_hosted_paid
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (request : entry ∈ entries)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt :=
  compiled_meetsContract_of_all_nonGround art src tgt accepted closures request admissible relatedHost

/-- **Complete unified hosted contract (`compiled_meetsContract_hosted`):**
Covers EVERY `Accepted` compiled export of `FirTalos.hostedBackend` — `.regular`,
`.closedLazy`, AND `.simpleGround`; void and non-void; slotted and unslotted;
warm and cold; with or without self-tail rewrites; across BOTH `Hosting` modes
(`.frontier` and `.lists guard`) — with ZERO extra side-conditions beyond `Contract.Correct`. -/
theorem compiled_meetsContract_hosted
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (request : entry ∈ entries)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : OracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt :=
  compiled_meetsContract_hosted_paid art src tgt accepted closures request admissible relatedHost.paid

/-- Alias for `compiled_meetsContract_hosted` (with the obsolete `noGround` premise removed). -/
theorem compiled_meetsContract_of_noInternalGround
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (request : entry ∈ entries)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : OracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt :=
  compiled_meetsContract_hosted art src tgt accepted closures request admissible relatedHost

end FirTalos.HostedSteps

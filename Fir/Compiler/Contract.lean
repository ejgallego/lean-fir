import Fir.Compiler.Target
import Fir.LeanIR.Spec.Execution
import Fir.LeanIR.Spec.OwnershipCheck
import Fir.Wasm.Lower
import Fir.Wasm.Concrete.SpecBridge
import Fir.Wasm.Emit.TailCall
import Fir.Wasm.Emit.ResidentLinker
import Fir.Wasm.Emit.Binary

/-!
# Frozen Compiler Correctness Contracts (Tier 1 Hosted Wasm32 & Tier 3 Public Binary)

Exact, CompCert/CakeML-hardened theorem statements frozen prior to general Tier 1
and Tier 3 proofs:

1. **Source & Host-Preserving Result Contract:** `FrozenSourceInput` (entry args,
   host-held shares `base`, initial `Spec.Runtime .bits32`), `FrozenLegalInput`
   (`Spec.EntryArgs` + `Spec.Owned` with `base` + `Spec.HeapWF` + `rt.trace = #[]`),
   and `HostPreservingResultRel` (relates BOTH the returned `ObservableValue` AND
   the post-call `ObservableValue` of EVERY host-held share in `base` — Fable C2 #2).
2. **Deterministic Oracle Contract (`FrozenOracleRel`):** enforces `AddrMap.Extends`
   across mapped heap locations and allows concrete `.exhausted` target host
   replies for allocating externs (Fable C1 follow-up).
3. **Pipeline 1 — Milestone Target (`wasm32HostedPipeline`):**
   `Fir.Wasm.lower` → `TailCall.eliminateDirectSelfCalls` → `adapt` (`FirTalos.adapt`),
   specifying `Tier1CompilerRefinement` and `Tier1CompilerCoverage`.
4. **Pipeline 2 — Final Public Goal (`wasm32BinaryPipeline`):**
   `Fir.Wasm.lower` → `TailCall.eliminateDirectSelfCalls` →
   `ResidentLinker.linkModule` → `Fir.Wasm.Emit.encode`, specifying
   `CompilerV2Refinement` and `CompilerV2Coverage` on decoded `.wasm` bytes with
   resident memory and ZERO private runtime host imports.
5. **FRO End-to-End Composition (`compose_fro_with_compiler_v2`):** proved directly
   from `ArtifactRefines.trans`, `NoExhaustionWithinHeadroom.trans`, and
   `ValidCutIsReal.trans`.
-/

namespace Fir.Compiler.Contract

open Lean Fir.LeanIR Fir.Wasm.Concrete

/-! ## 1. Source Boundary, Host-Preserving Results, and Source Semantics -/

/-- Elementwise relation between two lists of equal length (mirrors `TraceRel`). -/
def ListRel {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧ ∀ (i : Nat) (h₁ : i < xs.length) (h₂ : i < ys.length), R xs[i] ys[i]

/-- Frozen entry input at `arch = .bits32`: entry arguments, caller's retained
host-held shares `base`, and initial `Spec.Runtime .bits32`. -/
structure FrozenSourceInput where
  args : Array (Spec.Value .bits32)
  base : List Spec.Location
  rt : Spec.Runtime .bits32

/-- Concrete Pure Wasm32 start state corresponding to `FrozenSourceInput`.
`hostAddrs` pins the exact concrete linear-memory addresses of `input.base`. -/
structure FrozenTargetInit where
  args : Array ConcreteValue
  hostAddrs : List Word32
  mem : MemoryState
  world : Nat

/-- Post-call source result carrying BOTH the returned value's deep observation
AND the post-call deep observations of every host-held share in `base`. -/
structure FrozenSourceResult where
  returned : Spec.ObservableValue .bits32
  hostObserved : List (Spec.ObservableValue .bits32)

/-- Post-call target result carrying final concrete linear memory, the returned
Wasm32 lane value, and the caller's concrete `hostAddrs` from `FrozenTargetInit`. -/
structure FrozenTargetResult where
  finalMemory : MemoryState
  returned : ConcreteValue
  hostAddrs : List Word32

abbrev FrozenTargetBehavior := Behavior (Spec.Event .bits32) FrozenTargetResult ExhaustionWitness
abbrev FrozenSourceBehavior := Behavior (Spec.Event .bits32) FrozenSourceResult Empty

/-- Frozen legal input predicate for `m` at `entry`:
ABI match, empty initial trace, `Spec.EntryArgs`, `Spec.Owned` (with host-held
shares `base`), `Spec.HeapWF`, and target-heap realizability under `HeapRel`. -/
def FrozenLegalInput
    (m : Spec.Module) (entry : Name)
    (HeapRel : Spec.Heap .bits32 → MemoryState → AddrMap → Prop)
    (EntryAbi : Type) (AbiMatches : EntryAbi → Spec.Module → Name → Prop)
    (abi : EntryAbi) (input : FrozenSourceInput) : Prop :=
  AbiMatches abi m entry ∧
  input.rt.trace = #[] ∧
  Spec.EntryArgs m entry input.args input.base ∧
  Spec.Owned m (Spec.start m entry input.args input.rt) [] Spec.noSlots input.base ∧
  Spec.HeapWF m input.rt (Spec.Roots.arguments { owned := input.base } m entry input.args) ∧
  (∃ mem addrMap, HeapRel input.rt.heap mem addrMap)

/-- Start-state relation linking `FrozenSourceInput` to `FrozenTargetInit` via
one shared initial `addrMap` and `HeapRel`: arguments match via `SpecValueRel`
and every host-held share in `input.base` maps to its exact concrete address in
`init.hostAddrs`. -/
def FrozenRelatedStart
    {backend : TargetBackend .bits32} {program : ImpureProgram}
    {entries : Array Name} {entry : Name}
    (HeapRel : Spec.Heap .bits32 → MemoryState → AddrMap → Prop)
    (_art : CompiledArtifact backend program entries entry)
    (input : FrozenSourceInput) (init : FrozenTargetInit) : Prop :=
  init.world = input.rt.world ∧
  ∃ addrMap,
    HeapRel input.rt.heap init.mem addrMap ∧
    TraceRel (SpecValueRel addrMap) init.args input.args ∧
    ListRel (fun l addr => addrMap l = some addr ∧ addr.classify = .heap)
      input.base init.hostAddrs

/-- Host-preserving result relation (closing Fable C2 #2):
in ONE shared post-call `(h, addrMap)` realizing `tRes.finalMemory`, BOTH
`tRes.returned` observes to `sRes.returned` AND every caller-retained address in
`tRes.hostAddrs` still observes to the matching post-call `Spec.ObservableValue`
in `sRes.hostObserved`. -/
def HostPreservingResultRel
    (HeapRel : Spec.Heap .bits32 → MemoryState → AddrMap → Prop)
    (tRes : FrozenTargetResult) (sRes : FrozenSourceResult) : Prop :=
  ∃ (h : Spec.Heap .bits32) (addrMap : AddrMap) (v : Spec.Value .bits32),
    HeapRel h tRes.finalMemory addrMap ∧
    SpecValueRel addrMap tRes.returned v ∧
    Spec.observe h v = .ok sRes.returned ∧
    ListRel (fun addr obs => ∃ l : Spec.Location,
        addrMap l = some addr ∧ addr.classify = .heap ∧ Spec.observe h (.object (.heap l)) = .ok obs)
      tRes.hostAddrs sRes.hostObserved

/-- Maximal-run source semantics extending `Spec.Executes` with post-call
observations of every host-held share in `input.base` at the exact terminal
return heap. Non-terminating and failing outcomes match `Spec.Executes` verbatim. -/
def FrozenSourceBehaves (m : Spec.Module)
    (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32)
    (entry : Name) (input : FrozenSourceInput)
    (b : FrozenSourceBehavior) : Prop :=
  input.rt.trace = #[] ∧
  ∃ raw,
    Spec.Runs m policy oracle (Spec.start m entry input.args input.rt) raw ∧
    match raw with
    | .terminates tr w sObs =>
        ∃ n v mode rtFinal,
          Spec.atTime m policy oracle (Spec.start m entry input.args input.rt) n =
            .inr ⟨.ret v mode, [], rtFinal⟩ ∧
          Spec.step m policy oracle ⟨.ret v mode, [], rtFinal⟩ = .inl (.terminates tr w sObs) ∧
          match input.base.mapM (fun l => Spec.observe rtFinal.heap (.object (.heap l))) with
          | .ok hostObs => b = .terminates (Spec.publicTrace m tr) w ⟨sObs, hostObs⟩
          | .error _ => b = .goesWrong (Spec.publicTrace m tr)
    | .definedFail tr w f => b = .definedFail (Spec.publicTrace m tr) w f
    | .silentDiverges tr w => b = .silentDiverges (Spec.publicTrace m tr) w
    | .reacts stream =>
        b = Spec.publicBehavior (R := FrozenSourceResult) (X := Empty) m input.rt.world (.reacts stream)
    | .goesWrong tr => b = .goesWrong (Spec.publicTrace m tr)
    | .exhausted _ _ e => Empty.elim e

private theorem specStep_terminates_shape
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {s : Spec.State .bits32}
    {tr : Array (Spec.Event .bits32)} {w : Nat} {sObs : Spec.ObservableValue .bits32}
    (hStep : Spec.step m policy oracle s = .inl (.terminates tr w sObs)) :
    ∃ v mode, s.control = .ret v mode ∧ s.frames = [] := by
  unfold Spec.step at hStep
  cases hAdv : Spec.advance m policy oracle s with
  | error e => cases e <;> simp [hAdv] at hStep
  | ok res =>
      rw [hAdv] at hStep; subst hStep
      rcases s with ⟨ctrl, frames, rt⟩
      cases ctrl with
      | ret v mode =>
          cases frames with
          | nil => exact ⟨v, mode, rfl, rfl⟩
          | cons f _ =>
              unfold Spec.advance at hAdv
              cases f <;> simp only [Bind.bind, Except.bind, pure, Except.pure] at hAdv
              all_goals (try split at hAdv) <;> cases hAdv
      | _ =>
          unfold Spec.advance at hAdv
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hAdv
          split at hAdv <;> cases hAdv

private theorem specAtTime_stopped
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32}
    {n k : Nat} {b : Spec.Outcome .bits32}
    (h : Spec.atTime m policy oracle st n = .inl b) (hle : n ≤ k) :
    Spec.atTime m policy oracle st k = .inl b := by
  induction hle with | refl => exact h | step _ ih => rw [Spec.atTime, ih]

private theorem specAtTime_terminates_exists_step
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32}
    {k : Nat} {tr : Array (Spec.Event .bits32)} {w : Nat} {sObs : Spec.ObservableValue .bits32}
    (hAt : Spec.atTime m policy oracle st k = .inl (.terminates tr w sObs)) :
    ∃ n s, Spec.atTime m policy oracle st n = .inr s ∧
      Spec.step m policy oracle s = .inl (.terminates tr w sObs) := by
  induction k with
  | zero => simp [Spec.atTime] at hAt
  | succ k ih =>
      unfold Spec.atTime at hAt
      cases hPrev : Spec.atTime m policy oracle st k with
      | inl _ => rw [hPrev] at hAt; cases hAt; exact ih hPrev
      | inr s => rw [hPrev] at hAt; exact ⟨k, s, hPrev, hAt⟩

/-- Sanity theorem: `FrozenSourceBehaves` is total and deterministic whenever
`input.rt.trace = #[]`, matching `Spec.executes_unique`. -/
theorem frozenSourceBehaves_unique (m : Spec.Module)
    (policy : Spec.ExclusivityPolicy .bits32) (oracle : Spec.ExternalOracle .bits32)
    (entry : Name) (input : FrozenSourceInput) (hEmpty : input.rt.trace = #[]) :
    ∃ b, FrozenSourceBehaves m policy oracle entry input b ∧
      ∀ c, FrozenSourceBehaves m policy oracle entry input c → b = c := by
  obtain ⟨raw, hRun⟩ := Spec.runs_total m policy oracle (Spec.start m entry input.args input.rt)
  cases raw with
  | terminates tr w sObs =>
      cases hRun with
      | @finite k _ hAt =>
          obtain ⟨n, s, hAtN, hStepS⟩ := specAtTime_terminates_exists_step hAt
          obtain ⟨v, mode, hCtrl, hFrames⟩ := specStep_terminates_shape hStepS
          rcases s with ⟨ctrl, frames, rtFinal⟩
          dsimp only at hCtrl hFrames; subst hCtrl; subst hFrames
          let b : FrozenSourceBehavior :=
            match input.base.mapM (fun l => Spec.observe rtFinal.heap (.object (.heap l))) with
            | .ok hostObs => .terminates (Spec.publicTrace m tr) w ⟨sObs, hostObs⟩
            | .error _ => .goesWrong (Spec.publicTrace m tr)
          refine ⟨b, ⟨hEmpty, .terminates tr w sObs, .finite hAt, n, v, mode, rtFinal, hAtN, hStepS, ?_⟩, ?_⟩
          · dsimp only [b]; cases input.base.mapM (fun l => Spec.observe rtFinal.heap (.object (.heap l))) <;> rfl
          · rintro c ⟨_, raw', hRun', hRest⟩
            have hEqRaw : Behavior.terminates tr w sObs = raw' := (Spec.Runs.finite hAt).unique hRun'
            subst hEqRaw
            obtain ⟨n', v', mode', rtFinal', hAtN', hStepS', hC⟩ := hRest
            have hEqN : n = n' := by
              by_cases hLt : n < n'
              · have hStop : Spec.atTime m policy oracle (Spec.start m entry input.args input.rt) (n + 1) =
                    .inl (.terminates tr w sObs) := by simp only [Spec.atTime, hAtN, hStepS]
                have hInl := specAtTime_stopped hStop hLt
                rw [hAtN'] at hInl; cases hInl
              · by_cases hGt : n' < n
                · have hStop : Spec.atTime m policy oracle (Spec.start m entry input.args input.rt) (n' + 1) =
                      .inl (.terminates tr w sObs) := by simp only [Spec.atTime, hAtN', hStepS']
                  have hInl := specAtTime_stopped hStop hGt
                  rw [hAtN] at hInl; cases hInl
                · omega
            subst hEqN; rw [hAtN] at hAtN'; cases hAtN'
            dsimp only [b]
            cases hObs : input.base.mapM (fun l => Spec.observe rtFinal.heap (.object (.heap l))) <;>
              simp [hObs] at hC <;> exact hC.symm
  | definedFail tr w f =>
      exact ⟨.definedFail (Spec.publicTrace m tr) w f, ⟨hEmpty, _, hRun, rfl⟩,
        fun _ ⟨_, _, hR', hC⟩ => by cases hRun.unique hR'; exact hC.symm⟩
  | silentDiverges tr w =>
      exact ⟨.silentDiverges (Spec.publicTrace m tr) w, ⟨hEmpty, _, hRun, rfl⟩,
        fun _ ⟨_, _, hR', hC⟩ => by cases hRun.unique hR'; exact hC.symm⟩
  | reacts stream =>
      exact ⟨Spec.publicBehavior (R := FrozenSourceResult) (X := Empty) m input.rt.world (.reacts stream),
        ⟨hEmpty, _, hRun, rfl⟩,
        fun _ ⟨_, _, hR', hC⟩ => by cases hRun.unique hR'; exact hC.symm⟩
  | goesWrong tr =>
      exact ⟨.goesWrong (Spec.publicTrace m tr), ⟨hEmpty, _, hRun, rfl⟩,
        fun _ ⟨_, _, hR', hC⟩ => by cases hRun.unique hR'; exact hC.symm⟩
  | exhausted _ _ e => exact Empty.elim e

/-! ## 2. Deterministic Oracle Contract (`FrozenOracleRel`) -/

/-- Deterministic target-side reply for an external/public-I/O host call.
Supports `.exhausted` so allocating external host functions can signal concrete
machine exhaustion without breaking oracle correspondence (Fable C1 follow-up). -/
inductive FrozenTargetReply where
  | ok (result : ConcreteValue) (mem : MemoryState) (world : Nat)
      (event? : Option (Spec.Event .bits32))
  | refuse (reason : String)
  | panic (message : String)
  | exhausted (witness : ExhaustionWitness)

/-- Deterministic target external oracle indexed by callee name, concrete
arguments, linear memory, and host world. -/
abbrev FrozenTargetOracle :=
  Name → Array ConcreteValue → MemoryState → Nat → FrozenTargetReply

/-- CakeML-style deterministic oracle relation between `srcOracle` and `tgtOracle`:
1. Requires `addrMap.Extends addrMap'` across mapped heap locations so every
   live pointer keeps its exact concrete address across external calls (Fable C1).
2. Allows `.exhausted witness` replies for allocating externs (governed by
   `ValidCutIsReal` and `NoExhaustionWithinHeadroom`).
3. Matches public-I/O events (and recoverable bounds panic reports) verbatim
   against `Spec.external` / `Spec.isPublic`. -/
def FrozenOracleRel
    (m : Spec.Module)
    (HeapRel : Spec.Heap .bits32 → MemoryState → AddrMap → Prop)
    (srcOracle : Spec.ExternalOracle .bits32) (tgtOracle : FrozenTargetOracle) : Prop :=
  ∀ (req : Spec.Request .bits32) (h : Spec.Heap .bits32)
    (mem : MemoryState) (addrMap : AddrMap) (tArgs : Array ConcreteValue) (world : Nat),
    req.wellFormed m →
    HeapRel h mem addrMap →
    TraceRel (SpecValueRel addrMap) tArgs req.args →
    match srcOracle req h world with
    | .refuse reason => tgtOracle req.name tArgs mem world = .refuse reason
    | .panic msg => tgtOracle req.name tArgs mem world = .panic msg
    | .ok resVal h' w' report? =>
        (∃ witness, tgtOracle req.name tArgs mem world = .exhausted witness) ∨
        (∃ tRes mem' addrMap' event?,
          tgtOracle req.name tArgs mem world = .ok tRes mem' w' event? ∧
          h.size ≤ h'.size ∧
          addrMap.Extends addrMap' ∧
          HeapRel h' mem' addrMap' ∧
          SpecValueRel addrMap' tRes resVal ∧
          if req.publicIO || report?.isSome then
            ∃ ev, event? = some ev ∧
              ev.name = req.name ∧ ev.worldAfter = w' ∧ ev.report? = report? ∧
              (∀ obsArgs obsRes,
                req.args.mapM (Spec.observe h) = .ok obsArgs →
                Spec.observe h' resVal = .ok obsRes →
                ev.args = obsArgs ∧ ev.result = obsRes)
          else
            event? = none)

/-! ## 3. Shared Target Contract & Pipelines (Tier 1 Hosted & Tier 3 Binary) -/

/-- Target-side semantic interface shared by Tier 1 (hosted) and Tier 3 (binary).
`TargetBehaves` is syntactically bound to `backend.Artifact` and `backend.Export`. -/
structure Wasm32TargetContract (backend : TargetBackend .bits32) where
  HeapRel : Spec.Heap .bits32 → MemoryState → AddrMap → Prop
  AbiMatches : backend.EntryAbi → Spec.Module → Name → Prop
  TargetBehaves :
    FrozenTargetOracle → backend.Artifact → backend.Export →
      FrozenTargetInit → FrozenTargetBehavior → Prop
  ValidCut :
    FrozenTargetOracle → backend.Artifact → backend.Export →
      FrozenTargetInit → Array (Spec.Event .bits32) → Nat → ExhaustionWitness → Prop
  FitsHeadroom : Spec.Module → Name → FrozenSourceInput → FrozenTargetInit → Prop

/-- Core per-artifact correctness bundle: `ArtifactRefines` (with
`HostPreservingResultRel`), `NoExhaustionWithinHeadroom`, and `ValidCutIsReal`. -/
def ArtifactMeetsContract
    {backend : TargetBackend .bits32} {entries : Array Name} {entry : Name}
    (m : Spec.Module) (target : Wasm32TargetContract backend)
    (art : CompiledArtifact backend m.program entries entry)
    (srcOracle : Spec.ExternalOracle .bits32) (tgtOracle : FrozenTargetOracle) : Prop :=
  let legal := FrozenLegalInput m entry target.HeapRel backend.EntryAbi target.AbiMatches
  let relStart := FrozenRelatedStart target.HeapRel
  let srcBeh := FrozenSourceBehaves m (Spec.stickyRcPolicy .bits32) srcOracle entry
  let tgtBeh := target.TargetBehaves tgtOracle
  let cut := target.ValidCut tgtOracle art.artifact art.exportSymbol
  ArtifactRefines art Eq (HostPreservingResultRel target.HeapRel) cut legal relStart srcBeh tgtBeh ∧
  NoExhaustionWithinHeadroom art legal relStart (target.FitsHeadroom m entry) tgtBeh ∧
  ValidCutIsReal art cut legal relStart tgtBeh

/-- Shared front half of both Wasm32 pipelines: `Fir.Wasm.lower` followed by
`TailCall.eliminateDirectSelfCalls` (validated on both sides). -/
def lowerWithTailCalls (program : ImpureProgram) : Except String Fir.Wasm.Module := do
  let lowered ← Fir.Wasm.lower program |>.mapError reprStr
  return (← Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls lowered true).module

/-- Current A4 ownership-checker acceptance predicate (generalized by A5). -/
abbrev CurrentOwnershipAccepted (m : Spec.Module) (entry : Name) : Prop :=
  Spec.checkOwnership .bits32 m entry = .ok ()

/-- **Pipeline 1 — Milestone Target (Tier 1 Hosted Wasm32):**
`Fir.Wasm.lower` → `TailCall.eliminateDirectSelfCalls` → `adapt` (`FirTalos.adapt`). -/
def wasm32HostedPipeline
    {HostedArtifact HostedExport HostedAbi : Type}
    (adapt : Fir.Wasm.Module → Except String HostedArtifact)
    (lookupExport : HostedArtifact → Name → Option (HostedExport × HostedAbi))
    (Supported : ImpureProgram → Array Name → Prop) : TargetBackend .bits32 where
  Artifact := HostedArtifact
  Export := HostedExport
  EntryAbi := HostedAbi
  CompileError := String
  compile := fun program entries => do
    let adapted ← adapt (← lowerWithTailCalls program)
    if entries.all (fun name => (lookupExport adapted name).isSome) then return adapted
    else throw "missing requested export in adapted Wasm32 module"
  lookupExport := lookupExport
  Supported := Supported

/-- **Tier 1 Milestone Refinement Contract:**
Universally quantified over EVERY ownership-accepted `(m, entry)`, EVERY compiled
hosted Wasm32 artifact `art`, and EVERY related admissible deterministic oracle pair. -/
def Tier1CompilerRefinement
    {HostedArtifact HostedExport HostedAbi : Type}
    (adapt : Fir.Wasm.Module → Except String HostedArtifact)
    (lookupExport : HostedArtifact → Name → Option (HostedExport × HostedAbi))
    (Supported : ImpureProgram → Array Name → Prop)
    (OwnershipAccepted : Spec.Module → Name → Prop)
    (target : Wasm32TargetContract (wasm32HostedPipeline adapt lookupExport Supported)) : Prop :=
  let backend := wasm32HostedPipeline adapt lookupExport Supported
  ∀ (m : Spec.Module) (entry : Name) (entries : Array Name),
    OwnershipAccepted m entry → entry ∈ entries →
    ∀ (art : CompiledArtifact backend m.program entries entry)
      (srcOracle : Spec.ExternalOracle .bits32) (tgtOracle : FrozenTargetOracle),
      Spec.ExternalOracle.Admissible m srcOracle →
      FrozenOracleRel m target.HeapRel srcOracle tgtOracle →
      ArtifactMeetsContract m target art srcOracle tgtOracle

/-- **Tier 1 Milestone Coverage Contract:**
Every supported, ownership-accepted `(m, entry)` compiles cleanly through
`wasm32HostedPipeline` and exports `entry` with a matching ABI. -/
def Tier1CompilerCoverage
    {HostedArtifact HostedExport HostedAbi : Type}
    (adapt : Fir.Wasm.Module → Except String HostedArtifact)
    (lookupExport : HostedArtifact → Name → Option (HostedExport × HostedAbi))
    (Supported : ImpureProgram → Array Name → Prop)
    (OwnershipAccepted : Spec.Module → Name → Prop)
    (AbiMatches : HostedAbi → Spec.Module → Name → Prop) : Prop :=
  let backend := wasm32HostedPipeline adapt lookupExport Supported
  ∀ (m : Spec.Module) (entry : Name) (entries : Array Name),
    OwnershipAccepted m entry → backend.Supported m.program entries → entry ∈ entries →
    ∃ (art : CompiledArtifact backend m.program entries entry), AbiMatches art.abi m entry

/-- **Pipeline 2 — Final Public Goal (Tier 3 Self-Contained Wasm32 Binary):**
`Fir.Wasm.lower` → `TailCall.eliminateDirectSelfCalls` →
`ResidentLinker.linkModule` → `Fir.Wasm.Emit.encode`.
Produces raw `.wasm` bytes (`ByteArray`) with module-owned resident linear memory
and ZERO private runtime operations or runtime host imports. -/
def wasm32BinaryPipeline
    {BinaryExport BinaryAbi : Type}
    (policyFor : Fir.Wasm.Module → Array Name → Fir.Wasm.Emit.ResidentLinker.Policy)
    (decodeExport : ByteArray → Name → Option (BinaryExport × BinaryAbi))
    (Supported : ImpureProgram → Array Name → Prop) : TargetBackend .bits32 where
  Artifact := ByteArray
  Export := BinaryExport
  EntryAbi := BinaryAbi
  CompileError := String
  compile := fun program entries => do
    let tailMod ← lowerWithTailCalls program
    let linked ← Fir.Wasm.Emit.ResidentLinker.linkModule (policyFor tailMod entries) tailMod
      |>.mapError reprStr
    unless linked.memory.isSome do
      throw "binary pipeline produced module without resident linear memory"
    unless linked.runtimeOperations.isEmpty do
      throw "binary pipeline retained private runtime operations"
    unless linked.imports.all (fun imp => imp.operation?.isNone) do
      throw "binary pipeline retained private runtime host imports"
    let bytes ← Fir.Wasm.Emit.encode linked |>.mapError reprStr
    if entries.all (fun name => (decodeExport bytes name).isSome) then return bytes
    else throw "missing requested export in decoded .wasm binary"
  lookupExport := decodeExport
  Supported := Supported

/-- **Final Public Goal (Tier 3 Decoded `.wasm` Binary) — Compiler Refinement Contract:**
Universally quantified over EVERY accepted `(m, entry)`, EVERY compiled `.wasm`
binary (`art.artifact : ByteArray`), and EVERY admissible public-I/O deterministic
oracle pair. Asserts zero private runtime host imports on the decoded `.wasm`
bytes together with `ArtifactRefines`, `NoExhaustionWithinHeadroom`, and
`ValidCutIsReal`. -/
def CompilerV2Refinement
    {BinaryExport BinaryAbi : Type}
    (policyFor : Fir.Wasm.Module → Array Name → Fir.Wasm.Emit.ResidentLinker.Policy)
    (decodeExport : ByteArray → Name → Option (BinaryExport × BinaryAbi))
    (Supported : ImpureProgram → Array Name → Prop)
    (OwnershipAccepted : Spec.Module → Name → Prop)
    (HasNoPrivateRuntimeImports : ByteArray → Prop)
    (target : Wasm32TargetContract (wasm32BinaryPipeline policyFor decodeExport Supported)) : Prop :=
  let backend := wasm32BinaryPipeline policyFor decodeExport Supported
  ∀ (m : Spec.Module) (entry : Name) (entries : Array Name),
    OwnershipAccepted m entry → entry ∈ entries →
    ∀ (art : CompiledArtifact backend m.program entries entry)
      (srcOracle : Spec.ExternalOracle .bits32) (tgtOracle : FrozenTargetOracle),
      Spec.ExternalOracle.Admissible m srcOracle →
      FrozenOracleRel m target.HeapRel srcOracle tgtOracle →
      HasNoPrivateRuntimeImports art.artifact ∧
      ArtifactMeetsContract m target art srcOracle tgtOracle

/-- **Final Public Goal (Tier 3 Decoded `.wasm` Binary) — Compiler Coverage Contract:**
Every supported, accepted `(m, entry)` compiles cleanly through
`wasm32BinaryPipeline` to a `.wasm` binary exporting `entry` with a matching ABI
and zero private runtime host imports. -/
def CompilerV2Coverage
    {BinaryExport BinaryAbi : Type}
    (policyFor : Fir.Wasm.Module → Array Name → Fir.Wasm.Emit.ResidentLinker.Policy)
    (decodeExport : ByteArray → Name → Option (BinaryExport × BinaryAbi))
    (Supported : ImpureProgram → Array Name → Prop)
    (OwnershipAccepted : Spec.Module → Name → Prop)
    (HasNoPrivateRuntimeImports : ByteArray → Prop)
    (AbiMatches : BinaryAbi → Spec.Module → Name → Prop) : Prop :=
  let backend := wasm32BinaryPipeline policyFor decodeExport Supported
  ∀ (m : Spec.Module) (entry : Name) (entries : Array Name),
    OwnershipAccepted m entry → backend.Supported m.program entries → entry ∈ entries →
    ∃ (art : CompiledArtifact backend m.program entries entry),
      AbiMatches art.abi m entry ∧ HasNoPrivateRuntimeImports art.artifact

/-! ## 4. End-to-End FRO Composition (`Lean → Final Impure LCNF → Decoded .wasm`) -/

/-- Upstream FRO (`Lean → Final Impure LCNF`) refinement interface for one
compiled module `m` and entry `entry`.

### FRO Data-Shape Obligations (at the `Lean → Final Impure LCNF` boundary)
1. **Inductive tag coverage for `cases`:** every reachable constructor value
   scrutinized by `cases` has a tag covered by the emitted arms (or default arm).
2. **Constructor shape for `oproj` / `unbox` / scalar projections:** every
   projected operand is a live heap constructor (or boxed scalar) matching the
   expected field count and scalar layout.
3. **Exact constructor `numObjs` for shallow `del` (per `a5-delete.lean`):**
   every shallow `del` / sized `dec` supplies the exact runtime constructor
   `objectFields.size` required by `Spec.release`.
4. **Ownership acceptance & legal intermediate inputs:** FRO emits a `Spec.Module`
   satisfying `OwnershipAccepted m entry` and maps every legal Lean input to a
   legal `FrozenSourceInput` (`EntryArgs`, `Owned` with `base`, `HeapWF`,
   `rt.trace = #[]`, and heap realizability).

### Explicit Exclusions
Threads (`IO.asTask`, `Thunk.get` concurrency), re-entrant host-to-Wasm /
C-to-Lean callbacks, and cyclic `IO.Ref` graphs are explicitly excluded from
this single-threaded acyclic-heap contract. -/
structure FroUpstreamRefines
    {BinaryAbi LeanEvent LeanResult LeanExhaust LeanInput : Type}
    (m : Spec.Module) (entry : Name)
    (HeapRel : Spec.Heap .bits32 → MemoryState → AddrMap → Prop)
    (AbiMatches : BinaryAbi → Spec.Module → Name → Prop)
    (OwnershipAccepted : Spec.Module → Name → Prop)
    (srcOracle : Spec.ExternalOracle .bits32)
    (LeanEventRel : Spec.Event .bits32 → LeanEvent → Prop)
    (LeanResultRel : FrozenSourceResult → LeanResult → Prop)
    (LeanValidCut : FrozenSourceInput → Array (Spec.Event .bits32) → Nat → Empty → Prop)
    (LegalLeanInput : BinaryAbi → LeanInput → Prop)
    (RelatedLeanToLcnf : LeanInput → FrozenSourceInput → Prop)
    (LeanBehaves : LeanInput → Behavior LeanEvent LeanResult LeanExhaust → Prop) : Prop where
  accepted : OwnershipAccepted m entry
  midExists :
    ∀ abi leanInput, LegalLeanInput abi leanInput →
      ∃ lcnfInput, RelatedLeanToLcnf leanInput lcnfInput ∧
        FrozenLegalInput m entry HeapRel BinaryAbi AbiMatches abi lcnfInput
  refines :
    ∀ abi leanInput lcnfInput,
      LegalLeanInput abi leanInput →
      FrozenLegalInput m entry HeapRel BinaryAbi AbiMatches abi lcnfInput →
      RelatedLeanToLcnf leanInput lcnfInput →
      ∀ lcnfBeh, FrozenSourceBehaves m (Spec.stickyRcPolicy .bits32) srcOracle entry lcnfInput lcnfBeh →
        ∃ leanBeh, LeanBehaves leanInput leanBeh ∧
          Behavior.Refines LeanEventRel LeanResultRel (LeanValidCut lcnfInput) lcnfBeh leanBeh

/-- **End-to-End FRO + FIR Composition Corollary:**
Composes ANY upstream FRO `Lean → Final Impure LCNF` refinement theorem with
`CompilerV2Refinement` directly via `ArtifactRefines.trans` (plus
`NoExhaustionWithinHeadroom.trans` and `ValidCutIsReal.trans`), yielding full
`Lean → decoded .wasm bytes` refinement, headroom-bounded non-exhaustion,
cut honesty, and zero private runtime host imports. -/
theorem compose_fro_with_compiler_v2
    {BinaryExport BinaryAbi LeanEvent LeanResult LeanExhaust LeanInput : Type}
    {policyFor : Fir.Wasm.Module → Array Name → Fir.Wasm.Emit.ResidentLinker.Policy}
    {decodeExport : ByteArray → Name → Option (BinaryExport × BinaryAbi)}
    {Supported : ImpureProgram → Array Name → Prop}
    {OwnershipAccepted : Spec.Module → Name → Prop}
    {HasNoPrivateRuntimeImports : ByteArray → Prop}
    {target : Wasm32TargetContract (wasm32BinaryPipeline policyFor decodeExport Supported)}
    (hV2 : CompilerV2Refinement policyFor decodeExport Supported OwnershipAccepted
      HasNoPrivateRuntimeImports target)
    {m : Spec.Module} {entry : Name} {entries : Array Name} (hEntry : entry ∈ entries)
    (art : CompiledArtifact (wasm32BinaryPipeline policyFor decodeExport Supported)
      m.program entries entry)
    {srcOracle : Spec.ExternalOracle .bits32} {tgtOracle : FrozenTargetOracle}
    (hAdm : Spec.ExternalOracle.Admissible m srcOracle)
    (hOracle : FrozenOracleRel m target.HeapRel srcOracle tgtOracle)
    {LeanEventRel : Spec.Event .bits32 → LeanEvent → Prop}
    {LeanResultRel : FrozenSourceResult → LeanResult → Prop}
    {LeanValidCut : FrozenSourceInput → Array (Spec.Event .bits32) → Nat → Empty → Prop}
    {LegalLeanInput : BinaryAbi → LeanInput → Prop}
    {RelatedLeanToLcnf : LeanInput → FrozenSourceInput → Prop}
    {LeanBehaves : LeanInput → Behavior LeanEvent LeanResult LeanExhaust → Prop}
    {LeanFitsHeadroom : LeanInput → FrozenTargetInit → Prop}
    (hFro : FroUpstreamRefines m entry target.HeapRel target.AbiMatches OwnershipAccepted
      srcOracle LeanEventRel LeanResultRel LeanValidCut LegalLeanInput
      RelatedLeanToLcnf LeanBehaves)
    (hFits : ∀ leanInput lcnfInput targetInit,
      LegalLeanInput art.abi leanInput →
      FrozenLegalInput m entry target.HeapRel BinaryAbi target.AbiMatches art.abi lcnfInput →
      RelatedLeanToLcnf leanInput lcnfInput →
      FrozenRelatedStart target.HeapRel art lcnfInput targetInit →
      LeanFitsHeadroom leanInput targetInit →
      target.FitsHeadroom m entry lcnfInput targetInit) :
    let relStart := RelatedStartComp
      (FrozenLegalInput m entry target.HeapRel BinaryAbi target.AbiMatches)
      RelatedLeanToLcnf (FrozenRelatedStart target.HeapRel)
    let cut := target.ValidCut tgtOracle art.artifact art.exportSymbol
    HasNoPrivateRuntimeImports art.artifact ∧
    ArtifactRefines art
      (RelComp Eq LeanEventRel) (RelComp (HostPreservingResultRel target.HeapRel) LeanResultRel)
      cut LegalLeanInput relStart LeanBehaves (target.TargetBehaves tgtOracle) ∧
    NoExhaustionWithinHeadroom art LegalLeanInput relStart LeanFitsHeadroom
      (target.TargetBehaves tgtOracle) ∧
    ValidCutIsReal art cut LegalLeanInput relStart (target.TargetBehaves tgtOracle) := by
  obtain ⟨hNoPriv, hRef, hNoEx, hCutReal⟩ :=
    hV2 m entry entries hFro.accepted hEntry art srcOracle tgtOracle hAdm hOracle
  exact ⟨hNoPriv,
    hRef.trans (hFro.midExists art.abi) (hFro.refines art.abi),
    hNoEx.trans hFits,
    hCutReal.trans⟩

end Fir.Compiler.Contract

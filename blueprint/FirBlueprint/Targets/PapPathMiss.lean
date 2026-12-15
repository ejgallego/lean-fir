import FirTalos.ConcreteStructuredSimulation

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

/-- One zero-matched candidate in `resolvedClosureCandidateChain` executes its
two-step matcher and enters the else branch (the remaining chain) in 3 steps,
preserving store and locals while pushing one conditional label for `rest`. -/
private theorem structuredWasmResolvedClosureCandidateStepMissFinitePath
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {closureId : Lean.FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (candidate :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address)
    (remaining : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (closureLocal :
      locals.get closureIndex =
        some (.i32 (UInt32.ofNat address.value)))
    (hostSatisfies : hostEnv.Satisfies module spec)
    (failureClear : clearFailure initial = initial)
    (candidateNonmatching : candidate.matched = (0 : UInt32)) :
    FinitePath (StructuredWasmStep module hostEnv) 3
      ⟨initial,
        .running locals
          (resolvedClosureCandidateChain (candidate :: remaining) ++ rest),
        frames⟩
      ⟨initial,
        .running locals (resolvedClosureCandidateChain remaining),
        .label 0 locals.values rest :: frames⟩ := by
  have candidateOperationZero :
      closureMatchesStep candidate.function candidate.arity
          candidate.fixed initial
          [.i32 (UInt32.ofNat address.value)] =
        .Return [.i32 0] candidate.nextStore := by
    simpa [candidateNonmatching] using candidate.operation
  have candidateStore : candidate.nextStore = initial :=
    (closureMatchesStep_zero_store candidateOperationZero).trans failureClear
  have matcher :=
    candidate.matcherFinitePath
      (rest :=
        .iff 0 0 candidate.targetBody
            (resolvedClosureCandidateChain remaining) :: rest)
      (tail := locals.values) (frames := frames) closureLocal hostSatisfies
  have enter :
      StructuredWasmStep module hostEnv
        ⟨candidate.nextStore,
          .running
            { locals with values := .i32 candidate.matched :: locals.values }
            (.iff 0 0 candidate.targetBody
                (resolvedClosureCandidateChain remaining) :: rest),
          frames⟩
        ⟨candidate.nextStore,
          .running { locals with values := locals.values }
            (resolvedClosureCandidateChain remaining),
          .label 0 locals.values rest :: frames⟩ := by
    rw [candidateNonmatching]
    exact StructuredWasmStep.enterIffElse
  rw [candidateStore] at matcher enter
  have localsEta : { locals with values := locals.values } = locals := by
    cases locals
    rfl
  simpa [resolvedClosureCandidateChain, localsEta] using
    matcher.trans (.single enter)

/-- An empty resolved closure candidate chain is already at `[.unreachable] ++ rest`
with unchanged store, locals, and frames in 0 structured Wasm steps. -/
private theorem structuredWasmResolvedClosureCandidateChainAllMissNilFinitePath
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {closureId : Lean.FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} :
    FinitePath (StructuredWasmStep module hostEnv) 0
      ⟨initial,
        .running locals
          (resolvedClosureCandidateChain
            ([] : List (ClosureCandidateCase sourceModule sourceFunction
              labels module spec initial closureId closureIndex address)) ++
            rest),
        frames⟩
      ⟨initial, .running locals ([.unreachable] ++ rest), frames⟩ := by
  exact FinitePath.refl _

/-- A nonempty resolved closure candidate chain whose candidates all evaluate to
zero traverses every matcher and else branch in `3 * (tail.length + 1)` exact
structured Wasm steps, arriving at `[.unreachable]` with unchanged store and
locals, one outer label holding `rest`, and `tail.length` inner empty labels. -/
private theorem structuredWasmResolvedClosureCandidateChainAllMissConsFinitePath
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {closureId : Lean.FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (head :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address)
    (tail : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (closureLocal :
      locals.get closureIndex =
        some (.i32 (UInt32.ofNat address.value)))
    (hostSatisfies : hostEnv.Satisfies module spec)
    (failureClear : clearFailure initial = initial)
    (allNonmatching :
      ∀ candidate, candidate ∈ head :: tail →
        candidate.matched = (0 : UInt32)) :
    FinitePath (StructuredWasmStep module hostEnv)
      (3 * (tail.length + 1))
      ⟨initial,
        .running locals
          (resolvedClosureCandidateChain (head :: tail) ++ rest),
        frames⟩
      ⟨initial,
        .running locals [.unreachable],
        List.replicate tail.length (.label 0 locals.values []) ++
          .label 0 locals.values rest :: frames⟩ := by
  induction tail generalizing head rest frames with
  | nil =>
      have headMiss : head.matched = (0 : UInt32) :=
        allNonmatching head (by simp)
      have step :=
        structuredWasmResolvedClosureCandidateStepMissFinitePath
          (module := module) (hostEnv := hostEnv) (rest := rest)
          (frames := frames) head [] closureLocal hostSatisfies failureClear
          headMiss
      simpa [resolvedClosureCandidateChain] using step
  | cons next remaining ih =>
      have headMiss : head.matched = (0 : UInt32) :=
        allNonmatching head (by simp)
      have tailNonmatching :
          ∀ candidate, candidate ∈ next :: remaining →
            candidate.matched = (0 : UInt32) := by
        intro candidate mem
        exact allNonmatching candidate (by simp [mem])
      have headPath :=
        structuredWasmResolvedClosureCandidateStepMissFinitePath
          (module := module) (hostEnv := hostEnv) (rest := rest)
          (frames := frames) head (next :: remaining) closureLocal
          hostSatisfies failureClear headMiss
      have tailPath :=
        ih (rest := []) (frames := .label 0 locals.values rest :: frames)
          next tailNonmatching
      have tailPath' :
          FinitePath (StructuredWasmStep module hostEnv)
            (3 * (remaining.length + 1))
            ⟨initial,
              .running locals
                (resolvedClosureCandidateChain (next :: remaining)),
              .label 0 locals.values rest :: frames⟩
            ⟨initial,
              .running locals [.unreachable],
              List.replicate (remaining.length + 1)
                  (.label 0 locals.values []) ++
                .label 0 locals.values rest :: frames⟩ := by
        simpa [FirTalos.Concrete.List.replicate_succ_append] using tailPath
      simpa [List.length_cons, Nat.mul_add, Nat.add_comm] using
        headPath.trans tailPath'

/-- Unified all-miss structured Wasm execution for an arbitrary resolved closure
candidate chain `candidates` with no matching candidate. In exact
`3 * candidates.length` steps, the machine preserves `store` and `locals` and
arrives at `.unreachable` with either `[.unreachable] ++ rest` and unchanged
`frames` (when `candidates` is empty) or `[.unreachable]` and the nested
conditional label stack (when `candidates` is nonempty). -/
theorem structuredWasmResolvedClosureCandidateChainAllMissFinitePath
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {closureId : Lean.FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (candidates : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (closureLocal :
      locals.get closureIndex =
        some (.i32 (UInt32.ofNat address.value)))
    (hostSatisfies : hostEnv.Satisfies module spec)
    (failureClear : clearFailure initial = initial)
    (allNonmatching :
      ∀ candidate, candidate ∈ candidates →
        candidate.matched = (0 : UInt32)) :
    FinitePath (StructuredWasmStep module hostEnv)
      (3 * candidates.length)
      ⟨initial,
        .running locals
          (resolvedClosureCandidateChain candidates ++ rest),
        frames⟩
      ⟨initial,
        .running locals
          (if candidates.isEmpty then [.unreachable] ++ rest
            else [.unreachable]),
        if candidates.isEmpty then frames
        else
          List.replicate (candidates.length - 1)
              (.label 0 locals.values []) ++
            .label 0 locals.values rest :: frames⟩ := by
  cases candidates with
  | nil =>
      simpa using
        structuredWasmResolvedClosureCandidateChainAllMissNilFinitePath
          (sourceModule := sourceModule) (sourceFunction := sourceFunction)
          (labels := labels) (module := module) (hostEnv := hostEnv)
          (spec := spec) (initial := initial) (locals := locals)
          (closureId := closureId) (closureIndex := closureIndex)
          (address := address) (rest := rest) (frames := frames)
  | cons head tail =>
      simpa using
        structuredWasmResolvedClosureCandidateChainAllMissConsFinitePath
          (module := module) (hostEnv := hostEnv) (rest := rest)
          (frames := frames) head tail closureLocal hostSatisfies failureClear
          allNonmatching

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

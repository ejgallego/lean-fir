import FirBlueprint.Targets.PapPathSelection
import FirBlueprint.Targets.PapPathMiss
import FirBlueprint.Targets.PapPathHit
import FirTalos.ConcreteStructuredSimulation

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- A matcher label saves the suffix of the call. Nested matchers save
only empty continuations above it. With zero tests the suffix remains
in the running tape. -/
def dispatchFrames (locals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (tests : Nat) : List StructuredWasmFrame :=
  if tests = 0 then frames else
    List.replicate (tests - 1) (.label 0 locals.values []) ++
      .label 0 locals.values rest :: frames

/-- A common observation point for two executions of the matcher chain.
On a hit both enter the same candidate body in the same store. On a
miss both reach the unreachable instruction in the initial store.
Only the number of enclosing labels and the corresponding step count
may differ. -/
def DispatchComparison (m : Wasm.Module) (host : Wasm.HostEnv Host)
    (st : Wasm.Store Host) (locals : Wasm.Locals) (frames : List StructuredWasmFrame)
    (full short rest : Wasm.Program) (hasMatcher : Prop)
    (selected : Wasm.Store Host → Wasm.Program → Prop) : Prop :=
  ∃ (n k : Nat) (after : Wasm.Store Host) (body : Wasm.Program),
    k ≤ n ∧ (hasMatcher → 0 < k ∧ selected after body) ∧
    (¬ hasMatcher → after = st ∧ body = [.unreachable]) ∧
    FinitePath (StructuredWasmStep m host) (3 * n)
      ⟨st, .running locals full, frames⟩
      ⟨after, .running locals (if n = 0 then body ++ rest else body),
        dispatchFrames locals rest frames n⟩ ∧
    FinitePath (StructuredWasmStep m host) (3 * k)
      ⟨st, .running locals short, frames⟩
      ⟨after, .running locals (if k = 0 then body ++ rest else body),
        dispatchFrames locals rest frames k⟩


/-- Every test of a live closure that can match is retained. The matched
case, when present, occurs at the first positive test in the old list. -/
theorem compare_dispatch
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {labels : LabelContext}
    {m : Wasm.Module} {spec : Wasm.HostSpec Host} {initial : Wasm.Store Host}
    {cid : FVarId} {idx : Nat} {addr : Word32} {w : RefinementWitness}
    {rt : RuntimeState} {loc : Location} {cell : HeapCell}
    {fn : Name} {arity : Nat} {caps : Array Value} {names : Array Name}
    {host : Wasm.HostEnv Host} {locals : Wasm.Locals}
    (cs : List (ClosureCandidateCase sm sf labels m spec initial cid idx addr))
    {hasMatcher : Prop} (existsMatch : (∃ c ∈ cs, c.matched ≠ 0) ↔ hasMatcher)
    (related : ConcreteRuntimeRel initial.host.runtime w rt)
    (dispatch : w.closureDispatch = initial.host.closureDispatch)
    (descriptors : w.closureDescriptors = initial.host.closureDescriptors)
    (mapped : w.locations.lookup? loc = some addr)
    (found : findCell? rt.heap loc = some cell) (live : cell.live = true)
    (payload : cell.object = .closure fn arity caps) (kept : names.contains fn = true)
    (read : locals.get idx = some (.i32 (UInt32.ofNat addr.value)))
    (satisfies : host.Satisfies m spec) (clear : clearFailure initial = initial)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    DispatchComparison m host initial locals frames
      (resolvedClosureCandidateChain cs ++ rest)
      (resolvedClosureCandidateChain (cs.filter fun c => names.contains c.function) ++ rest)
      rest hasMatcher (fun after body => ∃ c,
        cs.find? (fun c => c.matched != 0) = some c ∧ c.function = fn ∧ c.arity = arity ∧
        c.fixed = caps.size ∧ c.nextStore = after ∧ c.targetBody = body) := by
  let keep := fun c : ClosureCandidateCase sm sf labels m spec initial cid idx addr =>
    names.contains c.function
  rcases closureCandidates_filter_selection_of_refines cs related dispatch descriptors
      mapped found live payload kept with
    ⟨all, remaining⟩ | ⟨before, chosen, suffix, eq, zero, one, name, size, fixed, short, _⟩
  · have no : ¬ hasMatcher := by
      intro matchExists
      obtain ⟨c, mem, ne⟩ := existsMatch.mpr matchExists
      exact ne (all c mem)
    refine ⟨cs.length, (cs.filter keep).length, initial, [.unreachable],
      List.length_filter_le _ _, fun yes => (no yes).elim, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
    · simpa [dispatchFrames] using
        structuredWasmResolvedClosureCandidateChainAllMissFinitePath
          (rest := rest) (frames := frames) cs read satisfies clear all
    · simpa [dispatchFrames, keep] using
        structuredWasmResolvedClosureCandidateChainAllMissFinitePath
          (rest := rest) (frames := frames) _ read satisfies clear remaining
  · have yes := existsMatch.mp ⟨chosen, by rw [eq]; simp, by rw [one]; decide⟩
    obtain ⟨fullRun, shortRun, _, _, _⟩ :=
      papClosureDispatchSimultaneousHitPrefixFinitePaths (rest := rest) (frames := frames)
        before chosen suffix keep read satisfies clear zero one
    refine ⟨before.length + 1, (before.filter keep).length + 1,
      chosen.nextStore, chosen.targetBody, Nat.succ_le_succ (List.length_filter_le _ _),
      fun _ => ⟨Nat.zero_lt_succ _, chosen, ?_, name, size, fixed, rfl, rfl⟩,
      fun no => (no yes).elim, ?_, ?_⟩
    · have failed : before.find? (fun c => c.matched != 0) = none := by
        apply List.find?_eq_none.mpr
        exact fun c mem => by simp [zero c mem]
      rw [eq, List.find?_append, failed]
      simp [one]
    · rw [eq]
      simpa [dispatchFrames] using fullRun
    · rw [short]
      simpa [dispatchFrames, keep] using shortRun


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

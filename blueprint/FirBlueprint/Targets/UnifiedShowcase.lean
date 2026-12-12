import FirBlueprint.Targets.UnifiedShowcaseRelease

/-! Running the mixed word and factorial entry with both inputs variable. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment.Examples (roundTripRuntime)
open private validationExternals from Fir.Validation.LCNF
open private factorialDecl someInfo showcaseDecl finish
  from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private codeOf evalOne from FirBlueprint.Targets.CoreFragmentPreservation
open private factorialSteps machine yields Steps from FirBlueprint.Targets.UnifiedFactorial
open private fresh from FirBlueprint.Targets.UnifiedShowcaseRelease

namespace FirBlueprint.Targets.UnifiedFragment.Examples.Showcase

open Captures

private abbrev inputEnv (x k : UInt64) : Env :=
  [(⟨`inputNat⟩, .object (.tagged k)), (⟨`inputWord⟩, .scalar (.uint64 x))]

private abbrev destination (x k : UInt64) : Env :=
  [(⟨`result⟩, .scalar (.uint64 x)), (⟨`unboxed⟩, .scalar (.uint64 x)),
    (⟨`field⟩, .object (.heap 0)), (⟨`option⟩, .object (.heap 1)),
    (⟨`box⟩, .object (.heap 0))] ++ inputEnv x k

theorem execution {x k : UInt64} {t : RuntimeState} (released : Released x k t) :
    UnifiedExecutionBudget showcaseProgram [] {} (inputEnv x k) (codeOf showcaseDecl) t
      (.returned (.scalar (.uint64 x))) (80 + factorialAllocationBytes k.toNat) := by
  obtain ⟨mid, drop, dec⟩ := released.drops
  have recursive := (factorialExact k.toNat (fresh x) (.tagged k)).1
  let before := roundTripRuntime x
  let cost := factorialAllocationBytes k.toNat
  rw [show 80 + factorialAllocationBytes k.toNat = 40 + (40 + (0 + (cost + 0))) by dsimp [cost]; omega]
  refine .letBind (headBytes := 40)
    (.box (middle := semanticBoxResult {} (.uint64 x)) (value := .object (.heap 0)) rfl rfl rfl) ?_
  refine .letBind (headBytes := 40)
    (.ctor (info := someInfo) (middle := before) (value := .object (.heap 1)) rfl (evalOne rfl) rfl) ?_
  refine UnifiedExecutionBudget.catch (middle := before) (destination := destination x k)
    (entryBytes := 0) (bodyBytes := cost + 0) (.cases ⟨_, 1, rfl, rfl, rfl⟩ ?_) ?_
  · refine .letBind (tailBytes := 0) (.proj (value := .object (.heap 0)) rfl rfl rfl) ?_
    refine .letBind (tailBytes := 0) (.unbox (value := .scalar (.uint64 x)) rfl rfl rfl ?_)
      (.jump rfl (evalOne rfl) rfl)
    intro kind type
    have same : kind = .uint64 := by
      cases kind <;> first | rfl | exact absurd (congrArg Expr.constName! type) (by decide +kernel)
    subst kind
    exact .heap _ (.uint64 x) rfl rfl rfl rfl
  · exact .call (target := factorialDecl) (tailBytes := 0) rfl (evalOne rfl) rfl rfl rfl
      recursive (.dec rfl drop (.dec rfl dec (.ret rfl)))

private abbrev cleanup : LCNF.Code .impure :=
  .dec ⟨`factorial⟩ 1 true false none <|
  .dec ⟨`option⟩ 1 true false (some 1) <|
  .return ⟨`result⟩

private abbrev joins : JoinEnv := [(finish.fvarId, finish)]

private abbrev pending (x k : UInt64) : List Frame :=
  [.bind ⟨`factorial⟩ cleanup (destination x k) joins]

set_option maxRecDepth 8192 in
private theorem enter (x k : UInt64) :
    Steps 10 (initialState showcaseProgram showcaseName (args x k) {})
      (machine (roundTripRuntime x) [(⟨`n⟩, .object (.tagged k))] [] (pending x k)
        (codeOf factorialDecl)) := by
  apply SourceFuel.exhausted_iff.mp
  cbv


private theorem decrement {s t : RuntimeState} {env : Env} {id : FVarId}
    {v : Value} {fields : Option Nat} {tail : LCNF.Code .impure}
    (found : lookupValue env id = .ok v)
    (changed : decValue s v 1 true = .ok t) :
    executeStep validationExternals (machine s env joins [] (.dec id 1 true false fields tail)) =
      .next (machine t env joins [] tail) := by
  simp [machine, Recovery.atControl, executeStep, coreStep, found, changed]

/-- Ten advances enter factorial. Its result resumes the caller,
which decrements twice and yields the word before inspection. -/
theorem run_iff {x k : UInt64} {t : RuntimeState} {fuel : Nat} {obs : Observation}
    (released : Released x k t) :
    runProgram fuel validationExternals showcaseProgram showcaseName (args x k) {} = .done obs ↔
      18 * k.toNat + 24 ≤ fuel ∧ obs = ReturnedObservation t (.scalar (.uint64 x)) := by
  obtain ⟨mid, drop, dec⟩ := released.drops
  obtain ⟨env, recSteps⟩ := factorialSteps k.toNat (fresh x) (.tagged k)
  have call := FirTalos.Correctness.ExecSteps.withFrameSuffix (suffix := pending x k) recSteps
  let bound := bind (destination x k) ⟨`factorial⟩ (answer x k).2
  have tail : Steps 4 (yields (answer x k).1 env (pending x k) (answer x k).2)
      (Recovery.atControl showcaseProgram t bound joins [] (.yielded (.scalar (.uint64 x)))) := by
    refine .step (second := machine (answer x k).1 bound joins [] cleanup) rfl ?_
    exact .step (decrement rfl drop) (.step (decrement rfl dec) (.step rfl (.refl _)))
  have steps := execSteps_trans_exact (enter x k) (execSteps_trans_exact call tail)
  rw [show 18 * k.toNat + 24 = 10 + (18 * k.toNat + 9 + 4) + 1 by omega]
  exact SourceFuel.result_iff steps rfl


theorem measured {x k : UInt64} {t : RuntimeState} (released : Released x k t) :
    MeasuredReturn showcaseProgram showcaseName (args x k) {} t (.scalar (.uint64 x))
      (18 * k.toNat + 24) (80 + factorialAllocationBytes k.toNat) :=
  MeasuredReturn.of_run_iff (decl := showcaseDecl) showcaseAdmitted rfl rfl (by decide)
    rfl (execution released) (fun {_ _} => run_iff released)

/-- Including both caller allocations leaves the same last admissible
input as for the standalone factorial at the initial cursor. -/
theorem budget_iff (n : Nat) {heap : MemoryState} (initial : heap.heapCursor = heapBase) :
    heap.AddressSpaceBudget (80 + factorialAllocationBytes n) ↔ n ≤ 70201 := by
  refine ⟨fun h => factorialBudget_necessary (h.weaken (Nat.le_add_left _ _)),
    fun le => ⟨by rw [initial]; decide, ?_⟩⟩
  have upper := factorialCost_mono le
  rw [FactorialBounds.costs.1] at upper
  rw [initial]
  unfold heapBase wordModulus
  omega

open private compilerRows initialState start from FirBlueprint.Targets.UnifiedFragmentShowcasePreservation
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The compiler runs before either input is chosen. Every word is
returned unchanged, even if the discarded product is a heap natural.
The postcondition relates the target store to the released source heap. -/
theorem range :
    ∃ symbolic target hosts, Compiles showcaseProgram symbolic target hosts ∧
      ∀ x k : UInt64, k.toNat ≤ 70201 →
        ∃ t, Released x k t ∧
          MeasuredReturn showcaseProgram showcaseName (args x k) {} t (.scalar (.uint64 x))
            (18 * k.toNat + 24) (80 + factorialAllocationBytes k.toNat) ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule showcaseName.toString
            (initialStore symbolic target.wasmModule unifiedProvider)
            [.i32 (UInt32.ofNat (k.toNat * 2 + 1)), .i64 x]
            (fun store results => RefinedReturnPost t (.scalar (.uint64 x)) .uint64 [] store results ∧
              results = [.i64 x]) := by
  obtain ⟨sym, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution (decl := showcaseDecl) (body := codeOf showcaseDecl)
      (paramKinds := #[.uint64, .tobject]) (resultKind := .uint64)
      showcaseAdmitted rfl rfl (by decide) (by cbv) (by cbv)
  obtain ⟨rfl, rfl, rfl⟩ := compilerRows lowered adapted resolved
  refine ⟨_, _, _, ⟨lowered, validated, adapted, resolved⟩, ?_⟩
  intro x k fits
  obtain ⟨t, released⟩ := release x k
  have small : k.toNat ≤ maxImmediatePayload := by unfold maxImmediatePayload; omega
  have state := initialState ((budget_iff k.toNat (heap := start.host.runtime.heap) rfl).mpr fits)
  obtain ⟨idx, exported, threshold, runs⟩ := (agree (args := args x k)
    (physical := [.i32 (UInt32.ofNat (k.toNat * 2 + 1)), .i64 x]) state rfl
    (.cons (.word64 .uint64) (.cons (.word32 (.tobject (.tagged (.immediate k small)))) .nil))
    (execution released)).2
  refine ⟨t, released, measured released, idx, exported, threshold, fun fuel enough => ?_⟩
  obtain ⟨vs, st, ran, post⟩ := runs fuel enough
  exact ⟨vs, st, ran, post, RefinedReturnPost.uint64_values post⟩

end FirBlueprint.Targets.UnifiedFragment.Examples.Showcase

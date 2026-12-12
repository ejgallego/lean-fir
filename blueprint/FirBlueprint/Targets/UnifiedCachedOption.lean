import FirBlueprint.Targets.UnifiedPublication
import FirBlueprint.Targets.UnifiedArrayExtension

/-! A cold nullary export returning an Option with a boxed UInt64.
Publication makes both the outer object and the owned box persistent. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private someInfo letBind arg from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private mixedInitial Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.UnifiedFragment.CachedOption

def entry : Name := `cachedOption

def body (x : UInt64) : LCNF.Code .impure :=
  letBind `word LCNF.ImpureType.uint64 (.lit (.uint64 x)) <|
  letBind `box LCNF.ImpureType.tobject (.box LCNF.ImpureType.uint64 ⟨`word⟩) <|
  letBind `option LCNF.ImpureType.tobject (.ctor someInfo #[arg `box]) <|
  .return ⟨`option⟩

def decl (x : UInt64) : LCNF.Decl .impure :=
  { name := entry, params := #[], type := LCNF.ImpureType.tobject, value := .code (body x),
    levelParams := [], inlineAttr? := none }

def program (x : UInt64) : ImpureProgram := ⟨#[decl x]⟩

def result : Value := .object (.heap 1)

def ordinary (x : UInt64) : RuntimeState :=
  { nextLocation := 2
    heap := [(1, semanticConstructorCell someInfo #[.object (.heap 0)]), (0, semanticBoxCell (.uint64 x))] }

def cached (x : UInt64) : RuntimeState :=
  { nextLocation := 2
    globals := [(entry, result)]
    heap := [(1, { semanticConstructorCell someInfo #[.object (.heap 0)] with rc := 0, persistent := true }),
      (0, { semanticBoxCell (.uint64 x) with rc := 0, persistent := true })] }

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem admitted (x : UInt64) : UnifiedProgram (program x) entry := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

theorem kind (x : UInt64) : effectiveDeclarationResultKind? (decl x) = some .tobject := by cbv

theorem derivation (x : UInt64) :
    UnifiedExecutionBudget (program x) [] {} [] (body x) (ordinary x) (.returned result) 80 := by
  refine .letBind (headBytes := 0) (tailBytes := 80) (.lit rfl) ?_
  refine .letBind (headBytes := 40) (tailBytes := 40)
    (.box (id := ⟨`word⟩) rfl rfl (value := .object (.heap 0)) rfl) ?_
  refine .letBind (headBytes := 40) (tailBytes := 0)
    (.ctor (info := someInfo) (args := #[arg `box]) (fields := #[.object (.heap 0)])
      rfl (by cbv) (value := result) (middle := ordinary x) rfl) ?_
  exact .ret rfl

theorem publish (x : UInt64) : (ordinary x).setGlobal entry result = cached x := by cbv

theorem changed (x : UInt64) :
    ReturnedObservation (cached x) result ≠ ReturnedObservation (ordinary x) result := by
  rw [← publish, Nullary.observation_changes_iff]
  exact ⟨1, semanticConstructorCell someInfo #[.object (.heap 0)], rfl, rfl, rfl, rfl⟩

/-- The first call binds the word, boxes it, constructs the result,
then yields and publishes it. The two 40-byte allocations are charged
only on this call. -/
theorem first_iff (x : UInt64) {fuel cost : Nat} {obs : Observation} :
    measuredProgram fuel (program x) entry #[] {} = some (.done obs, cost) ↔
      7 ≤ fuel ∧ obs = ReturnedObservation (cached x) result ∧ cost = 80 := by
  let start := initialState (program x) entry #[] {}
  let last := match run 6 validationExternals start with
    | .outOfFuel state => state
    | .done _ => start
  have prefixRun : run 6 validationExternals start = .outOfFuel last := by
    unfold last start
    cbv
  have terminal : executeStep validationExternals last =
      .done (ReturnedObservation (cached x) result) := by
    unfold last start
    cbv
  have shape := SourceFuel.result_iff (fuel := fuel) (actual := obs)
    (SourceFuel.exhausted_iff.mp prefixRun) terminal
  obtain ⟨_, first, _⟩ := Nullary.repeat_iff (decl := decl x)
    (admitted x) rfl rfl rfl (runtime := {}) rfl (derivation x) (.inl (by decide))
  constructor
  · intro metered
    obtain ⟨enough, same⟩ := shape.mp (SourceMeter.run_eq metered)
    exact ⟨enough, same, (first.mp metered).2.2⟩
  · rintro ⟨enough, rfl, rfl⟩
    exact (Nullary.miss_iff (decl := decl x) (body := body x) (value := result)
      (admitted x) rfl rfl rfl rfl rfl).mpr
      ⟨shape.mpr ⟨enough, rfl⟩, _, derivation x, by rw [publish]⟩

theorem next_iff (x : UInt64) {fuel cost : Nat} {obs : Observation} :
    measuredProgram fuel (program x) entry #[] (cached x) = some (.done obs, cost) ↔
      2 ≤ fuel ∧ obs = ReturnedObservation (cached x) result ∧ cost = 0 :=
  Nullary.hit_iff rfl

/-- For every choice of literal, the actual validated export realizes
the two ordinary objects and cannot realize the published state. -/
theorem compiled (x : UInt64) :
    ∃ symbolic target hosts, Compiles (program x) symbolic target hosts ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString mixedInitial []
        (RefinedReturnPost (ordinary x) result .tobject []) ∧
      ¬ ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString mixedInitial []
        (RefinedReturnPost (cached x) result .tobject []) := by
  obtain ⟨sym, target, hosts, lowered, validated, adapted, resolved, cold⟩ :=
    Nullary.coldExport (body := body x) (admitted x) rfl rfl rfl (kind x)
  have state : ExecutionState unifiedProvider {} mixedInitial (initialWitness #[] #[]) 80 :=
    ⟨ConcreteRuntimeRel.moduleInitial #[] #[] [], by simp [FirBlueprint.Targets.CoreFragment.AllObjectFields],
      rfl, rfl, ⟨rfl, rfl⟩, by constructor <;> decide +kernel⟩
  obtain ⟨final, execution, _, _, positive, negative⟩ :=
    cold (value := result) (fuel := 7) state rfl ((first_iff x).mpr ⟨by decide, rfl, rfl⟩) rfl
  have same := (execution.uniqueResult (decl := decl x) (derivation x) (admitted x) rfl rfl
    (.inl (by decide))).1
  subst final
  rw [publish] at negative
  exact ⟨sym, target, hosts, ⟨lowered, validated, adapted, resolved⟩, positive, negative⟩

end FirBlueprint.Targets.UnifiedFragment.CachedOption

import FirBlueprint.Targets.PairPhysicalCheck
import FirBlueprint.Targets.PairNumericCheck
import FirBlueprint.Targets.PairScheduleAdapter

/-! Compilation-lifting equations for the parametric `PairProgram.Invocation`
family: uniqueness of `ScheduleIndices q`, existence of a checked unified
compilation for any `i : ScheduleIndices q`, and exact symbolic, physical, and
host-resolution equations for any checked compilation of `q.source`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem forall₂_option_eq {α β : Type} {f : α → Option β}
    {xs : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ (fun x y => f x = some y) xs ys₁)
    (h₂ : List.Forall₂ (fun x y => f x = some y) xs ys₂) :
    ys₁ = ys₂ := by
  induction h₁ generalizing ys₂ with
  | nil =>
    cases h₂
    rfl
  | cons hx _ ih =>
    cases h₂ with
    | cons hx' h₂' =>
      rw [Option.some.inj (hx.symm.trans hx'), ih h₂']

private theorem checkUnifiedCompilation_resolveHosts
    {program : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation program = .ok compiled) :
    FirTalos.Concrete.resolveHosts compiled.symbolic = .ok compiled.hosts := by
  cases lowered : lowerSupported program with
  | error =>
    simp [checkUnifiedCompilation, lowered, Except.mapError, Bind.bind, Except.bind] at checked
  | ok symbolic =>
    cases adapted : FirTalos.adapt symbolic with
    | error =>
      simp [checkUnifiedCompilation, lowered, adapted, Except.mapError, Bind.bind,
        Except.bind] at checked
    | ok target =>
      cases resolved : FirTalos.Concrete.resolveHosts symbolic with
      | error =>
        simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind,
          Except.bind] at checked
      | ok hosts =>
        simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind,
          Except.bind, Pure.pure, Except.pure] at checked
        subst compiled
        exact resolved

/-- Any two `ScheduleIndices q` witnesses agree identically because every
individual runtime call index and every scheduled count call index is uniquely
determined by `callIndex? q.symbolicModule`. -/
theorem pap_scheduleIndices_unique {q : PairProgram.Invocation}
    (i₁ i₂ : ScheduleIndices q) : i₁ = i₂ := by
  rcases i₁ with ⟨a₁, b₁, d₁, e₁, f₁, g₁, h₁, j₁, c₁,
    ha₁, hb₁, hd₁, he₁, hf₁, hg₁, hh₁, hj₁, hc₁⟩
  rcases i₂ with ⟨a₂, b₂, d₂, e₂, f₂, g₂, h₂, j₂, c₂,
    ha₂, hb₂, hd₂, he₂, hf₂, hg₂, hh₂, hj₂, hc₂⟩
  have hEqA : a₁ = a₂ := Option.some.inj (ha₁.symm.trans ha₂)
  have hEqB : b₁ = b₂ := Option.some.inj (hb₁.symm.trans hb₂)
  have hEqD : d₁ = d₂ := Option.some.inj (hd₁.symm.trans hd₂)
  have hEqE : e₁ = e₂ := Option.some.inj (he₁.symm.trans he₂)
  have hEqF : f₁ = f₂ := Option.some.inj (hf₁.symm.trans hf₂)
  have hEqG : g₁ = g₂ := Option.some.inj (hg₁.symm.trans hg₂)
  have hEqH : h₁ = h₂ := Option.some.inj (hh₁.symm.trans hh₂)
  have hEqJ : j₁ = j₂ := Option.some.inj (hj₁.symm.trans hj₂)
  have hEqC : c₁ = c₂ := forall₂_option_eq hc₁ hc₂
  subst hEqA hEqB hEqD hEqE hEqF hEqG hEqH hEqJ hEqC
  rfl

/-- For any `q : PairProgram.Invocation` and any `i : ScheduleIndices q`,
`checkUnifiedCompilation q.source` succeeds with `q.symbolicModule`, the
physical Wasm module `q.physicalModule i.body`, and resolved concrete hosts. -/
theorem pap_schedule_checked_compilation (q : PairProgram.Invocation)
    (i : ScheduleIndices q) :
    ∃ compiled,
      checkUnifiedCompilation q.source = .ok compiled ∧
      compiled.symbolic = q.symbolicModule ∧
      compiled.target.wasmModule = q.physicalModule i.body ∧
      FirTalos.Concrete.resolveHosts q.symbolicModule = .ok compiled.hosts := by
  obtain ⟨compiled, checked, hSym, _, i₀, hWasm⟩ :=
    q.schedule_accepted q.physical_schedule_valid
  have hResolved : FirTalos.Concrete.resolveHosts q.symbolicModule = .ok compiled.hosts := by
    rw [← hSym]
    exact checkUnifiedCompilation_resolveHosts checked
  rw [pap_scheduleIndices_unique i₀ i] at hWasm
  exact ⟨compiled, checked, hSym, hWasm, hResolved⟩

/-- Every `compiled` produced by `checkUnifiedCompilation q.source = .ok compiled`
has exact symbolic module `q.symbolicModule`, physical Wasm module
`q.physicalModule i.body`, and concrete host resolution
`FirTalos.Concrete.resolveHosts q.symbolicModule = .ok compiled.hosts`. -/
theorem pap_schedule_compilation_equations (q : PairProgram.Invocation)
    (i : ScheduleIndices q) {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation q.source = .ok compiled) :
    compiled.symbolic = q.symbolicModule ∧
    compiled.target.wasmModule = q.physicalModule i.body ∧
    FirTalos.Concrete.resolveHosts q.symbolicModule = .ok compiled.hosts := by
  obtain ⟨compiled₀, checked₀, hSym, hWasm, hResolved⟩ :=
    pap_schedule_checked_compilation q i
  have hEq : compiled = compiled₀ := Except.ok.inj (checked.symm.trans checked₀)
  subst hEq
  exact ⟨hSym, hWasm, hResolved⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

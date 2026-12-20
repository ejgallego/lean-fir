import FirBlueprint.Targets.NatFragmentPressureScan

/-! One fixed program, input, and source observation. The target
returns or fails at one of three different addition sites according
to the space remaining in the store. -/

open FirBlueprint.Contracts FirBlueprint.Targets.SourceSafety FirBlueprint.Targets.UnifiedFragment
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Multi

open private multiStepSource multiStepCanonical from FirBlueprint.Targets.NatFragmentMultiStep

theorem pressure :
    ∃ p : Profile, ∃ sym target hosts ctx fn,
      lowerSupported multiStepProgram = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∃ spec : ConcreteSupportedExport multiStepProgram ctx p.code sym fn target hosts
          (`natFragmentMultiStep).toString, ∃ l r final value,
      let start := sourceCodeState ctx {} (args p) p.code
      Body.Exact Provider.addOnly start ⟨12,120,6442450942⟩ final value ∧
      (∀ reserve, SafeThrough Provider.addOnly LocalCharge 12 start reserve ↔ 120 ≤ reserve) ∧
      ∀ cursor, Body.AtCursor cursor →
        let st := Body.shifted sym target cursor
        let params := Provider.stack l r
        LCNFEntryCondition spec Provider.addOnly [] 0 {} (args p) st (Provider.witness sym) params ∧
        ∃ observed, ReturnedObservation final value = ReturnedObservation observed value ∧
        (cursor + 120 ≤ wordModulus ↔ ConcreteExportTerminatesWith hosts.env target.wasmModule
          (`natFragmentMultiStep).toString st params
          (fun last results => RefinedReturnPost observed value spec.sourceResultKind [] last results ∧
            NatAddRun.read? last results = some 6442450942)) ∧
        (wordModulus < cursor + 120 ↔ ∃ stop n, stop? cursor = some (stop,n) ∧
          ConcreteExportTrapsWith hosts.env target.wasmModule (`natFragmentMultiStep).toString
            st params (unpaidPost stop n)) := by
  obtain ⟨p, sym, target, hosts, low, valid, ad, res, ⟨g⟩⟩ :=
    Provider.Generated.ofProgram multiStepSource multiStepCanonical
  obtain ⟨l, r, entry, _⟩ :=
    g.immediateEntry Provider.handler_refines 2147483647 2147483647 0 (by decide) (by decide) (by decide)
  have incl := Body.included Provider.implements
  obtain ⟨final, value, computed, _⟩ := Body.checked multiStepSource multiStepCanonical g.spec
    Provider.addition incl entry Table.normalized (predict p)
  have enough : (Body.Prediction.mk 12 120 6442450942).fuel ≤ 12 := Nat.le_refl _
  have actual := (computed.2 12).1.mpr enough
  refine ⟨p, _, _, _, _, _, low, valid, ad, res, g.spec, l, r, _, _, computed,
    fun _ => SourceMeter.sufficient_iff (Body.meter incl) ((computed.2 12).2.mpr enough), ?_⟩
  intro cursor legal
  have moved := Body.shift p g.spec entry legal
  refine ⟨moved, ?_⟩
  obtain ⟨_, _, other, classified⟩ := Body.checked multiStepSource multiStepCanonical g.spec
    Provider.addition incl moved Table.normalized (predict p)
  have same := RunResult.done.inj (actual.symm.trans ((other.2 12).1.mpr enough))
  have returned := congrArg Observation.outcome same
  cases Outcome.returned.inj returned
  refine ⟨_, same, ?_⟩
  unfold Body.Classified at classified
  have post := classified.1
  have trapped := classified.2.2
  have eq : (Body.shifted sym target cursor).host.runtime.heap.heapCursor = cursor := rfl
  have row := scan p legal
  unfold args at row
  rw [eq, row] at trapped
  simp only [Option.some.injEq] at trapped
  rw [eq] at post
  refine ⟨?_, ?_⟩
  · rw [show cursor + 120 ≤ wordModulus ↔ 120 ≤ wordModulus - cursor by omega]
    exact post
  · rw [show wordModulus < cursor + 120 ↔ ¬ 120 ≤ wordModulus - cursor by omega]
    exact trapped

end Multi

end FirBlueprint.Targets.NatFragment

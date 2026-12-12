import FirBlueprint.Targets.NatFragmentProviders
import FirBlueprint.Targets.NatFragmentReady

/-! Source soundness before any check of the stored types. The same
invariant supports step admission after imposing the canonical profile. -/

open FirBlueprint.Targets.UnifiedFragment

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


namespace Source

variable {u v : Value} {a b : Nat} {q : Shape program entryName}
  {steps cost : Nat} {s : MachineState} {impl : ExternalImpl}

def Sound (q : Shape program entryName) (rt : RuntimeState) (u v : Value)
    (a b : Nat) (impl : ExternalImpl) : Prop :=
  let initial := initialState program entryName #[u,v] rt
  let bytes := (formula program entryName).bytes a b
  (∀ {i current}, ExecSteps impl i initial current →
    ∃ k paid rest, neededFuel program entryName = i + k + 1 ∧ bytes = paid + rest ∧
      SourceMeter.measure impl localCharge? i initial = some (.outOfFuel current, paid) ∧
      Invariant q rt a b k rest current) ∧
  ∃ final value,
    Growth rt final ∧ NatArgument final value (result program entryName a b) ∧ Local rt value ∧
    (∀ l, value = .object (.heap l) → rt.nextLocation ≤ l ∧
      maxTaggedPayload < result program entryName a b ∧
      findCell? final.heap l = some { object := .natural (result program entryName a b) }) ∧
    ∀ fuel,
      (∀ obs, runProgram fuel impl program entryName #[u,v] rt = .done obs ↔
        neededFuel program entryName ≤ fuel ∧ obs = ReturnedObservation final value) ∧
      (SourceMeter.measure impl localCharge? fuel initial =
        some (.done (ReturnedObservation final value), bytes) ↔ neededFuel program entryName ≤ fuel)

theorem Shape.sound (q : Shape program entryName) (provider : ProvidesAdd impl)
    (bounded : Below rt) (left : NatArgument rt u a) (right : NatArgument rt v b) :
    Sound q rt u v a b impl := by
  have invariant := Invariant.start (q := q) bounded left right
  refine ⟨?_, ?_⟩
  · intro i current path
    obtain ⟨k, paid, rest, count, sum, measured, after⟩ := invariant.prefix provider path
    exact ⟨k, paid, rest, by rw [q.fuel]; omega, sum, measured, after⟩
  · obtain ⟨last, value, steps, done, frame, typed, created, measured⟩ := invariant.runToEnd provider
    refine ⟨_, value, frame, typed, created, ?_, ?_⟩
    · rintro l rfl
      exact frame.owned created typed
    intro fuel
    rw [q.fuel]
    exact ⟨fun _ => SourceFuel.result_iff steps done,
      fun h => ((SourceFuel.result_iff steps done).mp (SourceMeter.run_eq h)).1,
      measured fuel⟩

theorem sound (source : SourceProgram program entryName) :
    ∃ q : Shape program entryName,
      ∀ {impl rt u v a b}, ProvidesAdd impl → Below rt →
        NatArgument rt u a → NatArgument rt v b → Sound q rt u v a b impl := by
  obtain ⟨q⟩ := shape source
  exact ⟨q, fun handler bounded left right => q.sound handler bounded left right⟩

theorem canonicalSound (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program) :
    ∃ p : EntryProfile program entryName, ∃ sym target hosts ctx fn,
      lowerSupported program = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      PreservesNamedExecution program entryName target hosts ∧
      Nonempty (ConcreteGeneratedInternalDeclaration program p.entry ctx p.code sym fn target) ∧
      (∀ {rt u v a b}, Below rt → NatArgument rt u a → NatArgument rt v b →
        Sound (ofProfile p) rt u v a b validationExternals) ∧
      ∀ {rt a b steps cost s}, Invariant (ofProfile p) rt a b steps cost s → SiteOK ctx sym s := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨sym, target, hosts, lower, valid, adapt, resolve, preservation⟩ :=
    natFragmentCompilerPreservation source canonical
  have found : program.findDecl? p.entry.name = some p.entry := by rw [p.entryNamed]; exact p.findEntry
  have entry : abiKind? p.entry.type = .ok (some .tobject) := by
    rw [p.entryType]; exact abiKind?_tobject
  obtain ⟨rootCtx, _, root, caches, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lower).mp (p.wasmSupported source))
    lower adapt resolve found p.entryCode entry
  obtain ⟨ctx, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
    (caller := rootCtx) root.contextProgram caches root.programNamesUnique
    lower adapt found p.entryCode entry
  exact ⟨p, _, _, _, _, _, lower, valid, adapt, resolve, preservation, ⟨row⟩,
    fun bounded left right => (ofProfile p).sound provides bounded left right,
    fun h => h.ready lower row⟩

end Source

end FirBlueprint.Targets.NatFragment

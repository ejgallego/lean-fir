import FirBlueprint.Targets.CapturedDecoded
import FirBlueprint.Targets.CapturedAddInputs

/-! Exact domain and cost of the captured affine function. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open FirBlueprint.Targets.UnifiedFragment.Recovery (atControl)
open private validationExternals from Fir.Validation.LCNF
open private codeOf evalTwo from FirBlueprint.Targets.CoreFragmentPreservation
open private naturalValue? naturalValue?_iff from FirBlueprint.Targets.UnifiedExternalMeter
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms

namespace Affine

variable {s : RuntimeState} {av bv : Value} {a b : Nat}

def read? (s : RuntimeState) (av bv : Value) : Option (Nat × Nat) := do
  let a ← naturalValue? s ``Nat.add av
  let b ← naturalValue? s ``Nat.add bv
  return (a, b)

theorem read_iff :
    read? s av bv = some (a, b) ↔ NatArgument s av a ∧ NatArgument s bv b := by
  simp [read?, Option.bind_eq_some_iff, naturalValue?_iff]

theorem of_return {fuel obs result}
    (done : runProgram fuel validationExternals capturedAffineNat ``sourceAffineNat
      #[av, bv] s = .done obs)
    (returned : obs.outcome = .returned result) :
    ∃ a b, read? s av bv = some (a, b) := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    let env := bind (bind [] affineDecl.params[0].fvarId av) affineDecl.params[1].fvarId bv
    let start := atControl capturedAffineNat s env [] [] (.code (codeOf affineDecl))
    change run fuel validationExternals start = .done obs at done
    obtain ⟨a, b, left, right⟩ :=
      additionRequired (start := start) (left := av) (right := bv)
        rfl rfl (evalTwo rfl rfl) affineAddDecl.findDecl rfl (by decide +kernel) rfl done returned
    exact ⟨a, b, read_iff.mpr ⟨left, right⟩⟩

theorem returns_iff (fuel : Nat)
    (fresh : ∀ l c, findCell? s.heap l = some c → l < s.nextLocation) :
    (∃ obs v, runProgram fuel validationExternals capturedAffineNat ``sourceAffineNat
        #[av, bv] s = .done obs ∧ obs.outcome = .returned v) ↔
      ∃ a b, read? s av bv = some (a, b) ∧ 15 ≤ fuel := by
  constructor
  · rintro ⟨obs, v, done, returned⟩
    obtain ⟨a, b, read⟩ := of_return done returned
    obtain ⟨left, right⟩ := read_iff.mp read
    obtain ⟨_, _, _, measured⟩ := Captures.affineMeasured left right fresh
    obtain ⟨_, metered⟩ := (Static.measured_iff Static.captures.1
      capturedAffineNat_unifiedProgram affineDecl.findDecl affineDecl.body
      (by decide) (args := #[av, bv]) rfl returned).mpr done
    exact ⟨a, b, read, (measured.mp metered).1⟩
  · rintro ⟨a, b, read, enough⟩
    obtain ⟨left, right⟩ := read_iff.mp read
    obtain ⟨_, _, _, measured⟩ := Captures.affineMeasured left right fresh
    exact ⟨_, _, SourceMeter.run_eq (measured.mpr ⟨enough, rfl, rfl⟩), rfl⟩

end Affine

theorem affineFromReturn :
    ∃ symbolic target hosts, Compiles capturedAffineNat symbolic target hosts ∧
      ∀ {s initial w av bv aw bw fuel obs v},
        ExecutionState unifiedProvider s initial w 0 →
        ValueRel w .tobject (.word32 aw) av → ValueRel w .tobject (.word32 bw) bv →
        runProgram fuel validationExternals capturedAffineNat ``sourceAffineNat
          #[av, bv] s = .done obs →
        obs.outcome = .returned v →
        ∃ a b, Affine.read? s av bv = some (a, b) ∧
          DecodedRun capturedAffineNat ``sourceAffineNat #[av, bv] s initial
            [physicalOfLane (.word32 bw), physicalOfLane (.word32 aw)] target hosts
            fuel obs v ((a + b) + (a + 1)) 15 (affineBytes a b) := by
  obtain ⟨sym, target, hosts, compiled, agree⟩ := decodedExport Static.capturedReturns.1
  refine ⟨_, _, _, compiled, ?_⟩
  intro s initial w av bv aw bw fuel obs v state avRel bvRel done returned
  obtain ⟨a, b, read⟩ := Affine.of_return done returned
  obtain ⟨left, right⟩ := Affine.read_iff.mp read
  obtain ⟨_, _, natural, measured⟩ :=
    Captures.affineMeasured left right state.related.heap.locationsBeforeNext
  exact ⟨a, b, read, agree state rfl (.cons (.word32 avRel) (.cons (.word32 bvRel) .nil))
    done returned natural measured⟩

end FirBlueprint.Targets.CapturedRealAlgorithms

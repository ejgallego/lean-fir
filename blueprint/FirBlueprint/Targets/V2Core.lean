import Fir.LeanIR.Arch
import Fir.LeanIR.Spec
import Fir.LeanIR.SourceFuel
import Fir.LeanIR.SourceSafety
import Fir.LeanIR.SourceMeter
import Fir.LeanIR.ExternalReplay
import Fir.Compiler.Target
import Fir.Compiler.TargetProbes
import Fir.Wasm.Bits32
import Fir.Wasm.Concrete.ReferenceCountCorrectness
import Fir.Wasm.ValidateLaws
import FirTalos.ValidateLaws
import FirTalos.Binary
import FirTalos.Resident.LinkFacts
import FirTalos.Counterexamples.AddressSpaceZero
import FirTalos.Correctness.StructuredWasmLift
import FirTalos.Correctness.StructuredWasmHalt
import FirTalos.Correctness.StructuredWasmCall
import FirTalos.ConcreteResidentRelease
import FirTalos.ConcreteRootResult
import FirTalos.VerticalSliceBits32
import FirTalos.ControlReusePreservedScalar

/-!
Non-draft Blueprint verification umbrella importing the promoted FIR v2 core
libraries (`Fir.*` and `FirTalos.*`) so `scripts/audit_blueprint_axioms.py`
audits real checked v2 theorems with zero custom axioms.
-/

namespace FirBlueprint.Targets.V2Core

open Fir.LeanIR Fir.Compiler

/-- Re-exported check confirming heterogeneous transitivity of `Behavior.Refines`
is available and axiom-clean through the Blueprint target audit. -/
theorem v2_refines_trans_audit
    {E₁ E₂ E₃ R₁ R₂ R₃ X₁ X₂ X₃ : Type}
    {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {Res₁₂ : R₁ → R₂ → Prop} {Res₂₃ : R₂ → R₃ → Prop}
    {ValidCut₁ : Array E₁ → Nat → X₁ → Prop}
    {ValidCut₂ : Array E₂ → Nat → X₂ → Prop}
    {a : Behavior E₁ R₁ X₁} {b : Behavior E₂ R₂ X₂} {c : Behavior E₃ R₃ X₃}
    (hab : Behavior.Refines R₁₂ Res₁₂ ValidCut₁ a b)
    (hbc : Behavior.Refines R₂₃ Res₂₃ ValidCut₂ b c) :
    Behavior.Refines (RelComp R₁₂ R₂₃) (RelComp Res₁₂ Res₂₃) ValidCut₁ a c :=
  Behavior.Refines.trans hab hbc

end FirBlueprint.Targets.V2Core

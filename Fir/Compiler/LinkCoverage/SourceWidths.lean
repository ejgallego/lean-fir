import Fir.Compiler.LinkCoverage.SourceDescriptors
import Fir.Compiler.LinkCoverage.MetadataBounds

/-!
# A sufficient source bound for resident linking

The check inspects the declarations and their bodies without running the
lowerer. Failure is inconclusive, since different sites can share descriptors
and declarations can be absent from the dispatch table. The precise check
on a lowered module is `Metadata.fits`.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage CoreCoverage

namespace Metadata

private def literalFits (l : LCNF.LetDecl .impure) : Bool :=
  match l.value with
  | .lit (.str s) => s.utf8ByteSize ≤ Concrete.maxImmediatePayload
  | .lit (.nat n) => n.log2 < naturalBits
  | _ => true

/-- Only source sizes are needed here. A declaration with `a` parameters
can use at most `a - 1` captures in a partial application. -/
def sourceFits (p : ImpureProgram) : Bool :=
  p.decls.size < UInt32.size && descriptorBound p < UInt32.size &&
    p.decls.all fun d => d.params.size ≤ captureLimit && (declLets d).all literalFits

theorem sourceFits_iff (p : ImpureProgram) :
    sourceFits p = true ↔
      p.decls.size < UInt32.size ∧ descriptorBound p < UInt32.size ∧
      (∀ d ∈ p.decls, d.params.size ≤ captureLimit) ∧
      (∀ s, HasLiteral p (.str s) → StringFits s) ∧
      (∀ n, HasLiteral p (.nat n) → NaturalFits n) := by
  simp only [sourceFits, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨⟨size,count⟩,ok⟩
    refine ⟨size,count,fun d hd => (ok d hd).1,?_,?_⟩
    · rintro s ⟨d,hd,l,hl,e⟩
      have h := (ok d hd).2 l hl
      simp only [literalFits, e, decide_eq_true_eq] at h
      exact h
    · rintro n ⟨d,hd,l,hl,e⟩
      have h := (ok d hd).2 l hl
      simp only [literalFits, e, decide_eq_true_eq] at h
      exact (naturalFits_iff _).mpr h
  · rintro ⟨size,count,arity,str,nat⟩
    refine ⟨⟨size,count⟩,fun d hd => ⟨arity d hd,?_⟩⟩
    intro l hl
    unfold literalFits
    split
    · rename_i s eq
      exact decide_eq_true (show s.utf8ByteSize ≤ Concrete.maxImmediatePayload from str s ⟨d,hd,l,hl,eq⟩)
    · rename_i n eq
      exact decide_eq_true ((naturalFits_iff n).mp (nat n ⟨d,hd,l,hl,eq⟩))
    · rfl

theorem widths_of_source {m : Spec.Module} {entry : Name} {raw : Fir.Wasm.Module}
    (acc : Accepted m entry) (sup : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) (fit : sourceFits m.program = true) :
    Widths raw := by
  obtain ⟨size,count,arity,str,nat⟩ := (sourceFits_iff _).mp fit
  refine widths_of_targets acc sup low ?_ ?_ ?_
    (Nat.lt_of_le_of_lt (dispatchSize acc sup low) size)
    (Nat.lt_of_le_of_lt (descriptorSize acc sup low) count)
  · intro s k mem
    exact str s (traced_validated acc sup low _ mem).1
  · intro n k mem
    exact nat n (traced_validated acc sup low _ mem).1
  · intro d hd _
    rw [capturesFit_iff]
    have stat := arity d hd
    have pos : 0 < captureLimit := by decide
    omega

end Metadata

/-- Admitted programs within the source bounds yield a validated closed
artifact with every requested export, or the prescribed binary size refusal. -/
theorem compileBinaryArtifact_ok_of_source
    {Export Abi : Type} {lookup : ByteArray → Name → Option (Export × Abi)}
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (acc : Accepted m entry) (sup : (binaryBackend lookup).Supported m.program entries)
    (fit : Metadata.sourceFits m.program = true) :
    (∃ artifact,
      compileBinaryArtifact m.program entries = .ok artifact ∧
      validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    ∃ n, compileBinaryArtifact m.program entries = .error (binaryTooLargeError n) := by
  obtain ⟨raw,low⟩ := lower_ok_of_validated sup.1.1
  exact compileBinaryArtifact_ok_of_widths acc sup low (Metadata.widths_of_source acc sup.1.1 low fit)

end Fir.Compiler.LinkCoverageGeneral

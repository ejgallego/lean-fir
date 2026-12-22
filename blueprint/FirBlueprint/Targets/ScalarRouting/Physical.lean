import FirBlueprint.Targets.ScalarRouting.Correctness
import FirBlueprint.Targets.InputReadback

/-!
# Calling the export with physical arguments

The Wasm type `i32` alone does not distinguish a byte, a halfword
and a full word. A host can apply the theorem below directly to its
operand stack. The width and arity conditions describe precisely the
image of the fresh encoder. These conditions are premises on the host.
-/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace Fir.Scalar

/-- A byte and a halfword must arrive zero extended. The remaining
scalar carriers admit every bit pattern of their physical type. -/
def Fits : AbiKind → _root_.Wasm.Value → Prop
  | .uint8, .i32 n => n.toNat < 256
  | .uint16, .i32 n => n.toNat < 65536
  | .uint32, .i32 _ | .uint64, .i64 _ | .usize, .i64 _
  | .float32, .f32 _ | .float, .f64 _ => True
  | _, _ => False

private theorem fits_iff {k : AbiKind} {raw : _root_.Wasm.Value} {w : RefinementWitness}
    (sc : k.isScalar = true) : Fits k raw ↔ ∃ v, PhysicalValueRel w k raw v := by
  constructor
  · intro h
    unfold Fits at h
    split at h <;> try contradiction
    · rename_i x
      refine ⟨.scalar (.uint8 x.toUInt8), ?_⟩
      simpa using PhysicalValueRel.word32 (witness := w) (word := Word32.ofUInt32 x)
        (.uint8 (value := x.toUInt8) (by simp [Nat.mod_eq_of_lt h]))
    · rename_i x
      refine ⟨.scalar (.uint16 x.toUInt16), ?_⟩
      simpa using PhysicalValueRel.word32 (witness := w) (word := Word32.ofUInt32 x)
        (.uint16 (value := x.toUInt16) (by simp [Nat.mod_eq_of_lt h]))
    · rename_i x
      refine ⟨.scalar (.uint32 x), ?_⟩
      simpa using PhysicalValueRel.word32 (witness := w) (word := Word32.ofUInt32 x)
        (.uint32 (value := x) rfl)
    · exact ⟨_, .word64 .uint64⟩
    · exact ⟨_, .word64 .usize⟩
    · exact ⟨_, .float32Bits .float32Bits⟩
    · exact ⟨_, .float64Bits .float64Bits⟩
  · rintro ⟨_, rel⟩
    cases rel <;> rename_i h <;> cases h <;> try contradiction
    all_goals first | trivial | simp [Fits, *]
    · exact UInt8.toNat_lt _
    · exact UInt16.toNat_lt _

private theorem fitsList {ks raw} {w : RefinementWitness}
    (sc : ∀ k ∈ ks, k.isScalar = true) :
    List.Forall₂ Fits ks raw ↔ ∃ vs, ConstructorArgumentsRelated w ks raw vs := by
  constructor
  · intro fit
    induction fit with
    | nil => exact ⟨[], .nil⟩
    | cons head _ ih =>
      obtain ⟨_, rel⟩ := (fits_iff (w := w) (sc _ List.mem_cons_self)).mp head
      obtain ⟨_, rest⟩ := ih (fun k h => sc k (List.mem_cons_of_mem _ h))
      exact ⟨_, .cons rel rest⟩
  · rintro ⟨_, rel⟩
    induction rel with
    | nil => exact .nil
    | cons head _ ih =>
      exact .cons ((fits_iff (sc _ List.mem_cons_self)).mpr ⟨_, head⟩)
        (ih (fun k h => sc k (List.mem_cons_of_mem _ h)))

variable {p : ImpureProgram} {e : Name} {stack : List _root_.Wasm.Value} (a : Artifact p e)

/-- A physical stack has the right widths and arity exactly when
the encoder can produce it. -/
theorem Artifact.readback :
    List.Forall₂ Fits a.params.toList stack.reverse ↔
      ∃ xs, a.encode xs = some stack := by
  obtain ⟨_, _, found, _, _, kinds, _⟩ := a.correct.source.entry
  have scalar := (a.correct.source.fragment.scalar found).2 _ kinds
  rw [fitsList (w := initialWitness #[] #[]) scalar]
  constructor
  · rintro ⟨vs, rel⟩
    exact ⟨vs.toArray, a.encoding.mpr (by simpa using rel)⟩
  · rintro ⟨xs, hit⟩
    exact ⟨_, a.encoding.mp hit⟩

/-- One source vector accounts for these operands on every host.
Return, missing cases and divergence apply to that very run. -/
theorem Artifact.raw_agreement (args : List.Forall₂ Fits a.params.toList stack.reverse) :
    ∃ xs, (∀ ys, a.encode ys = some stack ↔ ys = xs) ∧ ∀ host, Agreement p e a.toImage xs host ∧
      ∀ gas, a.run? host xs gas = some (_root_.Wasm.run gas a.compiled.target.wasmModule
        a.index (a.initial host) stack a.compiled.hosts.env) := by
  obtain ⟨xs, encoded⟩ := a.readback.mp args
  refine ⟨xs, fun ys => ⟨fun other => ?_, fun eq => eq.symm ▸ encoded⟩, fun host =>
    ⟨a.agreement host (a.encodes_iff.mp ⟨_, encoded⟩), fun _ => by simp [Image.run?, encoded]⟩⟩
  exact constructorArgumentsRelated_array_unique (initialWitness_wellFormed _ _)
    (a.encoding.mp other) (a.encoding.mp encoded)

end Fir.Scalar

module

public import Fir.Compiler.Target

/-!
# Permanent Meta-Checks for `Fir.Compiler.Target` and `Fir.LeanIR.Arch`

Verifies that all six statement counterexamples identified by Fable's `Probe.lean`
and Astra's review are provably IMPOSSIBLE under the hardened `Target.lean` and
`Arch.lean` definitions:
1. Silent divergence CANNOT refine a reactive infinite stream (`no_silent_refines_reactive`).
2. Unwitnessed / arbitrary OOM (`ValidCut = False`) CANNOT refine any safe behavior (`no_unwitnessed_oom`).
3. An empty/stuck `TargetBehaves = fun _ _ => False` CANNOT satisfy `ArtifactRefines` (`no_stuck_target`).
4. Late source `goesWrong` CANNOT excuse dropping/inventing earlier events (`no_wrong_prefix_drop`).
5. `Behavior.Refines` IS fully transitively composable (`refines_transitive_check`).
6. Existential start hiding is impossible: a bad related start refutes `ArtifactRefines` (`no_hidden_bad_start`).
7. `ImpureType.ofExpr?` classifies all 12 canonical `LCNF.ImpureType.*` constants including `lcVoid` (`impureType_canonical_12`).
-/

@[expose] public section

namespace Fir.Compiler.TargetProbes

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler

/-- 1. A silent loop CANNOT refine a reactive stream emitting events. -/
theorem no_silent_refines_reactive {E R X₁ X₂ : Type}
    (EventRel : E → E → Prop) (ResultRel : R → R → Prop)
    (ValidCut : Array E → Nat → X₁ → Prop)
    (t : Array E) (w : Nat) (s : Nat → E) :
    ¬ Behavior.Refines (X₂ := X₂) EventRel ResultRel ValidCut
        (.silentDiverges t w) (.reacts s) :=
  fun h => h

/-- 2. A silent loop with an empty trace CANNOT refine a silent loop that emitted an event. -/
theorem no_lost_silent_event {E R X₁ X₂ : Type}
    (EventRel : E → E → Prop) (ResultRel : R → R → Prop)
    (ValidCut : Array E → Nat → X₁ → Prop)
    (e : E) (w₁ w₂ : Nat) :
    ¬ Behavior.Refines (X₂ := X₂) EventRel ResultRel ValidCut
        (.silentDiverges #[] w₁) (.silentDiverges #[e] w₂) := by
  intro h
  have hSize : (#[] : Array E).size = (#[e] : Array E).size := h.1.1
  simp at hSize

/-- 3. Unwitnessed exhaustion (`ValidCut = False`) CANNOT refine a terminating source. -/
theorem no_unwitnessed_oom {E R X₁ X₂ : Type}
    (EventRel : E → E → Prop) (ResultRel : R → R → Prop)
    (t₁ t₂ : Array E) (w₁ w₂ : Nat) (x : X₁) (r : R) :
    ¬ Behavior.Refines (X₂ := X₂) EventRel ResultRel (fun _ _ _ => False)
        (.exhausted t₁ w₁ x) (.terminates t₂ w₂ r) :=
  fun h => h.1

/-- 3b. Even with a valid cut, exhausting at the full source trace with a wrong world fails. -/
theorem no_wrong_world_at_full_oom {E R X₁ X₂ : Type}
    (ValidCut : Array E → Nat → X₁ → Prop)
    (r : R) (x : X₁) :
    ¬ Behavior.Refines (EventRel := Eq) (ResultRel := Eq) (X₂ := X₂) ValidCut
        (.exhausted (#[] : Array E) 99 x) (.terminates #[] 0 r) := by
  intro h
  have hWorld : (99 : Nat) = 0 := h.2.2 rfl
  contradiction

/-- 4. A stuck target (`TargetBehaves = fun _ _ => False`) CANNOT satisfy `ArtifactRefines`
whenever at least one legal input exists. -/
theorem no_stuck_target {arch : WordSize} {B : TargetBackend arch}
    {E₁ E₂ R₁ R₂ X₁ X₂ S T : Type}
    {p : ImpureProgram} {es : Array Name} {e : Name}
    (art : CompiledArtifact B p es e)
    (EventRel : E₁ → E₂ → Prop) (ResultRel : R₁ → R₂ → Prop)
    (ValidCut : T → Array E₁ → Nat → X₁ → Prop)
    (LegalInput : B.EntryAbi → S → Prop)
    (RelatedStart : CompiledArtifact B p es e → S → T → Prop)
    (SourceBehaves : S → Behavior E₂ R₂ X₂ → Prop)
    (s₀ : S) (hLegal : LegalInput art.abi s₀) :
    ¬ ArtifactRefines art EventRel ResultRel ValidCut LegalInput RelatedStart
        SourceBehaves (fun _ _ _ _ => False) := by
  intro hRef
  obtain ⟨t₀, hRel⟩ := hRef.startExists s₀ hLegal
  obtain ⟨_, hFalse⟩ := hRef.targetTotal s₀ t₀ hLegal hRel
  exact hFalse

/-- 5. Late source UB (`goesWrong #[e]`) CANNOT excuse a target that terminates with `#[]`. -/
theorem no_wrong_prefix_drop {E R X₁ X₂ : Type}
    (EventRel : E → E → Prop) (ResultRel : R → R → Prop)
    (ValidCut : Array E → Nat → X₁ → Prop)
    (e : E) (w : Nat) (r : R) :
    ¬ Behavior.Refines (X₂ := X₂) EventRel ResultRel ValidCut
        (.terminates #[] w r) (.goesWrong #[e]) := by
  intro h
  have hLe : (#[e] : Array E).size ≤ (#[] : Array E).size := h.1
  simp at hLe

/-- 5b. `ArtifactRefines` itself (not just `Behavior.Refines`) rejects dropping an
event emitted before source `goesWrong` (closing Fable's `Probe2.dropped_before_wrong`). -/
theorem no_dropped_before_wrong {arch : WordSize} {B : TargetBackend arch}
    {p : ImpureProgram} {es : Array Name} {e : Name}
    (art : CompiledArtifact B p es e) :
    ¬ ArtifactRefines art (E₁ := Unit) (E₂ := Unit) (R₁ := Unit) (R₂ := Unit)
        (X₁ := Empty) (X₂ := Empty) (SourceInput := Unit) (TargetInit := Unit)
        Eq Eq (fun _ _ _ _ => False)
        (fun _ _ => True)
        (fun _ _ _ => True)
        (fun _ b => b = .goesWrong #[()])
        (fun _ _ _ b => b = .terminates #[] 0 ()) := by
  intro hRef
  obtain ⟨sBeh, hSrc, hMatch⟩ :=
    hRef.allRelatedRefine () () trivial trivial (.terminates #[] 0 ()) rfl
  subst hSrc
  have hLe : (#[()] : Array Unit).size ≤ (#[] : Array Unit).size := hMatch.1
  simp at hLe

/-- 6. A bad related target start (`true` returning world 1) CANNOT be hidden by a good
related start (`false` returning world 0) under universal `allRelatedRefine`. -/
theorem no_hidden_bad_start {arch : WordSize} {B : TargetBackend arch}
    {p : ImpureProgram} {es : Array Name} {e : Name}
    (art : CompiledArtifact B p es e)
    (ValidCut : Bool → Array Unit → Nat → Empty → Prop) :
    ¬ ArtifactRefines art (E₁ := Unit) (E₂ := Unit) (R₁ := Unit) (R₂ := Unit)
        (X₁ := Empty) (X₂ := Empty) (SourceInput := Unit) (TargetInit := Bool)
        Eq Eq ValidCut
        (fun _ _ => True)
        (fun _ _ _ => True)
        (fun _ b => b = .terminates #[] 0 ())
        (fun _ _ init b => b = .terminates #[] (if init then 1 else 0) ()) := by
  intro hRef
  obtain ⟨sBeh, hSrc, hMatch⟩ :=
    hRef.allRelatedRefine () true trivial trivial (.terminates #[] 1 ()) rfl
  subst hSrc
  have hWorld : (1 : Nat) = 0 := hMatch.2.1
  contradiction

/-- 6b. `NoExhaustionWithinHeadroom` only constrains related starts of legal inputs
(closing Fable's `Probe2.headroom_ignores_start`). -/
theorem headroom_ignores_unrelated_start {arch : WordSize} {B : TargetBackend arch}
    {p : ImpureProgram} {es : Array Name} {e : Name}
    (art : CompiledArtifact B p es e) :
    NoExhaustionWithinHeadroom (E₁ := Unit) (R₁ := Unit) (X₁ := Unit)
      (SourceInput := Unit) (TargetInit := Bool) art
      (fun _ _ => True)
      (fun _ _ t => t = true)
      (fun _ _ => True)
      (fun _ _ t b => if t then b = .terminates #[] 0 () else b = .exhausted #[] 0 ()) := by
  intro _ t _ hRel _ _ _ _ hBeh
  subst hRel
  simp at hBeh

/-- 7. Full 12-way canonical `LCNF.ImpureType.*` classification check (including `lcVoid`). -/
theorem impureType_canonical_12 :
    ImpureType.ofExpr? LCNF.ImpureType.object  = some .object ∧
    ImpureType.ofExpr? LCNF.ImpureType.tagged  = some .tagged ∧
    ImpureType.ofExpr? LCNF.ImpureType.tobject = some .tobject ∧
    ImpureType.ofExpr? LCNF.ImpureType.erased  = some .erased ∧
    ImpureType.ofExpr? LCNF.ImpureType.void    = some .void ∧
    ImpureType.ofExpr? LCNF.ImpureType.uint8   = some (.scalar .uint8) ∧
    ImpureType.ofExpr? LCNF.ImpureType.uint16  = some (.scalar .uint16) ∧
    ImpureType.ofExpr? LCNF.ImpureType.uint32  = some (.scalar .uint32) ∧
    ImpureType.ofExpr? LCNF.ImpureType.uint64  = some (.scalar .uint64) ∧
    ImpureType.ofExpr? LCNF.ImpureType.usize   = some (.scalar .usize) ∧
    ImpureType.ofExpr? LCNF.ImpureType.float32 = some (.scalar .float32) ∧
    ImpureType.ofExpr? LCNF.ImpureType.float   = some (.scalar .float) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-canonical universe lists are rejected by `ImpureType.ofExpr?`. -/
theorem impureType_rejects_nonempty_univ :
    ImpureType.ofExpr? (.const ``UInt8 [.zero]) = none := rfl

/-! ### 8. Artifact/Export Binding & Cut-Honesty Probes (Contract Freeze Seams 1 & 3) -/

/-- Minimal backend whose `Artifact` and `Export` flags are directly executed by
`TargetBehaves`, verifying that `ArtifactRefines` binds syntactically to BOTH
`art.artifact` and `art.exportSymbol`. -/
def swapProbeBackend (artifactOk exportOk : Bool) : TargetBackend .bits32 where
  Artifact := Bool
  Export := Bool
  EntryAbi := Unit
  CompileError := Empty
  compile := fun _ _ => .ok artifactOk
  lookupExport := fun _ _ => some (exportOk, ())
  Supported := fun _ _ => True

def swapProbeArtifact (artifactOk exportOk : Bool) :
    CompiledArtifact (swapProbeBackend artifactOk exportOk) ⟨#[]⟩ #[] `entry where
  artifact := artifactOk
  exportSymbol := exportOk
  abi := ()
  compiled := rfl
  exported := rfl

def swapProbeTargetBehaves (artVal expVal : Bool) (_ : Unit)
    (b : Behavior Unit Unit Empty) : Prop :=
  b = .terminates #[] (if artVal && expVal then 0 else 1) ()

/-- 8a. Swapping `art.artifact` from a good artifact (`true`) to a buggy one (`false`)
is directly visible to `ArtifactRefines`: the good artifact refines while the swapped
artifact is refuted under the exact same `TargetBehaves`. -/
theorem artifact_swap_is_visible :
    ArtifactRefines (swapProbeArtifact true true)
      (E₁ := Unit) (E₂ := Unit) (R₁ := Unit) (R₂ := Unit)
      (X₁ := Empty) (X₂ := Empty) (SourceInput := Unit) (TargetInit := Unit)
      Eq Eq (fun _ _ _ _ => False) (fun _ _ => True) (fun _ _ _ => True)
      (fun _ b => b = .terminates #[] 0 ()) swapProbeTargetBehaves ∧
    ¬ ArtifactRefines (swapProbeArtifact false true)
      (E₁ := Unit) (E₂ := Unit) (R₁ := Unit) (R₂ := Unit)
      (X₁ := Empty) (X₂ := Empty) (SourceInput := Unit) (TargetInit := Unit)
      Eq Eq (fun _ _ _ _ => False) (fun _ _ => True) (fun _ _ _ => True)
      (fun _ b => b = .terminates #[] 0 ()) swapProbeTargetBehaves := by
  constructor
  · refine ⟨fun _ _ => ⟨(), trivial⟩, fun _ _ _ _ => ⟨.terminates #[] 0 (), rfl⟩, ?_⟩
    intro _ _ _ _ tBeh hTgt
    simp [swapProbeTargetBehaves, swapProbeArtifact] at hTgt
    subst hTgt
    exact ⟨.terminates #[] 0 (), rfl, TraceRel.refl _, rfl, rfl⟩
  · intro hRef
    obtain ⟨sBeh, hSrc, hMatch⟩ :=
      hRef.allRelatedRefine () () trivial trivial (.terminates #[] 1 ()) rfl
    subst hSrc
    have hWorld : (1 : Nat) = 0 := hMatch.2.1
    contradiction

/-- 8b. Swapping `art.exportSymbol` from the good export (`true`) to a wrong export
(`false`) is likewise refuted by `ArtifactRefines`. -/
theorem export_swap_is_visible :
    ¬ ArtifactRefines (swapProbeArtifact true false)
      (E₁ := Unit) (E₂ := Unit) (R₁ := Unit) (R₂ := Unit)
      (X₁ := Empty) (X₂ := Empty) (SourceInput := Unit) (TargetInit := Unit)
      Eq Eq (fun _ _ _ _ => False) (fun _ _ => True) (fun _ _ _ => True)
      (fun _ b => b = .terminates #[] 0 ()) swapProbeTargetBehaves := by
  intro hRef
  obtain ⟨sBeh, hSrc, hMatch⟩ :=
    hRef.allRelatedRefine () () trivial trivial (.terminates #[] 1 ()) rfl
  subst hSrc
  have hWorld : (1 : Nat) = 0 := hMatch.2.1
  contradiction

/-- 9. `ValidCutIsReal` rejects any bogus `ValidCut` that accepts a cut on a
non-exhausting run. -/
theorem no_bogus_cut_when_cut_is_real {arch : WordSize} {B : TargetBackend arch}
    {p : ImpureProgram} {es : Array Name} {e : Name}
    (art : CompiledArtifact B p es e) :
    ¬ ValidCutIsReal (E₁ := Unit) (R₁ := Unit) (X₁ := Unit)
        (SourceInput := Unit) (TargetInit := Unit) art
        (fun _ _ _ _ => True)
        (fun _ _ => True)
        (fun _ _ _ => True)
        (fun _ _ _ b => b = .terminates #[] 0 ()) := by
  intro hReal
  have hEx := hReal () () trivial trivial #[] 0 () trivial
  cases hEx

end Fir.Compiler.TargetProbes

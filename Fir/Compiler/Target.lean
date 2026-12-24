import Fir.LeanIR.Arch
import Fir.LeanIR.Phase

/-!
# Backend-independent compiler correctness interfaces (`wasm32`, `arm64`, `x86_64`)

Defines the CompCert/CakeML-grounded behavioral semantics, heterogeneous
transitive refinement relation, evidenced resource exhaustion, and multi-export
backend interfaces shared across FIR's 32-bit WebAssembly backend (`arch = .bits32`,
Talos) and future 64-bit native ISA backends (`arch = .bits64`, `arm64` / `x86_64`).

Design invariants (hardened against Fable's `Probe.lean`, Astra's review, and the
Agy CompCert/CakeML & multi-target audits):
1. CompCert 5-outcome behaviors (`terminates`, `definedFail`, `silentDiverges`,
   `reacts` stream, `goesWrong` with visible prefix) plus a separate, typed,
   evidence-carrying `exhausted` outcome.
2. Heterogeneous `Behavior.Refines` parameterized by `EventRel`, `ResultRel`,
   and `ValidCut`, with proved reflexivity (`Refines.refl`) and full heterogeneous
   transitivity (`Refines.trans`, including two successive exhaustion cuts and
   `goesWrong` prefixes).
3. `ArtifactRefines` enforces target totality (no stuck/empty `TargetBehaves`),
   non-vacuous start existence, and universal refinement over ALL related starts.
4. CakeML-style deterministic oracle lifting (`artifactRefines_of_forward_oracle`)
   avoids unsatisfiable cross-branch constraints under non-deterministic hosts.
5. Multi-export `TargetBackend` supports both single-entry Wasm compilation and
   multi-symbol native object images (`arm64` / `x86_64`).
-/

namespace Fir.Compiler

open Lean
open Fir.LeanIR

/-- Relational composition of two heterogeneous relations. -/
def RelComp {α β γ : Type} (R₁₂ : α → β → Prop) (R₂₃ : β → γ → Prop) (a : α) (c : γ) : Prop :=
  ∃ b, R₁₂ a b ∧ R₂₃ b c

/-- Exact elementwise trace relation. -/
def TraceRel {E₁ E₂ : Type} (EventRel : E₁ → E₂ → Prop) (t₁ : Array E₁) (t₂ : Array E₂) : Prop :=
  t₁.size = t₂.size ∧ ∀ (i : Nat) (h₁ : i < t₁.size) (h₂ : i < t₂.size), EventRel t₁[i] t₂[i]

/-- Prefix trace relation: `t₁` relates elementwise to the leading prefix of `t₂`. -/
def TracePrefixRel {E₁ E₂ : Type} (EventRel : E₁ → E₂ → Prop)
    (t₁ : Array E₁) (t₂ : Array E₂) : Prop :=
  t₁.size ≤ t₂.size ∧ ∀ (i : Nat) (h₁ : i < t₁.size) (h₂ : i < t₂.size), EventRel t₁[i] t₂[i]

/-- Exact pointwise relation between two infinite reactive event streams. -/
def StreamRel {E₁ E₂ : Type} (EventRel : E₁ → E₂ → Prop) (s₁ : Nat → E₁) (s₂ : Nat → E₂) : Prop :=
  ∀ i, EventRel (s₁ i) (s₂ i)

/-- Prefix relation between a finite trace `t₁` and an infinite reactive stream `s₂`. -/
def StreamPrefixRel {E₁ E₂ : Type} (EventRel : E₁ → E₂ → Prop)
    (t₁ : Array E₁) (s₂ : Nat → E₂) : Prop :=
  ∀ (i : Nat) (h : i < t₁.size), EventRel t₁[i] (s₂ i)

theorem TraceRel.refl {E : Type} (t : Array E) : TraceRel Eq t t :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem TraceRel.toPrefix {E₁ E₂ : Type} {EventRel : E₁ → E₂ → Prop}
    {t₁ : Array E₁} {t₂ : Array E₂} (h : TraceRel EventRel t₁ t₂) :
    TracePrefixRel EventRel t₁ t₂ :=
  ⟨Nat.le_of_eq h.1, h.2⟩

theorem TraceRel.trans {E₁ E₂ E₃ : Type} {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {t₁ : Array E₁} {t₂ : Array E₂} {t₃ : Array E₃}
    (h₁ : TraceRel R₁₂ t₁ t₂) (h₂ : TraceRel R₂₃ t₂ t₃) :
    TraceRel (RelComp R₁₂ R₂₃) t₁ t₃ :=
  ⟨h₁.1.trans h₂.1, fun i hi₁ hi₃ =>
    have hi₂ : i < t₂.size := h₁.1 ▸ hi₁
    ⟨t₂[i], h₁.2 i hi₁ hi₂, h₂.2 i hi₂ hi₃⟩⟩

theorem TracePrefixRel.size_le {E₁ E₂ : Type} {EventRel : E₁ → E₂ → Prop}
    {t₁ : Array E₁} {t₂ : Array E₂} (h : TracePrefixRel EventRel t₁ t₂) :
    t₁.size ≤ t₂.size :=
  h.1

theorem TracePrefixRel.eq_of_size_eq {E₁ E₂ : Type} {EventRel : E₁ → E₂ → Prop}
    {t₁ : Array E₁} {t₂ : Array E₂} (h : TracePrefixRel EventRel t₁ t₂)
    (hSize : t₁.size = t₂.size) :
    TraceRel EventRel t₁ t₂ :=
  ⟨hSize, h.2⟩

theorem TracePrefixRel.trans {E₁ E₂ E₃ : Type} {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {t₁ : Array E₁} {t₂ : Array E₂} {t₃ : Array E₃}
    (h₁ : TracePrefixRel R₁₂ t₁ t₂) (h₂ : TracePrefixRel R₂₃ t₂ t₃) :
    TracePrefixRel (RelComp R₁₂ R₂₃) t₁ t₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun i hi₁ hi₃ =>
    have hi₂ : i < t₂.size := Nat.lt_of_lt_of_le hi₁ h₁.1
    ⟨t₂[i], h₁.2 i hi₁ hi₂, h₂.2 i hi₂ hi₃⟩⟩

theorem TracePrefixRel.trans_stream {E₁ E₂ E₃ : Type} {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {t₁ : Array E₁} {t₂ : Array E₂} {s₃ : Nat → E₃}
    (h₁ : TracePrefixRel R₁₂ t₁ t₂) (h₂ : StreamPrefixRel R₂₃ t₂ s₃) :
    StreamPrefixRel (RelComp R₁₂ R₂₃) t₁ s₃ := fun i hi₁ =>
  have hi₂ : i < t₂.size := Nat.lt_of_lt_of_le hi₁ h₁.1
  ⟨t₂[i], h₁.2 i hi₁ hi₂, h₂ i hi₂⟩

theorem StreamPrefixRel.trans_stream {E₁ E₂ E₃ : Type} {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {t₁ : Array E₁} {s₂ : Nat → E₂} {s₃ : Nat → E₃}
    (h₁ : StreamPrefixRel R₁₂ t₁ s₂) (h₂ : StreamRel R₂₃ s₂ s₃) :
    StreamPrefixRel (RelComp R₁₂ R₂₃) t₁ s₃ :=
  fun i hi => ⟨s₂ i, h₁ i hi, h₂ i⟩

theorem StreamRel.trans {E₁ E₂ E₃ : Type} {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {s₁ : Nat → E₁} {s₂ : Nat → E₂} {s₃ : Nat → E₃}
    (h₁ : StreamRel R₁₂ s₁ s₂) (h₂ : StreamRel R₂₃ s₂ s₃) :
    StreamRel (RelComp R₁₂ R₂₃) s₁ s₃ :=
  fun i => ⟨s₂ i, h₁ i, h₂ i⟩

/-- Operational observable failure categories (excluding machine resource exhaustion,
which is modeled separately by `Behavior.exhausted` with concrete evidence). -/
inductive DefinedFailure where
  | panic (message : String)
  | externalRefusal (name : Name) (message : String)
  deriving DecidableEq, BEq, Repr

/-- Machine resource categories for evidenced target exhaustion.
Notice 32-bit RC overflow is absent under Lean's sticky-RC profile (`ObjectLayoutLimits.leanC`). -/
inductive ResourceKind where
  | heapMemory
  | callStack
  | tableOrCode
  | other (detail : String)
  deriving DecidableEq, BEq, Repr

/-- Concrete evidence of a reached target capacity limit at a specific step.
Prevents an arbitrary compiler from claiming OOM without failing a real limit check. -/
structure ExhaustionWitness where
  kind : ResourceKind
  operation : String
  stepIndex : Nat
  requested : Nat
  available : Nat
  exceeded : available < requested
  deriving Repr

/-- Target-independent observable program behaviors (CompCert 5-outcome split +
separate typed evidenced exhaustion):
- `terminates`: normal return with visible event prefix, final world, and result.
- `definedFail`: defined failure (panic or external refusal) with visible prefix & world.
- `silentDiverges`: infinite silent execution after exact finite visible prefix & world.
- `reacts`: infinite reactive execution producing an infinite event stream.
- `goesWrong`: undefined source behavior retaining the exact visible prefix up to UB.
- `exhausted`: target-only evidenced resource exhaustion at a reached failing cut.
  Source semantics without artificial OOM instantiates `Exhaust := Empty`. -/
inductive Behavior (Event Result Exhaust : Type) where
  | terminates (trace : Array Event) (world : Nat) (result : Result)
  | definedFail (trace : Array Event) (world : Nat) (failure : DefinedFailure)
  | silentDiverges (trace : Array Event) (world : Nat)
  | reacts (stream : Nat → Event)
  | goesWrong (trace : Array Event)
  | exhausted (trace : Array Event) (world : Nat) (evidence : Exhaust)

namespace Behavior

/-- Safe behaviors exclude undefined behavior (`goesWrong`). -/
def isSafe {E R X : Type} : Behavior E R X → Prop
  | .goesWrong _ => False
  | _ => True

/-- Extract the finite visible trace of a non-reactive behavior, or `none` for `reacts`. -/
def finiteTrace? {E R X : Type} : Behavior E R X → Option (Array E)
  | .terminates t _ _ => some t
  | .definedFail t _ _ => some t
  | .silentDiverges t _ => some t
  | .goesWrong t => some t
  | .exhausted t _ _ => some t
  | .reacts _ => none

/-- Source prefix matching when the source goes wrong at `sTrace`:
the target must produce the exact same visible prefix `sTrace` before deviating
(CompCert `behavior_improves`), OR suffer valid exhaustion on a prefix of `sTrace`. -/
def MatchesWrongPrefix {E₁ E₂ R₁ X₁ : Type} (EventRel : E₁ → E₂ → Prop)
    (ValidCut : Array E₁ → Nat → X₁ → Prop)
    (target : Behavior E₁ R₁ X₁) (sTrace : Array E₂) : Prop :=
  match target with
  | .terminates tTrace _ _
  | .definedFail tTrace _ _
  | .silentDiverges tTrace _
  | .goesWrong tTrace =>
      TracePrefixRel (fun s e => EventRel e s) sTrace tTrace
  | .reacts tStream =>
      StreamPrefixRel (fun s e => EventRel e s) sTrace tStream
  | .exhausted tTrace tWorld tEv =>
      ValidCut tTrace tWorld tEv ∧
        (TracePrefixRel EventRel tTrace sTrace ∨
          TracePrefixRel (fun s e => EventRel e s) sTrace tTrace)

/-- Heterogeneous CompCert/CakeML behavioral refinement:
- `terminates`, `definedFail`, `silentDiverges` require exact trace, world, and result/failure match.
- `reacts` requires exact pointwise stream match (silent loops CANNOT refine reactive streams!).
- `goesWrong sTrace` requires the target to preserve the visible prefix `sTrace` up to UB
  (late source UB CANNOT excuse wrong earlier effects!).
- `exhausted tTrace tWorld tEv` requires concrete `ValidCut tTrace tWorld tEv` evidence,
  prefix agreement with the source trace/stream, and exact world equality whenever the cut
  reaches the full source trace (intermediate worlds are tracked per event in `EventRel`). -/
def Refines {E₁ E₂ R₁ R₂ X₁ X₂ : Type}
    (EventRel : E₁ → E₂ → Prop)
    (ResultRel : R₁ → R₂ → Prop)
    (ValidCut : Array E₁ → Nat → X₁ → Prop)
    (target : Behavior E₁ R₁ X₁) (source : Behavior E₂ R₂ X₂) : Prop :=
  match target, source with
  | _, .goesWrong sTrace =>
      MatchesWrongPrefix EventRel ValidCut target sTrace
  | .terminates tTrace tWorld tRes, .terminates sTrace sWorld sRes =>
      TraceRel EventRel tTrace sTrace ∧ tWorld = sWorld ∧ ResultRel tRes sRes
  | .definedFail tTrace tWorld tFail, .definedFail sTrace sWorld sFail =>
      TraceRel EventRel tTrace sTrace ∧ tWorld = sWorld ∧ tFail = sFail
  | .silentDiverges tTrace tWorld, .silentDiverges sTrace sWorld =>
      TraceRel EventRel tTrace sTrace ∧ tWorld = sWorld
  | .reacts tStream, .reacts sStream =>
      StreamRel EventRel tStream sStream
  | .exhausted tTrace tWorld tEv, .terminates sTrace sWorld _ =>
      ValidCut tTrace tWorld tEv ∧ TracePrefixRel EventRel tTrace sTrace ∧
        (tTrace.size = sTrace.size → tWorld = sWorld)
  | .exhausted tTrace tWorld tEv, .definedFail sTrace sWorld _ =>
      ValidCut tTrace tWorld tEv ∧ TracePrefixRel EventRel tTrace sTrace ∧
        (tTrace.size = sTrace.size → tWorld = sWorld)
  | .exhausted tTrace tWorld tEv, .silentDiverges sTrace sWorld =>
      ValidCut tTrace tWorld tEv ∧ TracePrefixRel EventRel tTrace sTrace ∧
        (tTrace.size = sTrace.size → tWorld = sWorld)
  | .exhausted tTrace tWorld tEv, .reacts sStream =>
      ValidCut tTrace tWorld tEv ∧ StreamPrefixRel EventRel tTrace sStream
  | .exhausted tTrace tWorld tEv, .exhausted sTrace sWorld _ =>
      ValidCut tTrace tWorld tEv ∧ TracePrefixRel EventRel tTrace sTrace ∧
        (tTrace.size = sTrace.size → tWorld = sWorld)
  | _, _ => False

theorem Refines.refl {E R X : Type} {ValidCut : Array E → Nat → X → Prop}
    (b : Behavior E R X)
    (hCut : ∀ t w e, b = .exhausted t w e → ValidCut t w e) :
    Refines Eq Eq ValidCut b b := by
  cases b with
  | terminates t w r => exact ⟨TraceRel.refl t, rfl, rfl⟩
  | definedFail t w f => exact ⟨TraceRel.refl t, rfl, rfl⟩
  | silentDiverges t w => exact ⟨TraceRel.refl t, rfl⟩
  | reacts s => intro i; rfl
  | goesWrong t => exact (TraceRel.refl t).toPrefix
  | exhausted t w e => exact ⟨hCut t w e rfl, (TraceRel.refl t).toPrefix, fun _ => rfl⟩

/-- Helper: if `t₁` is a prefix of `t₂` (via `R₁₂`) and `t₃` is a prefix of `t₂`
(via `R₂₃` reversed), then by length comparison either `t₁` relates to a prefix
of `t₃` or `t₃` relates to a prefix of `t₁`. -/
private theorem prefix_vs_wrong_dichotomy {E₁ E₂ E₃ : Type}
    {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {t₁ : Array E₁} {t₂ : Array E₂} {t₃ : Array E₃}
    (h₁ : TracePrefixRel R₁₂ t₁ t₂)
    (h₃ : TracePrefixRel (fun s e => R₂₃ e s) t₃ t₂) :
    TracePrefixRel (RelComp R₁₂ R₂₃) t₁ t₃ ∨
      TracePrefixRel (fun s e => RelComp R₁₂ R₂₃ e s) t₃ t₁ := by
  by_cases hLe : t₁.size ≤ t₃.size
  · left
    refine ⟨hLe, fun i hi₁ hi₃ => ?_⟩
    have hi₂ : i < t₂.size := Nat.lt_of_lt_of_le hi₁ h₁.1
    exact ⟨t₂[i], h₁.2 i hi₁ hi₂, h₃.2 i hi₃ hi₂⟩
  · right
    refine ⟨by omega, fun i hi₃ hi₁ => ?_⟩
    have hi₂ : i < t₂.size := Nat.lt_of_lt_of_le hi₃ h₃.1
    exact ⟨t₂[i], h₁.2 i hi₁ hi₂, h₃.2 i hi₃ hi₂⟩

private theorem wrong_prefix_trans_trace {E₁ E₂ E₃ : Type}
    {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {t₁ : Array E₁} {t₂ : Array E₂} {t₃ : Array E₃}
    (h₁ : TracePrefixRel (fun e₂ e₁ => R₁₂ e₁ e₂) t₂ t₁)
    (h₂ : TracePrefixRel (fun e₃ e₂ => R₂₃ e₂ e₃) t₃ t₂) :
    TracePrefixRel (fun e₃ e₁ => RelComp R₁₂ R₂₃ e₁ e₃) t₃ t₁ :=
  ⟨Nat.le_trans h₂.1 h₁.1, fun i hi₃ hi₁ =>
    have hi₂ : i < t₂.size := Nat.lt_of_lt_of_le hi₃ h₂.1
    ⟨t₂[i], h₁.2 i hi₂ hi₁, h₂.2 i hi₃ hi₂⟩⟩

private theorem wrong_prefix_trans_stream {E₁ E₂ E₃ : Type}
    {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {s₁ : Nat → E₁} {t₂ : Array E₂} {t₃ : Array E₃}
    (h₁ : StreamPrefixRel (fun e₂ e₁ => R₁₂ e₁ e₂) t₂ s₁)
    (h₂ : TracePrefixRel (fun e₃ e₂ => R₂₃ e₂ e₃) t₃ t₂) :
    StreamPrefixRel (fun e₃ e₁ => RelComp R₁₂ R₂₃ e₁ e₃) t₃ s₁ := fun i hi₃ =>
  have hi₂ : i < t₂.size := Nat.lt_of_lt_of_le hi₃ h₂.1
  ⟨t₂[i], h₁ i hi₂, h₂.2 i hi₃ hi₂⟩

private theorem traceRel_flip {E₁ E₂ : Type} {R : E₁ → E₂ → Prop}
    {t₁ : Array E₁} {t₂ : Array E₂} (h : TraceRel R t₁ t₂) :
    TracePrefixRel (fun e₂ e₁ => R e₁ e₂) t₂ t₁ :=
  ⟨Nat.le_of_eq h.1.symm, fun i hi₂ hi₁ => h.2 i hi₁ hi₂⟩

private theorem streamRel_wrong_prefix {E₁ E₂ E₃ : Type}
    {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {s₁ : Nat → E₁} {s₂ : Nat → E₂} {t₃ : Array E₃}
    (h₁ : StreamRel R₁₂ s₁ s₂)
    (h₂ : StreamPrefixRel (fun e₃ e₂ => R₂₃ e₂ e₃) t₃ s₂) :
    StreamPrefixRel (fun e₃ e₁ => RelComp R₁₂ R₂₃ e₁ e₃) t₃ s₁ :=
  fun i hi => ⟨s₂ i, h₁ i, h₂ i hi⟩

/-- Full heterogeneous transitivity of `Behavior.Refines` across ALL 6×6×6
behavior combinations (including two successive exhaustion cuts and `goesWrong`
prefixes). Proved directly here as a permanent meta-check against non-compositional
refinement definitions. -/
theorem Refines.trans
    {E₁ E₂ E₃ R₁ R₂ R₃ X₁ X₂ X₃ : Type}
    {R₁₂ : E₁ → E₂ → Prop} {R₂₃ : E₂ → E₃ → Prop}
    {Res₁₂ : R₁ → R₂ → Prop} {Res₂₃ : R₂ → R₃ → Prop}
    {ValidCut₁ : Array E₁ → Nat → X₁ → Prop}
    {ValidCut₂ : Array E₂ → Nat → X₂ → Prop}
    {a : Behavior E₁ R₁ X₁} {b : Behavior E₂ R₂ X₂} {c : Behavior E₃ R₃ X₃}
    (hab : Refines R₁₂ Res₁₂ ValidCut₁ a b)
    (hbc : Refines R₂₃ Res₂₃ ValidCut₂ b c) :
    Refines (RelComp R₁₂ R₂₃) (RelComp Res₁₂ Res₂₃) ValidCut₁ a c := by
  cases c with
  | goesWrong sTrace =>
      cases b with
      | terminates t₂ _ _ =>
          cases a with
          | terminates t₁ _ _ =>
              exact wrong_prefix_trans_trace (traceRel_flip hab.1) hbc
          | exhausted t₁ w₁ e₁ =>
              exact ⟨hab.1, prefix_vs_wrong_dichotomy hab.2.1 hbc⟩
          | _ => exact False.elim hab
      | definedFail t₂ _ _ =>
          cases a with
          | definedFail t₁ _ _ =>
              exact wrong_prefix_trans_trace (traceRel_flip hab.1) hbc
          | exhausted t₁ w₁ e₁ =>
              exact ⟨hab.1, prefix_vs_wrong_dichotomy hab.2.1 hbc⟩
          | _ => exact False.elim hab
      | silentDiverges t₂ _ =>
          cases a with
          | silentDiverges t₁ _ =>
              exact wrong_prefix_trans_trace (traceRel_flip hab.1) hbc
          | exhausted t₁ w₁ e₁ =>
              exact ⟨hab.1, prefix_vs_wrong_dichotomy hab.2.1 hbc⟩
          | _ => exact False.elim hab
      | reacts s₂ =>
          cases a with
          | reacts s₁ =>
              exact streamRel_wrong_prefix hab hbc
          | exhausted t₁ w₁ e₁ =>
              refine ⟨hab.1, ?_⟩
              by_cases hLe : t₁.size ≤ sTrace.size
              · left
                exact ⟨hLe, fun i hi₁ hi₃ => ⟨s₂ i, hab.2 i hi₁, hbc i hi₃⟩⟩
              · right
                exact ⟨by omega, fun i hi₃ hi₁ => ⟨s₂ i, hab.2 i hi₁, hbc i hi₃⟩⟩
          | _ => exact False.elim hab
      | goesWrong t₂ =>
          cases a with
          | terminates t₁ _ _ | definedFail t₁ _ _ | silentDiverges t₁ _ | goesWrong t₁ =>
              exact wrong_prefix_trans_trace hab hbc
          | reacts s₁ =>
              exact wrong_prefix_trans_stream hab hbc
          | exhausted t₁ w₁ e₁ =>
              rcases hab.2 with hPre | hWrong
              · exact ⟨hab.1, prefix_vs_wrong_dichotomy hPre hbc⟩
              · exact ⟨hab.1, Or.inr (wrong_prefix_trans_trace hWrong hbc)⟩
      | exhausted t₂ w₂ e₂ =>
          cases a with
          | exhausted t₁ w₁ e₁ =>
              rcases hbc.2 with hPre₂ | hWrong₂
              · exact ⟨hab.1, Or.inl (TracePrefixRel.trans hab.2.1 hPre₂)⟩
              · exact ⟨hab.1, prefix_vs_wrong_dichotomy hab.2.1 hWrong₂⟩
          | _ => exact False.elim hab
  | terminates t₃ w₃ r₃ =>
      cases b with
      | terminates t₂ w₂ r₂ =>
          cases a with
          | terminates t₁ w₁ r₁ =>
              exact ⟨TraceRel.trans hab.1 hbc.1, hab.2.1.trans hbc.2.1, ⟨r₂, hab.2.2, hbc.2.2⟩⟩
          | exhausted t₁ w₁ e₁ =>
              refine ⟨hab.1, TracePrefixRel.trans hab.2.1 hbc.1.toPrefix, fun hSize => ?_⟩
              have hLen₂ : t₂.size = t₃.size := hbc.1.1
              exact (hab.2.2 (hSize.trans hLen₂.symm)).trans hbc.2.1
          | _ => exact False.elim hab
      | exhausted t₂ w₂ e₂ =>
          cases a with
          | exhausted t₁ w₁ e₁ =>
              refine ⟨hab.1, TracePrefixRel.trans hab.2.1 hbc.2.1, fun hSize => ?_⟩
              have hLe₁ : t₁.size ≤ t₂.size := hab.2.1.size_le
              have hLe₂ : t₂.size ≤ t₃.size := hbc.2.1.size_le
              exact (hab.2.2 (by omega)).trans (hbc.2.2 (by omega))
          | _ => exact False.elim hab
      | _ => exact False.elim hbc
  | definedFail t₃ w₃ f₃ =>
      cases b with
      | definedFail t₂ w₂ f₂ =>
          cases a with
          | definedFail t₁ w₁ f₁ =>
              exact ⟨TraceRel.trans hab.1 hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩
          | exhausted t₁ w₁ e₁ =>
              refine ⟨hab.1, TracePrefixRel.trans hab.2.1 hbc.1.toPrefix, fun hSize => ?_⟩
              have hLen₂ : t₂.size = t₃.size := hbc.1.1
              exact (hab.2.2 (hSize.trans hLen₂.symm)).trans hbc.2.1
          | _ => exact False.elim hab
      | exhausted t₂ w₂ e₂ =>
          cases a with
          | exhausted t₁ w₁ e₁ =>
              refine ⟨hab.1, TracePrefixRel.trans hab.2.1 hbc.2.1, fun hSize => ?_⟩
              have hLe₁ : t₁.size ≤ t₂.size := hab.2.1.size_le
              have hLe₂ : t₂.size ≤ t₃.size := hbc.2.1.size_le
              exact (hab.2.2 (by omega)).trans (hbc.2.2 (by omega))
          | _ => exact False.elim hab
      | _ => exact False.elim hbc
  | silentDiverges t₃ w₃ =>
      cases b with
      | silentDiverges t₂ w₂ =>
          cases a with
          | silentDiverges t₁ w₁ =>
              exact ⟨TraceRel.trans hab.1 hbc.1, hab.2.trans hbc.2⟩
          | exhausted t₁ w₁ e₁ =>
              refine ⟨hab.1, TracePrefixRel.trans hab.2.1 hbc.1.toPrefix, fun hSize => ?_⟩
              have hLen₂ : t₂.size = t₃.size := hbc.1.1
              exact (hab.2.2 (hSize.trans hLen₂.symm)).trans hbc.2
          | _ => exact False.elim hab
      | exhausted t₂ w₂ e₂ =>
          cases a with
          | exhausted t₁ w₁ e₁ =>
              refine ⟨hab.1, TracePrefixRel.trans hab.2.1 hbc.2.1, fun hSize => ?_⟩
              have hLe₁ : t₁.size ≤ t₂.size := hab.2.1.size_le
              have hLe₂ : t₂.size ≤ t₃.size := hbc.2.1.size_le
              exact (hab.2.2 (by omega)).trans (hbc.2.2 (by omega))
          | _ => exact False.elim hab
      | _ => exact False.elim hbc
  | reacts s₃ =>
      cases b with
      | reacts s₂ =>
          cases a with
          | reacts s₁ => exact StreamRel.trans hab hbc
          | exhausted t₁ w₁ e₁ => exact ⟨hab.1, StreamPrefixRel.trans_stream hab.2 hbc⟩
          | _ => exact False.elim hab
      | exhausted t₂ w₂ e₂ =>
          cases a with
          | exhausted t₁ w₁ e₁ => exact ⟨hab.1, TracePrefixRel.trans_stream hab.2.1 hbc.2⟩
          | _ => exact False.elim hab
      | _ => exact False.elim hbc
  | exhausted t₃ w₃ e₃ =>
      cases b with
      | exhausted t₂ w₂ e₂ =>
          cases a with
          | exhausted t₁ w₁ e₁ =>
              refine ⟨hab.1, TracePrefixRel.trans hab.2.1 hbc.2.1, fun hSize => ?_⟩
              have hLe₁ : t₁.size ≤ t₂.size := hab.2.1.size_le
              have hLe₂ : t₂.size ≤ t₃.size := hbc.2.1.size_le
              exact (hab.2.2 (by omega)).trans (hbc.2.2 (by omega))
          | _ => exact False.elim hab
      | _ => exact False.elim hbc

end Behavior

/-- Abstract multi-export target backend parameterized by `arch : WordSize`.
Supports both single-entry Wasm32 compilation (`compileSingle`) and multi-symbol
native object compilation (`arm64` / `x86_64`). -/
structure TargetBackend (arch : WordSize) where
  Artifact : Type
  Export : Type
  EntryAbi : Type
  CompileError : Type
  compile : ImpureProgram → Array Name → Except CompileError Artifact
  lookupExport : Artifact → Name → Option (Export × EntryAbi)
  Supported : ImpureProgram → Array Name → Prop
  tooLarge : CompileError → Prop := fun _ => False

/-- A fixed compiled output returned by `backend.compile` and resolved for `entry`,
pinning the artifact, export symbol, and ABI prior to any entry invocation. -/
structure CompiledArtifact {arch : WordSize} (backend : TargetBackend arch)
    (program : ImpureProgram) (entries : Array Name) (entry : Name) where
  artifact : backend.Artifact
  exportSymbol : backend.Export
  abi : backend.EntryAbi
  compiled : backend.compile program entries = .ok artifact
  exported : backend.lookupExport artifact entry = some (exportSymbol, abi)

/-- Whole-program backward behavioral refinement for a fixed compiled artifact,
hardened against all `Probe.lean` / `Probe2.lean` / review counterexamples:
1. `startExists`: every legal input has at least one related target start (non-vacuous).
2. `targetTotal`: every related target start produces at least one maximal behavior
   (stuck/unexpected traps are target `.goesWrong`, defeating empty `TargetBehaves`).
3. `allRelatedRefine`: EVERY related target start (not merely one existentially
   chosen start) refines some source behavior using heterogeneous `EventRel` /
   `ResultRel` and run-indexed `ValidCut targetInit` — including `goesWrong`
   prefix preservation (no `isSafe` shortcut that excuses dropped early events). -/
structure ArtifactRefines {arch : WordSize} {backend : TargetBackend arch}
    {E₁ E₂ R₁ R₂ X₁ X₂ SourceInput TargetInit : Type}
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact backend program entries entry)
    (EventRel : E₁ → E₂ → Prop)
    (ResultRel : R₁ → R₂ → Prop)
    (ValidCut : TargetInit → Array E₁ → Nat → X₁ → Prop)
    (LegalInput : backend.EntryAbi → SourceInput → Prop)
    (RelatedStart : CompiledArtifact backend program entries entry → SourceInput → TargetInit → Prop)
    (SourceBehaves : SourceInput → Behavior E₂ R₂ X₂ → Prop)
    (TargetBehaves : backend.Artifact → backend.Export → TargetInit → Behavior E₁ R₁ X₁ → Prop) : Prop where
  startExists :
    ∀ sourceInput, LegalInput art.abi sourceInput →
      ∃ targetInit, RelatedStart art sourceInput targetInit
  targetTotal :
    ∀ sourceInput targetInit,
      LegalInput art.abi sourceInput →
      RelatedStart art sourceInput targetInit →
      ∃ tBeh, TargetBehaves art.artifact art.exportSymbol targetInit tBeh
  allRelatedRefine :
    ∀ sourceInput targetInit,
      LegalInput art.abi sourceInput →
      RelatedStart art sourceInput targetInit →
      ∀ tBeh, TargetBehaves art.artifact art.exportSymbol targetInit tBeh →
        ∃ sBeh, SourceBehaves sourceInput sBeh ∧
          Behavior.Refines EventRel ResultRel (ValidCut targetInit) tBeh sBeh

/-- Non-exhaustion corollary scoped to legal inputs and their related target starts:
when a source execution's metered resource demand fits within a related target
start's headroom, the target cannot terminate in `.exhausted`.
Paired with `ArtifactRefines` (and a concrete non-vacuous `FitsHeadroom`), this
defeats trivial always-OOM compilers. -/
def NoExhaustionWithinHeadroom
    {arch : WordSize} {backend : TargetBackend arch}
    {E₁ R₁ X₁ SourceInput TargetInit : Type}
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact backend program entries entry)
    (LegalInput : backend.EntryAbi → SourceInput → Prop)
    (RelatedStart : CompiledArtifact backend program entries entry → SourceInput → TargetInit → Prop)
    (FitsHeadroom : SourceInput → TargetInit → Prop)
    (TargetBehaves : backend.Artifact → backend.Export → TargetInit → Behavior E₁ R₁ X₁ → Prop) : Prop :=
  ∀ sourceInput targetInit,
    LegalInput art.abi sourceInput →
    RelatedStart art sourceInput targetInit →
    FitsHeadroom sourceInput targetInit →
    ∀ tTrace tWorld tEv,
      ¬ TargetBehaves art.artifact art.exportSymbol targetInit (.exhausted tTrace tWorld tEv)

/-- Cut-honesty condition preventing bogus exhaustion cuts on non-exhausting runs:
for every legal input and related target start, every `(tTrace, tWorld, tEv)`
satisfying `ValidCut targetInit` must be an actual `.exhausted` behavior exhibited
by `TargetBehaves art.artifact art.exportSymbol targetInit`. -/
def ValidCutIsReal
    {arch : WordSize} {backend : TargetBackend arch}
    {E₁ R₁ X₁ SourceInput TargetInit : Type}
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact backend program entries entry)
    (ValidCut : TargetInit → Array E₁ → Nat → X₁ → Prop)
    (LegalInput : backend.EntryAbi → SourceInput → Prop)
    (RelatedStart : CompiledArtifact backend program entries entry → SourceInput → TargetInit → Prop)
    (TargetBehaves : backend.Artifact → backend.Export → TargetInit → Behavior E₁ R₁ X₁ → Prop) : Prop :=
  ∀ sourceInput targetInit,
    LegalInput art.abi sourceInput →
    RelatedStart art sourceInput targetInit →
    ∀ tTrace tWorld tEv,
      ValidCut targetInit tTrace tWorld tEv →
      TargetBehaves art.artifact art.exportSymbol targetInit (.exhausted tTrace tWorld tEv)

/-- Combining `ValidCutIsReal` with `NoExhaustionWithinHeadroom` forbids any
valid exhaustion cut from existing when a run fits target headroom. -/
theorem ValidCutIsReal.noCutWithinHeadroom
    {arch : WordSize} {backend : TargetBackend arch}
    {E₁ R₁ X₁ SourceInput TargetInit : Type}
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    {art : CompiledArtifact backend program entries entry}
    {ValidCut : TargetInit → Array E₁ → Nat → X₁ → Prop}
    {LegalInput : backend.EntryAbi → SourceInput → Prop}
    {RelatedStart : CompiledArtifact backend program entries entry → SourceInput → TargetInit → Prop}
    {FitsHeadroom : SourceInput → TargetInit → Prop}
    {TargetBehaves : backend.Artifact → backend.Export → TargetInit → Behavior E₁ R₁ X₁ → Prop}
    (hReal : ValidCutIsReal art ValidCut LegalInput RelatedStart TargetBehaves)
    (hNoEx : NoExhaustionWithinHeadroom art LegalInput RelatedStart FitsHeadroom TargetBehaves) :
    ∀ sourceInput targetInit,
      LegalInput art.abi sourceInput →
      RelatedStart art sourceInput targetInit →
      FitsHeadroom sourceInput targetInit →
      ∀ tTrace tWorld tEv, ¬ ValidCut targetInit tTrace tWorld tEv :=
  fun s t hL hR hF tr w ev hCut =>
    hNoEx s t hL hR hF tr w ev (hReal s t hL hR tr w ev hCut)

/-- Composed start relation threading a legal intermediate input between an
upstream layer (`RelatedTopMid`) and a downstream `ArtifactRefines` layer
(`RelatedMidTgt`). -/
def RelatedStartComp {arch : WordSize} {backend : TargetBackend arch}
    {TopInput MidInput TargetInit : Type}
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    (LegalMid : backend.EntryAbi → MidInput → Prop)
    (RelatedTopMid : TopInput → MidInput → Prop)
    (RelatedMidTgt : CompiledArtifact backend program entries entry → MidInput → TargetInit → Prop)
    (art : CompiledArtifact backend program entries entry)
    (topInput : TopInput) (targetInit : TargetInit) : Prop :=
  ∃ midInput,
    RelatedTopMid topInput midInput ∧
    LegalMid art.abi midInput ∧
    RelatedMidTgt art midInput targetInit

/-- Heterogeneous layer composition for `ArtifactRefines` (for example composing
upstream FRO `Lean → Final Impure LCNF` with FIR `Final Impure LCNF → Wasm32`):
directly combines `Behavior.Refines.trans` with intermediate legality and start
existence while keeping `TargetBehaves` syntactically bound to `art`. -/
theorem ArtifactRefines.trans
    {arch : WordSize} {backend : TargetBackend arch}
    {E₁ E₂ E₃ R₁ R₂ R₃ X₁ X₂ X₃ TopInput MidInput TargetInit : Type}
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    {art : CompiledArtifact backend program entries entry}
    {EventRel₁₂ : E₁ → E₂ → Prop} {EventRel₂₃ : E₂ → E₃ → Prop}
    {ResultRel₁₂ : R₁ → R₂ → Prop} {ResultRel₂₃ : R₂ → R₃ → Prop}
    {ValidCut₁ : TargetInit → Array E₁ → Nat → X₁ → Prop}
    {ValidCut₂ : MidInput → Array E₂ → Nat → X₂ → Prop}
    {LegalTop : backend.EntryAbi → TopInput → Prop}
    {LegalMid : backend.EntryAbi → MidInput → Prop}
    {RelatedTopMid : TopInput → MidInput → Prop}
    {RelatedMidTgt : CompiledArtifact backend program entries entry → MidInput → TargetInit → Prop}
    {TopBehaves : TopInput → Behavior E₃ R₃ X₃ → Prop}
    {MidBehaves : MidInput → Behavior E₂ R₂ X₂ → Prop}
    {TargetBehaves : backend.Artifact → backend.Export → TargetInit → Behavior E₁ R₁ X₁ → Prop}
    (hLower : ArtifactRefines art EventRel₁₂ ResultRel₁₂ ValidCut₁
      LegalMid RelatedMidTgt MidBehaves TargetBehaves)
    (hMidExists : ∀ topInput, LegalTop art.abi topInput →
      ∃ midInput, RelatedTopMid topInput midInput ∧ LegalMid art.abi midInput)
    (hUpper : ∀ topInput midInput,
      LegalTop art.abi topInput →
      LegalMid art.abi midInput →
      RelatedTopMid topInput midInput →
      ∀ mBeh, MidBehaves midInput mBeh →
        ∃ sBeh, TopBehaves topInput sBeh ∧
          Behavior.Refines EventRel₂₃ ResultRel₂₃ (ValidCut₂ midInput) mBeh sBeh) :
    ArtifactRefines art
      (RelComp EventRel₁₂ EventRel₂₃) (RelComp ResultRel₁₂ ResultRel₂₃) ValidCut₁
      LegalTop (RelatedStartComp LegalMid RelatedTopMid RelatedMidTgt)
      TopBehaves TargetBehaves where
  startExists := by
    intro topInput hLegalTop
    obtain ⟨midInput, hRelTopMid, hLegalMid⟩ := hMidExists topInput hLegalTop
    obtain ⟨targetInit, hRelMidTgt⟩ := hLower.startExists midInput hLegalMid
    exact ⟨targetInit, midInput, hRelTopMid, hLegalMid, hRelMidTgt⟩
  targetTotal := by
    intro topInput targetInit _ ⟨midInput, _, hLegalMid, hRelMidTgt⟩
    exact hLower.targetTotal midInput targetInit hLegalMid hRelMidTgt
  allRelatedRefine := by
    intro topInput targetInit hLegalTop ⟨midInput, hRelTopMid, hLegalMid, hRelMidTgt⟩ tBeh hTgt
    obtain ⟨mBeh, hMid, hRef₁₂⟩ :=
      hLower.allRelatedRefine midInput targetInit hLegalMid hRelMidTgt tBeh hTgt
    obtain ⟨sBeh, hTop, hRef₂₃⟩ :=
      hUpper topInput midInput hLegalTop hLegalMid hRelTopMid mBeh hMid
    exact ⟨sBeh, hTop, Behavior.Refines.trans hRef₁₂ hRef₂₃⟩

/-- Transport `NoExhaustionWithinHeadroom` across `RelatedStartComp`. -/
theorem NoExhaustionWithinHeadroom.trans
    {arch : WordSize} {backend : TargetBackend arch}
    {E₁ R₁ X₁ TopInput MidInput TargetInit : Type}
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    {art : CompiledArtifact backend program entries entry}
    {LegalTop : backend.EntryAbi → TopInput → Prop}
    {LegalMid : backend.EntryAbi → MidInput → Prop}
    {RelatedTopMid : TopInput → MidInput → Prop}
    {RelatedMidTgt : CompiledArtifact backend program entries entry → MidInput → TargetInit → Prop}
    {FitsTop : TopInput → TargetInit → Prop}
    {FitsMid : MidInput → TargetInit → Prop}
    {TargetBehaves : backend.Artifact → backend.Export → TargetInit → Behavior E₁ R₁ X₁ → Prop}
    (hLower : NoExhaustionWithinHeadroom art LegalMid RelatedMidTgt FitsMid TargetBehaves)
    (hFits : ∀ topInput midInput targetInit,
      LegalTop art.abi topInput →
      LegalMid art.abi midInput →
      RelatedTopMid topInput midInput →
      RelatedMidTgt art midInput targetInit →
      FitsTop topInput targetInit →
      FitsMid midInput targetInit) :
    NoExhaustionWithinHeadroom art LegalTop
      (RelatedStartComp LegalMid RelatedTopMid RelatedMidTgt) FitsTop TargetBehaves := by
  intro topInput targetInit hLegalTop ⟨midInput, hRelTopMid, hLegalMid, hRelMidTgt⟩ hFitsTop
  exact hLower midInput targetInit hLegalMid hRelMidTgt
    (hFits topInput midInput targetInit hLegalTop hLegalMid hRelTopMid hRelMidTgt hFitsTop)

/-- Transport `ValidCutIsReal` across `RelatedStartComp`. -/
theorem ValidCutIsReal.trans
    {arch : WordSize} {backend : TargetBackend arch}
    {E₁ R₁ X₁ TopInput MidInput TargetInit : Type}
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    {art : CompiledArtifact backend program entries entry}
    {ValidCut : TargetInit → Array E₁ → Nat → X₁ → Prop}
    {LegalTop : backend.EntryAbi → TopInput → Prop}
    {LegalMid : backend.EntryAbi → MidInput → Prop}
    {RelatedTopMid : TopInput → MidInput → Prop}
    {RelatedMidTgt : CompiledArtifact backend program entries entry → MidInput → TargetInit → Prop}
    {TargetBehaves : backend.Artifact → backend.Export → TargetInit → Behavior E₁ R₁ X₁ → Prop}
    (hLower : ValidCutIsReal art ValidCut LegalMid RelatedMidTgt TargetBehaves) :
    ValidCutIsReal art ValidCut LegalTop
      (RelatedStartComp LegalMid RelatedTopMid RelatedMidTgt) TargetBehaves := by
  intro _ targetInit _ ⟨midInput, _, hLegalMid, hRelMidTgt⟩ tTrace tWorld tEv hCut
  exact hLower midInput targetInit hLegalMid hRelMidTgt tTrace tWorld tEv hCut

/-- CakeML-style backward refinement from forward simulation under a fixed
deterministic external oracle pair `(srcOracle, tgtOracle)` quantified outside
the theorem. Because both sides run against one deterministic oracle pair,
forward simulation + target determinacy + source totality yields backward
`ArtifactRefines` cleanly without unsatisfiable cross-branch constraints. -/
theorem artifactRefines_of_forward_oracle
    {arch : WordSize} {backend : TargetBackend arch}
    {E₁ E₂ R₁ R₂ X₁ X₂ SourceInput TargetInit SrcOracle TgtOracle : Type}
    {program : ImpureProgram} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact backend program entries entry)
    (EventRel : E₁ → E₂ → Prop)
    (ResultRel : R₁ → R₂ → Prop)
    (ValidCut : TargetInit → Array E₁ → Nat → X₁ → Prop)
    (LegalInput : backend.EntryAbi → SourceInput → Prop)
    (RelatedStart : CompiledArtifact backend program entries entry → SourceInput → TargetInit → Prop)
    (OracleRel : SrcOracle → TgtOracle → Prop)
    (SourceBehaves : SrcOracle → SourceInput → Behavior E₂ R₂ X₂ → Prop)
    (TargetBehaves : TgtOracle → backend.Artifact → backend.Export → TargetInit → Behavior E₁ R₁ X₁ → Prop)
    (srcOracle : SrcOracle) (tgtOracle : TgtOracle)
    (_hOracle : OracleRel srcOracle tgtOracle)
    (hStartExists : ∀ input, LegalInput art.abi input →
      ∃ targetInit, RelatedStart art input targetInit)
    (hSourceTotal : ∀ input, LegalInput art.abi input →
      ∃ sBeh, SourceBehaves srcOracle input sBeh)
    (hTargetTotal : ∀ input targetInit,
      LegalInput art.abi input → RelatedStart art input targetInit →
      ∃ tBeh, TargetBehaves tgtOracle art.artifact art.exportSymbol targetInit tBeh)
    (hTargetDet : ∀ input targetInit tBeh₁ tBeh₂,
      LegalInput art.abi input → RelatedStart art input targetInit →
      TargetBehaves tgtOracle art.artifact art.exportSymbol targetInit tBeh₁ →
      TargetBehaves tgtOracle art.artifact art.exportSymbol targetInit tBeh₂ →
      tBeh₁ = tBeh₂)
    (hForward : ∀ input targetInit sBeh,
      LegalInput art.abi input → RelatedStart art input targetInit →
      SourceBehaves srcOracle input sBeh →
      ∃ tBeh, TargetBehaves tgtOracle art.artifact art.exportSymbol targetInit tBeh ∧
        Behavior.Refines EventRel ResultRel (ValidCut targetInit) tBeh sBeh) :
    ArtifactRefines art EventRel ResultRel ValidCut LegalInput RelatedStart
      (SourceBehaves srcOracle) (TargetBehaves tgtOracle) where
  startExists := hStartExists
  targetTotal := hTargetTotal
  allRelatedRefine := by
    intro input targetInit hLegal hRel tBeh hTarget
    obtain ⟨sBeh, hSource⟩ := hSourceTotal input hLegal
    obtain ⟨tBeh', hTarget', hRef⟩ := hForward input targetInit sBeh hLegal hRel hSource
    have hEq : tBeh = tBeh' := hTargetDet input targetInit tBeh tBeh' hLegal hRel hTarget hTarget'
    exact ⟨sBeh, hSource, hEq ▸ hRef⟩

end Fir.Compiler

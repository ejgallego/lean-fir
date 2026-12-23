import Fir.LeanIR.Arch
import Fir.LeanIR.Phase

/-!
# Backend-independent compiler correctness interfaces (`wasm32`, `arm64`, `x86_64`)

Defines the target-parametric behavioral refinement and compilation interfaces
shared across FIR's 32-bit WebAssembly backend (`arch = .bits32`, Talos) and
future 64-bit native backends (`arch = .bits64`, `arm64` / `x86_64`).

Design invariants (from Phase 1 ADR and review):
1. Pipeline provenance, static typing (`TypedImpureProgram`), backend support,
   and successful compilation (`CompiledArtifact`) are kept distinct.
2. Public behavioral correctness is stated directly for actual returned compiler
   artifacts, fixing one artifact, export, and ABI before any invocation.
3. No upfront future-execution budget is required merely to enter; resource
   exhaustion is handled at the actual failing operation/prefix with
   operation-specific evidence.
4. Excluded undefined source errors (`.goesWrong`) are separated from defined
   observable failures (`.definedFail`), normal returns (`.terminates`), and
   both reactive and silent divergence (`.diverges`).
-/

namespace Fir.Compiler

open Lean
open Fir.LeanIR

/-- Operation-specific failure categories that remain observable on a target
execution (never arbitrary unverified OOM claims). -/
inductive DefinedFailure where
  | panic (message : String)
  | externalRefusal (name : Name) (message : String)
  | resourceExhausted (operation : String)
  deriving DecidableEq, BEq, Repr

/-- Target-independent observable behaviors over a trace event type `Event` and
return observation type `Result`.
- `terminates`: normal return with visible event prefix, final world, and result.
- `definedFail`: defined failure (panic, external refusal, or operation-evidenced
  resource exhaustion) retaining the exact visible event prefix and world.
- `diverges`: infinite execution (covering both reactive infinite streams and
  silent divergence with a finite trace prefix) represented by its prefix family.
- `goesWrong`: undefined source behavior (excluded by safe-source hypotheses). -/
inductive Behavior (Event Result : Type) where
  | terminates (trace : Array Event) (world : Nat) (result : Result)
  | definedFail (trace : Array Event) (world : Nat) (failure : DefinedFailure)
  | diverges (prefixes : Array Event → Prop)
  | goesWrong

namespace Behavior

variable {Event Result : Type}

/-- Safe behaviors are those that do not exhibit undefined source behavior. -/
def isSafe : Behavior Event Result → Prop
  | .goesWrong => False
  | _ => True

/-- Prefix-compatible refinement between a target behavior and a source behavior.
Target may either match the source behavior directly, or suffer an
operation-evidenced resource exhaustion whose visible prefix agrees with a prefix
of the source behavior. -/
def Refines (target source : Behavior Event Result) : Prop :=
  match target, source with
  | _, .goesWrong => True
  | .terminates tTrace tWorld tRes, .terminates sTrace sWorld sRes =>
      tTrace = sTrace ∧ tWorld = sWorld ∧ tRes = sRes
  | .definedFail tTrace tWorld tFail, .definedFail sTrace sWorld sFail =>
      (tTrace = sTrace ∧ tWorld = sWorld ∧ tFail = sFail) ∨
        ((∃ op, tFail = .resourceExhausted op) ∧ ∃ suffix, sTrace.toList = tTrace.toList ++ suffix)
  | .definedFail tTrace _ (.resourceExhausted _), .terminates sTrace _ _ =>
      ∃ suffix, sTrace.toList = tTrace.toList ++ suffix
  | .definedFail tTrace _ (.resourceExhausted _), .diverges sPrefixes =>
      sPrefixes tTrace
  | .diverges tPrefixes, .diverges sPrefixes =>
      ∀ prefixEvents, tPrefixes prefixEvents → sPrefixes prefixEvents
  | _, _ => False

theorem Refines.refl (b : Behavior Event Result) : Refines b b := by
  cases b with
  | terminates _ _ _ => exact ⟨rfl, rfl, rfl⟩
  | definedFail _ _ _ => exact Or.inl ⟨rfl, rfl, rfl⟩
  | diverges _ => intro _ h; exact h
  | goesWrong => trivial

end Behavior

/-- Abstract target backend parameterized by `arch : WordSize`.
Instantiated at `.bits32` for Talos Wasm32 and at `.bits64` for future
`arm64` / `x86_64` formal ISA backends. -/
structure TargetBackend (arch : WordSize) where
  Artifact : Type
  Export : Type
  EntryAbi : Type
  CompileError : Type
  compile : ImpureProgram → Name → Except CompileError (Artifact × Export × EntryAbi)
  Supported : ImpureProgram → Name → Prop

/-- A fixed compiled output returned by `backend.compile`, pinning the artifact,
export symbol, and ABI prior to any entry invocation. -/
structure CompiledArtifact {arch : WordSize} (backend : TargetBackend arch)
    (program : ImpureProgram) (entry : Name) where
  artifact : backend.Artifact
  exportSymbol : backend.Export
  abi : backend.EntryAbi
  compiled : backend.compile program entry = .ok (artifact, exportSymbol, abi)

/-- Whole-program backward behavioral refinement for a fixed compiled artifact:
for every legal entry input with safe source semantics, every target behavior
refines some permitted source behavior. -/
def ArtifactRefines {arch : WordSize} {backend : TargetBackend arch}
    {Event Result SourceInput TargetInit : Type}
    {program : ImpureProgram} {entry : Name}
    (art : CompiledArtifact backend program entry)
    (LegalInput : backend.EntryAbi → SourceInput → Prop)
    (RelatedStart : CompiledArtifact backend program entry → SourceInput → TargetInit → Prop)
    (SourceBehaves : SourceInput → Behavior Event Result → Prop)
    (TargetBehaves : TargetInit → Behavior Event Result → Prop) : Prop :=
  ∀ sourceInput, LegalInput art.abi sourceInput →
    ∃ targetInit, RelatedStart art sourceInput targetInit ∧
      ((∀ sBeh, SourceBehaves sourceInput sBeh → sBeh.isSafe) →
        ∀ tBeh, TargetBehaves targetInit tBeh →
          ∃ sBeh, SourceBehaves sourceInput sBeh ∧ Behavior.Refines tBeh sBeh)

/-- CompCert-style backward refinement from deterministic forward simulation:
if the target is deterministic (modulo behavior equivalence) and every safe
source behavior is matched by a related target behavior, then backward
`ArtifactRefines` follows immediately. -/
theorem artifactRefines_of_forward_deterministic
    {arch : WordSize} {backend : TargetBackend arch}
    {Event Result SourceInput TargetInit : Type}
    {program : ImpureProgram} {entry : Name}
    (art : CompiledArtifact backend program entry)
    (LegalInput : backend.EntryAbi → SourceInput → Prop)
    (RelatedStart : CompiledArtifact backend program entry → SourceInput → TargetInit → Prop)
    (SourceBehaves : SourceInput → Behavior Event Result → Prop)
    (TargetBehaves : TargetInit → Behavior Event Result → Prop)
    (hStart : ∀ input, LegalInput art.abi input →
      ∃ targetInit, RelatedStart art input targetInit ∧
        ((∀ sBeh, SourceBehaves input sBeh → sBeh.isSafe) →
          (∃ sBeh, SourceBehaves input sBeh) ∧
          (∀ sBeh, SourceBehaves input sBeh →
            ∃ tBeh, TargetBehaves targetInit tBeh ∧ Behavior.Refines tBeh sBeh) ∧
          (∀ tBeh₁ tBeh₂, TargetBehaves targetInit tBeh₁ → TargetBehaves targetInit tBeh₂ →
            tBeh₁ = tBeh₂))) :
    ArtifactRefines art LegalInput RelatedStart SourceBehaves TargetBehaves := by
  intro input hLegal
  obtain ⟨targetInit, hRel, hDet⟩ := hStart input hLegal
  refine ⟨targetInit, hRel, fun hSafe tBeh hTarget => ?_⟩
  obtain ⟨⟨sBeh, hSource⟩, hFwd, hUnique⟩ := hDet hSafe
  obtain ⟨tBeh', hTarget', hRef⟩ := hFwd sBeh hSource
  have hEq : tBeh = tBeh' := hUnique tBeh tBeh' hTarget hTarget'
  exact ⟨sBeh, hSource, hEq ▸ hRef⟩

end Fir.Compiler

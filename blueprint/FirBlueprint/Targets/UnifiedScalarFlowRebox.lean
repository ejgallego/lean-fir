import FirBlueprint.Targets.UnifiedScalarFlowRunner

/-! A compiled scalar chain on all three scalar types admitted by
`unifiedAbi?`. Saturating the first count does not affect a fresh box. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox

def entry : Name := `reboxScalar

def param (k : BoxedScalarKind) : LCNF.Param .impure :=
  { fvarId := ⟨`input⟩, binderName := `input, type := k.semanticType, borrow := false }

def pack (k : BoxedScalarKind) (id src : Name) : LCNF.LetDecl .impure :=
  { fvarId := ⟨id⟩, binderName := id, type := LCNF.ImpureType.tobject,
    value := .box k.semanticType ⟨src⟩ }

def unpack (k : BoxedScalarKind) (id src : Name) : LCNF.LetDecl .impure :=
  { fvarId := ⟨id⟩, binderName := id, type := k.semanticType, value := .unbox ⟨src⟩ }

def body (k : BoxedScalarKind) : LCNF.Code .impure :=
  .let (pack k `first `input) <|
  .inc ⟨`first⟩ (UInt32.size - 2) true false <|
  .let (unpack k `mid `first) <|
  .let (pack k `second `mid) <|
  .inc ⟨`second⟩ 2 true false <|
  .let (unpack k `result `second) <|
  .return ⟨`result⟩

def declaration (k : BoxedScalarKind) : LCNF.Decl .impure :=
  { name := entry, type := k.semanticType, levelParams := [], inlineAttr? := none,
    params := #[param k], value := .code (body k) }

def program (k : BoxedScalarKind) : ImpureProgram := ⟨#[declaration k]⟩

theorem two (k : BoxedScalarKind) :
    chain (.scalar (param k).fvarId k) (body k) = some 2 := by
  cases k <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem admitted {k : BoxedScalarKind} (allowed : k = .uint8 ∨ k = .uint32 ∨ k = .uint64) :
    UnifiedProgram (program k) entry := by
  apply (checkUnifiedProgram_iff _ _).mp
  rcases allowed with rfl | rfl | rfl <;> cbv

open UnboxFrame.Entry (bytes bytes_eq)

set_option maxRecDepth 8192 in
theorem compiled {k : BoxedScalarKind} (allowed : k = .uint8 ∨ k = .uint32 ∨ k = .uint64) :
    ∃ sym target hosts, lowerSupported (program k) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ x : BoxedScalar, x.kind = k →
        ∃ rt sourceFuel index wasmFuel,
          (∀ fuel ≥ sourceFuel,
            runProgram fuel validationExternals (program k) entry #[x.semanticValue] {} =
              .done (ReturnedObservation rt x.semanticValue)) ∧
          target.wasmModule.findExport entry.toString = some index ∧
          ∀ gas ≥ wasmFuel, ∃ last w,
            Wasm.run gas target.wasmModule index (initialStore sym target.wasmModule unifiedProvider)
              [physicalOfLane x.lane] hosts.env = .Success [physicalOfLane x.lane] last ∧
            last.host.failure? = none ∧ ConcreteRuntimeRel last.host.runtime w rt := by
  obtain ⟨sym, target, hosts, lowered, valid, adapted, resolved, invoke⟩ :=
    chain_runner (decl := declaration k) (admitted allowed) rfl rfl rfl
      (by rcases allowed with rfl | rfl | rfl <;> cbv)
      (by rcases allowed with rfl | rfl | rfl <;> cbv) (two k)
  refine ⟨sym, target, hosts, lowered, valid, adapted, resolved, ?_⟩
  intro x kind
  apply invoke x kind
  rw [bytes_eq]
  split <;> decide


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox

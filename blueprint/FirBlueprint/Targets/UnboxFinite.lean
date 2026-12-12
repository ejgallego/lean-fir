import FirBlueprint.Targets.UnboxAdmission
import FirTalos.ConcreteResumableWasm
import FirTalos.ConcreteRuntimeAlignment

/-! Discharging the finite runtime law even for arbitrary residual
states in the validated relation of a unary unbox export. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry

variable {kind : BoxedScalarKind} {sym : Fir.Wasm.Module}

theorem noInitializers (lower : lowerSupported (program kind) = .ok sym) :
    sym.initializers = #[] := by
  have result : ((lowerSupported (program kind)).toOption.map (·.initializers)) = some #[] := by
    cases kind <;> cbv
  rw [lower] at result
  exact Option.some.inj result

theorem cacheEmpty (lower : lowerSupported (program kind) = .ok sym) :
    LazyCacheValidationFacts sym := by
  have empty := noInitializers lower
  constructor
  · rw [empty]; rfl
  · intro _ h
    simp [empty] at h

theorem onlyUnbox (lower : lowerSupported (program kind) = .ok sym)
    {op index} (call : FirTalos.callIndex? sym (.runtime op) = some index) :
    op = .unbox kind.abiKind := by
  obtain ⟨imp, row, key⟩ := runtimeImport_at_of_callIndex call
  have shape : sym.imports.toList.map (·.key) = [.runtime (.unbox kind.abiKind)] := by
    have read : ((lowerSupported (program kind)).toOption.map
        fun m => m.imports.toList.map (·.key)) = some [.runtime (.unbox kind.abiKind)] := by
      cases kind <;> cbv
    rw [lower] at read
    exact Option.some.inj read
  have mem : ImportKey.runtime op ∈ sym.imports.toList.map (·.key) := List.mem_map.mpr
    ⟨imp, Array.mem_toList_iff.mpr (Array.mem_of_getElem? row), key⟩
  simpa [shape] using mem

private theorem noCaptures {ctx : Fir.Wasm.Context} {decl runtime sourceEnv}
    (programEq : ctx.program = program kind)
    (site : SaturatedClosureCallSite ctx decl sourceEnv)
    (resolution : SaturatedClosureCallResolution ctx runtime site) :
    resolution.captures.toList = [] := by
  have target := site.selectedTargetsFromProgram resolution.closedIngressTarget
  rw [programEq, program] at target
  simp at target
  have known := resolution.parametersKnown
  rw [programEq, target, (sources kind).2.1] at known
  have size := resolution.saturated
  rw [← Option.some.inj known] at size
  have pos := site.argumentKinds_nonempty
  have positive : 0 < site.argumentKinds.size := Nat.pos_of_ne_zero (fun eq => by
    simp [Array.isEmpty, eq] at pos)
  change resolution.captures.size + site.argumentKinds.size = 1 at size
  exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)

theorem finite {target hosts impl}
    (lower : lowerSupported (program kind) = .ok sym) :
    ConcreteStructuredCurrentStepFiniteRuntimeSafety (program kind) sym target hosts impl := by
  constructor
  intro ctx code fn spec labels er sr es ts ew w k ck facts bytes sourceEnv body ls tape source
    after state active validated step
  cases body <;> try trivial
  case «let» decl tail =>
    intro site resolution parent _
    rw [noCaptures spec.contextProgram site resolution]
    intro prior location suffix before cell eq
    simp at eq
  case inc id amount check persist tail _ =>
    cases persist
    · obtain ⟨_, _, _, _, valid, agree, _⟩ := validated.core.validation
      obtain ⟨_, compiled, _⟩ := valid.incOrdinary_compiler agree
      obtain ⟨_, _, _, _, _, call, _⟩ :=
        CodeAdaptedWithSuffix.inc_eq spec.localsAligned compiled validated.core.core.focus.adapted
      cases onlyUnbox lower call
    · trivial

end FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry

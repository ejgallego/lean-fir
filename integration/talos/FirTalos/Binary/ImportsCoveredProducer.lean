import FirTalos.Binary.CheckedRuntime
import FirTalos.Binary.CoreRuntimeCheck
import FirTalos.Binary.ExternalWordSource
import FirTalos.Binary.JointApplication

/-!
# Which imports still need a helper?

All runtime rows of a compiled, accepted module have a placement, independently
of which functions routing keeps. External rows are different. The linker sees
calls in every function, whereas the source reachability premise starts at a
single entry and the constants. The equivalence below isolates that difference.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean (Name)
open Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalSlots
open SourceFailure

variable {m : Spec.Module} {entry : Name} {entries : Array Name} {art : BinaryArtifact}

/-- Every runtime import is a core operation, a cache write, or a closure
operation. This includes rows that no routed function calls. -/
theorem runtimeImport_covered (accepted : Accepted m entry)
    (compiled : compileBinaryArtifact m.program entries = .ok art)
    {i : Fir.Wasm.Import} (mem : i ∈ art.source.imports) {op : RuntimeOp} (key : i.key = .runtime op) :
    ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) ∨ ClosureCall (targetOf art.source i) := by
  have lower := compileBinaryArtifact_source compiled
  have inside := (Renaming.lowered lower).imports i mem op key
  obtain ⟨raw, made, _, _, _, table, _⟩ := Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lower
  rw [table] at inside
  have allowed := CheckedRuntime.allowed_of_lower (Spec.checkModule_sound accepted.start.1).typed made op inside
  have closure : ClosureOps op → ClosureCall (targetOf art.source i) := by
    intro own
    simp only [targetOf, key]
    exact ⟨_, rfl, closureOps_renamed own⟩
  rw [← coreOrCache_iff]
  cases op with
  | reset | reuse | closureApply => exact False.elim allowed
  | dec n check fields => exact .inl (beq_iff_eq.mpr allowed)
  | closureMatches => exact .inr (closure (.inr rfl))
  | closureProj f arity fixed idx k =>
    refine .inr (closure (.inl (isClosureProj_iff.mpr ⟨_, _, _, _, _, rfl, ?_⟩)))
    obtain ⟨value, ordinary⟩ : k ≠ .erased ∧ k ≠ .reuseToken := allowed
    cases k <;> first | rfl | contradiction
  | _ => exact .inl rfl

/-- A helper for each called external outside the reach of the entry and
constants. The compiler supplies the source declaration for each such row. -/
def OutsideCallsCovered (scope : Name → Prop) (m : Spec.Module) (entry : Name)
    (entries : Array Name) (source : Fir.Wasm.Module) : Prop :=
  ∀ R, CachedExport.route (BinaryNames.prepare source) (entries.map Fir.Wasm.Symbol.binaryName) = .ok R →
    ∀ i ∈ source.imports, Called R source i → ∀ n, i.key = .external n →
      ExternalDecl m n → ¬ CanEnter m entry n → scope n

/-- Given coverage of reachable externals, the remaining requirement on
imports is exactly coverage of the other called external declarations.
No helper is required for an uncalled row. -/
theorem importsCovered_iff {covers : Spec.Module → CallTarget → Prop}
    (accepted : Accepted m entry) (compiled : compileBinaryArtifact m.program entries = .ok art)
    (reaches : Reaches (fun n => covers m (.declaration n)) m entry) :
    ImportsCovered (fun m t => covers m t ∨ ClosureCall t) m entries art.source ↔
      OutsideCallsCovered (fun n => covers m (.declaration n)) m entry entries art.source := by
  constructor
  · intro imports R route i mem called n key _ _
    rcases imports R route i mem called with ⟨op, runtime, _⟩ | covered
    · rw [key] at runtime
      contradiction
    · simp only [targetOf, key] at covered
      rcases covered with h | ⟨op, eq, _⟩
      · exact h
      · contradiction
  · intro outside R route i mem called
    cases key : i.key with
    | runtime op =>
      rcases runtimeImport_covered accepted compiled mem key with core | closure
      · exact .inl ⟨op, rfl, core⟩
      · exact .inr (.inr closure)
    | external n =>
      refine .inr (.inl ?_)
      simp only [targetOf, key]
      obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem key
      have decl : ExternalDecl m n := ⟨d, found, attr, ext⟩
      by_cases enters : CanEnter m entry n
      · exact reaches n decl enters
      · exact outside R route i mem called n key decl enters

end FirTalos.Linking.Joint

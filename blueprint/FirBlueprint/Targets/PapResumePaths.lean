import FirBlueprint.Targets.PapResumeRank
import FirBlueprint.Targets.PapResumeLift
import FirBlueprint.Targets.PapResumeExit
import FirBlueprint.Targets.PapPathPost

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets


/-- Execute one frame-free selected body under both matcher nests.
The comparison includes the caller's reload and final let write. -/
theorem resume_paths
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {labels : LabelContext}
    {m : Wasm.Module} {host : Wasm.HostEnv Host} {spec : Wasm.HostSpec Host}
    {st final : Wasm.Store Host} {locals done : Wasm.Locals}
    {cid : FVarId} {ci ri k : Nat} {addr : Word32} {value : Wasm.Value}
    (cs : List (ClosureCandidateCase sm sf labels m spec st cid ci addr))
    (keep : ClosureCandidateCase sm sf labels m spec st cid ci addr → Bool)
    (before : List (ClosureCandidateCase sm sf labels m spec st cid ci addr))
    (chosen : ClosureCandidateCase sm sf labels m spec st cid ci addr)
    (suffix : List (ClosureCandidateCase sm sf labels m spec st cid ci addr))
    (split : cs = before ++ chosen :: suffix)
    (kept : keep chosen = true)
    (read : locals.get ci = some (.i32 (UInt32.ofNat addr.value)))
    (satisfies : host.Satisfies m spec)
    (clear : clearFailure st = st)
    (zero : ∀ c ∈ before, c.matched = 0)
    (one : chosen.matched = 1)
    (body : FinitePath (StructuredWasmStep m host) k
      ⟨chosen.nextStore, .running locals chosen.targetBody, []⟩
      ⟨final, .running done [], []⟩)
    (result : done.get ri = some value)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    let path := fun xs =>
      FinitePath (StructuredWasmStep m host) (4 * testedCount xs + k + 2)
        ⟨st, .running locals
          (resolvedClosureCandidateChain xs ++ .localGet ri :: .localSet ri :: rest), frames⟩
        ⟨final, .running {done with values := locals.values} rest, frames⟩
    path cs ∧ path (cs.filter keep) := by
  let next := Wasm.Instruction.localGet ri :: .localSet ri :: rest
  have inside := finitePath_structuredWasmStep_append_frames body (by intro _ h; cases h)
  have yes : (chosen.matched != 0) = true := by simp [one]
  have zero' : ∀ c ∈ before.filter keep, c.matched = 0 :=
    fun c mem => zero c (List.mem_of_mem_filter mem)
  let framesFor := fun n => List.replicate n (.label 0 locals.values []) ++
    StructuredWasmFrame.label 0 locals.values next :: frames
  obtain ⟨full, short, _⟩ :=
    resolvedClosureCandidateChain_filtered_costComparison (tail := locals.values)
      (rest := next) (frames := frames) keep before chosen suffix read satisfies clear zero yes
      (inside (framesFor before.length)) (inside (framesFor (before.filter keep).length))
  have write := structuredWasmReloadRestoredLocalFinitePath (m := m) (env := host)
    (after := final) (locals := locals) (k := rest) (frames := frames) result
  dsimp only
  rw [split, List.filter_append, List.filter_cons_of_pos kept,
    testedCount_append_cons_of_prefix_zero _ _ _ zero yes,
    testedCount_append_cons_of_prefix_zero _ _ _ zero' yes]
  exact ⟨full.trans write, short.trans write⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.HostedClosureStart
public import FirTalos.Binary.IncrementPlaced
public import FirTalos.Binary.ClosureIncrementEntry
public import FirTalos.Binary.CoreHelperStays
import all Fir.Wasm.Emit.ResidentReferenceCount
import all FirTalos.Binary.CoreHelperStays

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentReferenceCount
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (bind_ok)
open Fir.Wasm.Emit.ResidentLinker (applyStep)
open Fir.Wasm.Emit.ResidentRuntime (takeClosureApplicationName)
open private rewriteInstruction from Fir.Wasm.Emit.ResidentReferenceCount
open Fir.Wasm.Emit.ResidentReferenceCount (Binding Binding.operation Binding.name Binding.function
  incrementOnceFunction)

open FirTalos.Binary.CoreHelperStays (CallsRuntime CallsRuntimeOne)
open private collectRuntimeOps_of_callsRuntime from FirTalos.Binary.CoreHelperStays

mutual
private theorem calls_without_runtime {P : Name → Prop} {op : RuntimeOp} :
    ∀ p : List Instruction, Calls P p (· = op) → ¬ CallsRuntime op p → Calls P p (fun _ => False)
  | [], h, _ => by rw [Calls] at h ⊢; exact h
  | i :: is, h, no => by
      rw [Calls] at h ⊢
      rw [CallsRuntime] at no
      exact ⟨callsOne_without_runtime i h.1 (fun hi => no (.inl hi)),
        calls_without_runtime is h.2 (fun hi => no (.inr hi))⟩
termination_by p => sizeOf p

private theorem callsOne_without_runtime {P : Name → Prop} {op : RuntimeOp} :
    ∀ i : Instruction, CallsOne P i (· = op) → ¬ CallsRuntimeOne op i → CallsOne P i (fun _ => False)
  | i, h, no => by
      cases i
      case call t =>
        cases t <;> rw [CallsOne] at h ⊢ <;> first
          | exact h
          | (rw [CallsRuntimeOne] at no; exact False.elim (no h))
      case block l b =>
        rw [CallsOne] at h ⊢
        rw [CallsRuntimeOne] at no
        exact calls_without_runtime b h no
      case loop l b =>
        rw [CallsOne] at h ⊢
        rw [CallsRuntimeOne] at no
        exact calls_without_runtime b h no
      case ifElse a b =>
        rw [CallsOne] at h ⊢
        rw [CallsRuntimeOne] at no
        exact ⟨calls_without_runtime a h.1 (fun ha => no (.inl ha)),
          calls_without_runtime b h.2 (fun hb => no (.inr hb))⟩
      all_goals (rw [CallsOne] at h ⊢ <;> simp)
termination_by i => sizeOf i
end

/-- The increment pass rewrites the calls in any retained function and adds
its generated helper to the same output function array. -/
theorem increment_take {m out : Fir.Wasm.Module} {f : Function}
    (ok : applyStep false .increments m = .ok out)
    (mem : f ∈ m.functions)
    (calls : Calls (fun n => n = ResidentRuntime.releasedBlockRecyclerName)
      f.body (· = .inc 1 true))
    (col : m.runtimeOperations = Fir.Wasm.collectRuntimeOps m.functions) :
    ∃ φ : Instruction → Instruction, Rewriter φ ∧
      (∀ n, φ (.call (.declaration n)) = .call (.declaration n)) ∧
      (∃ g ∈ out.functions, Same { f with body := f.body.map φ } g) ∧
      Calls (fun n => n = ResidentRuntime.releasedBlockRecyclerName ∨
        (∃ h, Rooted out.functions h ∧ h.name = n ∧ n ≠ takeClosureApplicationName))
        (f.body.map φ) ∧
      (CallsRuntime (.inc 1 true) f.body →
        ∃ name k e,
          φ (.call (.runtime (.inc 1 true))) = .call (.declaration name) ∧
          incrementFunction k 1 true = .ok e ∧ e.name = name ∧
          Rooted out.functions e) := by
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  suffices Post (fun out => ∃ φ : Instruction → Instruction, Rewriter φ ∧
      (∀ n, φ (.call (.declaration n)) = .call (.declaration n)) ∧
      (∃ g ∈ out.functions, Same { f with body := f.body.map φ } g) ∧
      Calls (fun n => n = ResidentRuntime.releasedBlockRecyclerName ∨
        (∃ h, Rooted out.functions h ∧ h.name = n ∧ n ≠ takeClosureApplicationName))
        (f.body.map φ) ∧
      (CallsRuntime (.inc 1 true) f.body →
        ∃ name k e,
          φ (.call (.runtime (.inc 1 true))) = .call (.declaration name) ∧
          incrementFunction k 1 true = .ok e ∧ e.name = name ∧
          Rooted out.functions e))
      (internalizeIncrements m false) from this out ok
  unfold internalizeIncrements
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i bs made fs loop
  have heq := loop_adds (fun b => Binding.function b) (fun x a => by post) loop
  subst fs
  let names := bs.foldl (fun t b => t.insert (Binding.operation b) (Binding.name b))
    (Std.HashMap.emptyWithCapacity bs.size)
  let ψ := rewriteInstruction names
  have w : Rewriter (rewriteInstruction names) := Rewriter.mapCalls _ _
  have declFixed : ∀ n, ψ (.call (.declaration n)) = .call (.declaration n) := by
    intro n
    simp [ψ, rewriteInstruction, Instruction.mapCalls]
  refine ⟨ψ, w, declFixed, ⟨_, Array.mem_append_left _ (Array.mem_map.mpr
    ⟨f, Array.mem_push_of_mem _ mem, rfl⟩), Same.refl _⟩, ?_⟩
  by_cases hit : CallsRuntime (.inc 1 true) f.body
  · have hm : RuntimeOp.inc 1 true ∈ m.runtimeOperations.filter isIncrement :=
      Array.mem_filter.mpr ⟨by rw [col]; exact collectRuntimeOps_of_callsRuntime mem hit, rfl⟩
    have occurs : ∃ k, (RuntimeOp.inc 1 true, k) ∈
        (m.runtimeOperations.filter isIncrement).toList.zipIdx.toArray := by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (Array.mem_toList_iff.mpr hm)
      exact ⟨k, by simpa [List.mem_zipIdx_iff_getElem?] using hk⟩
    obtain ⟨name, found⟩ := increment_entry (op := Binding.operation) (name := Binding.name)
      (n := bs.size) made occurs (by
        intro k b h
        simp only [Bind.bind, Except.bind, pure, Except.pure] at h
        split at h
        · cases h
        · split at h <;> cases h
          rfl)
    obtain ⟨b, hb, same, eq⟩ := entry_of found
    have good := mapM_every (Q := fun b => Binding.operation b = .inc 1 true →
      ∃ k, incrementFunction k 1 true = .ok (Binding.function b) ∧
      Binding.name b = (Binding.function b).name) made (fun x mem => ?_) b hb same
    · obtain ⟨k, step, named⟩ := good
      have ne : (Binding.function b).name ≠ takeClosureApplicationName := by
        intro bad
        have under := increment_under step
        rw [bad] at under
        exact absurd under (by decide)
      refine ⟨?_, ?_⟩
      · refine calls_map w (fun n hn => ⟨by simp [rewriteInstruction, Instruction.mapCalls], .inl hn⟩) ?_ f.body calls
        intro op hop
        subst op
        refine ⟨name, ?_, .inr ⟨_, increment_rooted step
          (Array.mem_append_right _ (Array.mem_map.mpr ⟨b, hb, rfl⟩)), named.symm.trans eq, ?_⟩⟩
        · change names.get? (.inc 1 true) = some name at found
          rw [rewriteInstruction, Instruction.mapCalls, found]
        · rwa [← eq, named]
      · intro _
        refine ⟨name, k, Binding.function b, ?_, step, named.symm.trans eq, ?_⟩
        · change (rewriteInstruction names) (.call (.runtime (.inc 1 true))) =
            .call (.declaration name)
          rw [rewriteInstruction, Instruction.mapCalls, found]
        · exact increment_rooted step
            (Array.mem_append_right _ (Array.mem_map.mpr ⟨b, hb, rfl⟩))
    · obtain ⟨op, k⟩ := x
      cases op <;> post
      intro e
      cases e
      rename_i f made'
      exact ⟨k, made', by cases made'; rfl⟩
  · have yes := calls_without_runtime f.body calls hit
    refine ⟨calls_map w (fun n hn => ⟨by simp [rewriteInstruction, Instruction.mapCalls], .inl hn⟩)
      (fun _ bad => bad.elim) _ yes, ?_⟩
    intro runtime
    exact False.elim (hit runtime)
end FirTalos.Binary.HelperStays

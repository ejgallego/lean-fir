import Fir.Compiler.LinkCoverage.RefusalTransport
import Fir.Compiler.LinkCoverage.ExtRuntimeProbe

/-! # The initial plan, including the optional tag provider -/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open FirstFailure

namespace TagCoverage

variable {xs : Array Fir.Wasm.Import} {src st : Array Function} {blocks : List Instruction}
  {a b c : Fir.Wasm.Module}

/-- A successful prefix of the stand-in run has a corresponding actual
prefix. The tag provider can change the frame part way through. -/
theorem prefix_runs (m : Fir.Wasm.Module)
    (ctx : ExtPlan1Context xs src st blocks)
    (init : ExtPlan1Rel xs src st blocks .empty a b)
    (initial : init.newFns.size = 0)
    (ready : Ready xs src b)
    (sub : ∀ s ∈ batch m, s ∈ allSteps)
    {pre post : List ResidentLinker.Step} (eq : batch m = pre ++ post)
    (run : rlApplySteps false pre b = .ok c) :
    ∃ d ys fr, rlApplySteps false pre a = .ok d ∧
      ExtPlan1Context ys src st blocks ∧ Nonempty (ExtPlan1Rel ys src st blocks fr d c) := by
  by_cases off : .getObjTagNatAvailable ∈ pre → ∀ i ∈ xs.toList, i.declaration? ≠ some name
  · have sub' : ∀ s ∈ pre, s ∈ allSteps := fun s hs =>
      sub s (by rw [eq]; exact List.mem_append_left _ hs)
    obtain ⟨d,r,rel,_⟩ := extPlan1Rel_steps_commutes ctx _ sub' off init run
    exact ⟨d,xs,.empty,r,ctx,rel⟩
  have ht : .getObjTagNatAvailable ∈ pre :=
    Classical.byContradiction fun no => off (fun h => (no h).elim)
  have present : ∃ i ∈ xs.toList, i.declaration? = some name :=
    Classical.byContradiction fun no => off (fun _ i hi e => no ⟨i,hi,e⟩)
  obtain ⟨i,hi,decl⟩ := present
  obtain ⟨sig,mem,absent⟩ := ready i hi decl
  unfold batch at eq
  rcases List.append_eq_append_iff.mp eq with ⟨rest,rfl,tail⟩ | ⟨rest,left,_⟩
  case inr => exact (first_off m (by rw [left]; exact List.mem_append_left _ ht)).elim
  cases rest with
  | nil => simp only [List.append_nil] at ht; exact (first_off m ht).elim
  | cons hd rest =>
    simp only [List.cons_append,List.cons.injEq] at tail
    obtain ⟨rfl,tail⟩ := tail
    rw [steps_append] at run ⊢
    cases rb : rlApplySteps false (first m) b with
    | error _ => rw [rb] at run; cases run
    | ok q =>
      obtain ⟨u,ra,⟨p⟩,_⟩ := extPlan1Rel_steps_commutes ctx (first m) (first_sub m)
        (fun h => False.elim (first_off m h)) init rb
      have size : (src ++ st ++ #[p.probeB]).size = b.functions.size := by
        rw [(frame_empty init).2]
        simp [initial]
      have prelude : Prelude (src ++ st ++ #[p.probeB]).size q := by
        rw [size]
        exact prelude_steps m mem rb
      obtain ⟨add,_,⟨after⟩⟩ := advance p prelude i hi decl sig ctx.extValid absent
      have no : rlApplyStep false .getObjTagNatAvailable q = .ok q := by
        apply skip
        rw [p.impsB]
        intro j hj
        obtain ⟨op,key⟩ := p.rtImpsAllRt j hj
        simp [Import.declaration?,key]
      rw [rb] at run
      rw [ra]
      simp only [Bind.bind, Except.bind] at run ⊢
      rw [rlApplySteps,no] at run
      rw [rlApplySteps,add]
      simp only [Bind.bind,Except.bind] at run ⊢
      have sub' : ∀ s ∈ rest, s ∈ allSteps := fun s hs =>
        last_sub s (by rw [tail]; exact List.mem_append_left _ hs)
      obtain ⟨d,r,rel,_⟩ := extPlan1Rel_steps_commutes (remaining_ctx ctx) rest sub'
        (fun _ j hj => (remaining_iff.mp hj).2) after run
      exact ⟨d,_,_,r,remaining_ctx ctx,rel⟩

end TagCoverage

namespace FirstFailure

theorem stateSources {p : ImpureProgram} {m mid : Fir.Wasm.Module} {stage : Nat}
    (src : Sources p m) (st : Plan1State m mid stage) : Sources p mid where
  ops op mem := by
    by_cases same : op = .inc 1 true
    · subst op; exact True.intro
    exact src.ops op (Array.mem_toList_iff.mp
      (plan1State_rtOpsSub_of_ne_inc st op (Array.mem_toList_iff.mpr mem) same))
  dispatch := by rw [st.closureDispatchSame]; exact src.dispatch
  descriptors := by rw [st.closureDescriptorsSame]; exact src.descriptors
  captures := by rw [st.closureDescriptorsSame]; exact src.captures

def NoEarlyFailure (p : ImpureProgram) (ss : List ResidentLinker.Step) (m : Fir.Wasm.Module) : Prop :=
  ∀ k n, FirstInBatch ss m k n → Exceeds p k n → False

theorem stubChecks {p : ImpureProgram} {m a b : Fir.Wasm.Module}
    {xs : Array Fir.Wasm.Import} {src st : Array Function} {blocks : List Instruction}
    (ctx : ExtPlan1Context xs src st blocks)
    (init : ExtPlan1Rel xs src st blocks .empty a b)
    (initial : init.newFns.size = 0)
    (ready : TagCoverage.Ready xs src b)
    (sub : ∀ s ∈ TagCoverage.batch m, s ∈ TagCoverage.allSteps)
    (skeleton : runtimeSkeleton m = b)
    (sources : Sources p m)
    (no : NoEarlyFailure p (TagCoverage.batch m) a) : FirstPlanChecks m := by
  intro before step after mid stage eq run state
  rw [skeleton] at run
  have eq' : TagCoverage.batch m = before ++ step :: after := eq
  obtain ⟨actual,ys,fr,pass,ctx',⟨rel⟩⟩ :=
    TagCoverage.prefix_runs m ctx init initial ready sub eq' run
  right
  intro k n bad
  have which := sub step (by rw [eq']; simp)
  have real := moveRejection ctx' rel which bad
  exact no k n ⟨before,step,after,actual,eq',pass,real⟩
    (nativeExceeds (stateSources sources state) bad)

end FirstFailure
end Fir.Compiler.LinkCoverageGeneral

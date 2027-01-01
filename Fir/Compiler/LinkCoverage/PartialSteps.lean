import Fir.Compiler.LinkCoverage.PartialRequirements

/-!
# Partial applications survive installation of earlier runtime helpers
-/

namespace Fir.Compiler.LinkCoverageGeneral.PartialRequirements
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open CoreCoverage TableLimit

variable {m out : Fir.Wasm.Module}

theorem collectKeeps {ops : Array RuntimeOp} {op : RuntimeOp} (mem : op ∈ ops)
    (functions : Array Function) : op ∈ collectRuntimeOpsFrom ops functions := by
  let step := collectRuntimeOpsFrom.collectInstruction
  have body : ∀ (code : List Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ s.1 → op ∈ (code.foldl step s).1 := by
    intro code
    induction sz : sizeOf code using Nat.strongRecOn generalizing code with
    | _ n ih =>
      subst sz
      intro state before
      cases code with
      | nil => exact before
      | cons i rest =>
        rw [List.foldl_cons]
        apply ih _ (by simp +arith) rest rfl
        cases i with
        | block _ inner | loop _ inner =>
          unfold step collectRuntimeOpsFrom.collectInstruction
          exact ih _ (by simp +arith) inner rfl state before
        | ifElse yes no =>
          unfold step collectRuntimeOpsFrom.collectInstruction
          exact ih _ (by simp +arith) no rfl _
            (ih _ (by simp +arith) yes rfl state before)
        | call target =>
          cases target with
          | declaration => unfold step collectRuntimeOpsFrom.collectInstruction; exact before
          | runtime r =>
            unfold step collectRuntimeOpsFrom.collectInstruction
            split
            · exact before
            · exact Array.mem_push_of_mem _ before
        | _ => unfold step collectRuntimeOpsFrom.collectInstruction; exact before
  have go : ∀ (fs : List Function) (s : Array RuntimeOp × Std.HashSet RuntimeOp), op ∈ s.1 →
      op ∈ (fs.foldl (fun state f => f.body.foldl step state) s).1 := by
    intro fs
    induction fs with
    | nil => exact fun _ h => h
    | cons hd tl ih => exact fun s h => ih _ (body hd.body s h)
  dsimp only [collectRuntimeOpsFrom]
  rw [← Array.foldl_toList (xs := functions)]
  exact go _ _ mem

theorem updateKeeps {ops removed : Array RuntimeOp} {op : RuntimeOp}
    (mem : op ∈ ops) (ne : op ∉ removed) (helpers : Array Function) :
    op ∈ updateRuntimeOps ops removed helpers := by
  unfold updateRuntimeOps
  apply collectKeeps
  refine Array.mem_filter.mpr ⟨mem,?_⟩
  rw [← Array.foldl_toList, hashSet_contains_foldl_insert]
  simp
  exact fun i hi e => ne (Array.mem_iff_getElem.mpr ⟨i,hi,e⟩)

def NoPartial (ops : Array RuntimeOp) : Prop :=
  ∀ name arity fixed fields k, RuntimeOp.partialApply name arity fixed fields k ∉ ops

theorem Keeps.update {removed : Array RuntimeOp} {helpers : Array Function}
    (targets : out.closureDispatch = m.closureDispatch)
    (descs : out.closureDescriptors = m.closureDescriptors)
    (ops : out.runtimeOperations = updateRuntimeOps m.runtimeOperations removed helpers)
    (none : NoPartial removed) : Keeps m out := by
  refine ⟨targets,descs,?_⟩
  intro name arity fixed fields k mem
  rw [ops]
  exact updateKeeps mem (none name arity fixed fields k) _

private def operation (b : rrRuntimeBinding) : RuntimeOp :=
  match b with | rrRuntimeBindingMk op _ _ => op

theorem runtime {bindings : Array rrRuntimeBinding}
    (none : NoPartial (bindings.map operation))
    (ok : rrInternalizeOpsUnchecked bindings m = .ok out) : Keeps m out := by
  unfold rrInternalizeOpsUnchecked at ok
  split at ok
  · cases ok
    exact Keeps.same _
  obtain ⟨_,_,ok⟩ := bindSuccess ok
  cases hm : m.memory <;> simp only [hm] at ok
  case' some =>
    split at ok
    case isFalse => cases ok
  all_goals
    obtain ⟨_,_,ok⟩ := bindSuccess ok
    obtain ⟨_,_,ok⟩ := bindSuccess ok
    obtain ⟨_,_,ok⟩ := bindSuccess ok
    cases ok
    exact Keeps.update rfl rfl rfl none

private theorem mapBindings {ops : Array RuntimeOp} {bindings : Array rrRuntimeBinding}
    {f : RuntimeOp → Except ResidentRuntime.LinkError rrRuntimeBinding}
    (h : ops.mapM f = .ok bindings) (none : NoPartial ops)
    (same : ∀ o b, f o = .ok b → operation b = o) : NoPartial (bindings.map operation) := by
  have copied : ∀ (xs : List RuntimeOp) (ys : List rrRuntimeBinding), xs.mapM f = .ok ys →
      ys.map operation = xs := by
    intro xs
    induction xs with
    | nil =>
      intro ys ok
      cases ok
      rfl
    | cons hd tl ih =>
      intro ys ok
      rw [List.mapM_cons] at ok
      obtain ⟨b,hb,ok⟩ := bindSuccess ok
      obtain ⟨bs,ht,ok⟩ := bindSuccess ok
      cases ok
      rw [List.map_cons,same _ _ hb,ih _ ht]
  rw [Array.mapM_eq_mapM_toList] at h
  cases hl : ops.toList.mapM f with
  | error => rw [hl] at h; cases h
  | ok ys =>
    rw [hl] at h
    cases h
    rw [show ys.toArray.map operation = ops from by
      apply Array.toList_inj.mp
      simp only [Array.toList_map,copied _ _ hl]]
    exact none

private theorem filtered {ops : Array RuntimeOp} {p : RuntimeOp → Bool}
    (no : ∀ name arity fixed fields k, p (.partialApply name arity fixed fields k) = false) :
    NoPartial (ops.filter p) := by
  intro name arity fixed fields k h
  have hit := (Array.mem_filter.mp h).2
  rw [no] at hit
  contradiction

theorem read (ok : rlApplyStep false .readProjections m = .ok out) : Keeps m out := by
  unfold rlApplyStep rlTransform at ok
  have h := except_mapError_eq_ok ok
  unfold ResidentRuntime.internalizeReadProjections at h
  obtain ⟨_,_,h⟩ := bindSuccess h
  obtain ⟨bs,bsok,h⟩ := bindSuccess h
  obtain ⟨next,hn,h⟩ := bindSuccess h
  cases h
  apply runtime _ hn
  apply mapBindings bsok (filtered (by intros; rfl))
  intro o b bind
  split at bind
  · obtain ⟨_,_,bind⟩ := bindSuccess bind
    cases bind
    rfl
  · cases bind

theorem tag (ok : rlApplyStep false .getObjTagNatAvailable m = .ok out) : Keeps m out := by
  unfold rlApplyStep rlTransform at ok
  have h := except_mapError_eq_ok ok
  unfold ResidentRuntime.internalizeGetObjTagNat at h
  obtain ⟨_,_,h⟩ := bindSuccess h
  dsimp only at h
  repeat' first | split at h | cases h
  all_goals exact ⟨rfl,rfl,fun _ _ _ _ _ a => a⟩

theorem allocator (ok : rlApplyStep false .allocator m = .ok out) : Keeps m out := by
  unfold rlApplyStep rlTransform at ok
  have h := except_mapError_eq_ok ok
  unfold ResidentAllocator.install at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hm : m.memory <;> simp only [hm] at h
  case' some =>
    split at h
    case isFalse => cases h
  all_goals
    obtain ⟨_,_,h⟩ := bindSuccess h
    obtain ⟨_,_,h⟩ := bindSuccess h
    cases h
    exact ⟨rfl,rfl,fun _ _ _ _ _ a => a⟩

theorem projection (ok : rlApplyStep false .closureProjections m = .ok out) :
    Keeps m out := by
  unfold rlApplyStep rlTransform at ok
  have h := except_mapError_eq_ok ok
  unfold ResidentRuntime.internalizeClosureProjections at h
  obtain ⟨_,_,h⟩ := bindSuccess h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨bs,bsok,h⟩ := bindSuccess h
    obtain ⟨next,hn,h⟩ := bindSuccess h
    cases h
    refine Keeps.trans ?_ (runtime ?_ hn)
    · exact ⟨rfl,rfl,fun _ _ _ _ _ a => a⟩
    · apply mapBindings bsok (filtered (by intros; rfl))
      intro o b bind
      split at bind
      case h_2 => cases bind
      split at bind
      case h_2 => cases bind
      obtain ⟨_,_,bind⟩ := bindSuccess bind
      cases bind
      rfl

theorem matches_ (ok : rlApplyStep false .closureMatches m = .ok out) :
    Keeps m out := by
  unfold rlApplyStep rlTransform at ok
  have h := except_mapError_eq_ok ok
  unfold ResidentRuntime.internalizeClosureMatches at h
  obtain ⟨_,_,h⟩ := bindSuccess h
  dsimp only at h
  split at h
  · cases h; exact Keeps.same _
  obtain ⟨globals,_,h⟩ := bindSuccess h
  split at h
  · cases h
  obtain ⟨take,_,h⟩ := bindSuccess h
  obtain ⟨bs,bsok,h⟩ := bindSuccess h
  obtain ⟨next,hn,h⟩ := bindSuccess h
  cases h
  refine Keeps.trans ?_ (runtime ?_ hn)
  · exact ⟨rfl,rfl,fun _ _ _ _ _ a => collectKeeps a #[take]⟩
  apply mapBindings bsok (filtered (by intros; rfl))
  intro o b bind
  split at bind
  · obtain ⟨_,_,bind⟩ := bindSuccess bind
    cases bind
    rfl
  · split at bind <;> cases bind

theorem constructors (ok : rlApplyStep false .constructors m = .ok out) :
    Keeps m out := by
  unfold rlApplyStep rlTransform at ok
  have h := except_mapError_eq_ok ok
  unfold ResidentConstructor.internalizeConstructors at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  case isFalse => cases h
  split at h
  case isFalse => cases h
  obtain ⟨_,_,h⟩ := bindSuccess h
  obtain ⟨_,_,h⟩ := bindSuccess h
  cases h
  exact Keeps.update rfl rfl rfl (filtered (by intros; rfl))

theorem naturals (ok : rlApplyStep false .immediateNaturals m = .ok out) :
    Keeps m out := by
  unfold rlApplyStep rlTransform at ok
  have h := except_mapError_eq_ok ok
  unfold ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  case isFalse => cases h
  split at h
  case isFalse => cases h
  obtain ⟨_,_,h⟩ := bindSuccess h
  obtain ⟨_,_,h⟩ := bindSuccess h
  cases h
  exact Keeps.update rfl rfl rfl (filtered (by intros; rfl))

end Fir.Compiler.LinkCoverageGeneral.PartialRequirements

import Fir.Compiler.LinkCoverage.ExtRuntimeSteps

/-!
# The first-batch probe with an optional object-tag helper

The closed run uses a stub for every external declaration. After the
optional tag and sharing steps, the open run can replace one of those
imports by a local function. Its name and signature stay unchanged.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal Provider

namespace TagCoverage
open ResidentRuntime

/-- Order is significant. The later helpers follow the object-tag
provider, which in turn follows the optional earlier helpers. -/
inductive Change (xs : Array Fir.Wasm.Import) : Array Function → Array Function → Prop where
  | unchanged (off : ∀ i ∈ xs.toList, i.declaration? ≠ some name) (fs : Array Function) :
      Change xs fs fs
  | installed (i : Fir.Wasm.Import) (hi : i ∈ xs.toList) (decl : i.declaration? = some name)
      (sig : i.signature = getObjTagNatSignature) (pre post : Array Function) :
      Change xs (pre ++ post) (pre ++ #[tagFn] ++ post)

structure Outcome (xs : Array Fir.Wasm.Import) (src st : Array Function)
    (blocks : List Instruction) (a b : Fir.Wasm.Module) : Type where
  probeB : Function
  probeName : probeB.name = rlRewriteProbeName
  probeSafe : NumericRefinement.Probe probeB.body
  newFns : Array Function
  actual : Array Function
  change : Change xs newFns actual
  fnsB : b.functions = src ++ st ++ #[probeB] ++ newFns
  fnsA : a.functions = src ++ #[{ probeB with body := probeB.body ++ blocks }] ++ actual
  impsA : externals a = remaining xs
  impsB : externals b = #[]
  expEq : a.exports = b.exports
  globEq : a.globals = b.globals
  initEq : a.initializers = b.initializers
  memEq : a.memory = b.memory
  dataEq : a.dataSegments = b.dataSegments
  cdEq : a.closureDispatch = b.closureDispatch
  cdescEq : a.closureDescriptors = b.closureDescriptors

variable {xs : Array Fir.Wasm.Import} {src st : Array Function} {blocks : List Instruction}
  {a b c : Fir.Wasm.Module}

theorem frame_empty (p : ExtPlan1Rel xs src st blocks .empty a b) :
    a.functions = src ++ #[{ p.probeB with body := p.probeB.body ++ blocks }] ++ p.newFns ∧
    b.functions = src ++ st ++ #[p.probeB] ++ p.newFns := by
  simp only [p.fnsA,p.fnsB,Frame.empty,Frame.actual,Array.append_empty, and_self]

theorem remaining_ctx (ctx : ExtPlan1Context xs src st blocks) :
    ExtPlan1Context (remaining xs) src st blocks where
  extValid := ctx.extValid.filter_subset _
  extSafe := fun i hi => ctx.extSafe i (remaining_iff.mp hi).1
  skelSrcEmpty := ctx.skelSrcEmpty
  skelStubsEmpty := ctx.skelStubsEmpty
  skelStubsZero := ctx.skelStubsZero
  extBlocksNoRt := ctx.extBlocksNoRt

theorem advance (p : ExtPlan1Rel xs src st blocks .empty a b)
    (h : Prelude (src ++ st ++ #[p.probeB]).size b)
    (i : Fir.Wasm.Import) (hi : i ∈ xs.toList) (decl : i.declaration? = some name)
    (sig : i.signature = getObjTagNatSignature)
    (valid : ValidExtImps xs) (absent : ∀ f ∈ src.toList, f.name ≠ name) :
    rlApplyStep false .getObjTagNatAvailable a = .ok (put a) ∧
    ∃ nr : Inert p.newFns,
      Nonempty (ExtPlan1Rel (remaining xs) src st blocks (.insert p.newFns nr) (put a) b) := by
  obtain ⟨fa,fb⟩ := frame_empty p
  obtain ⟨nr,fresh⟩ := h.suffix fb rfl
  constructor
  · apply replace i _ sig _ (p.memEq.trans h.memory)
    · rw [p.impsA]
      exact only p.rtImpsAllRt valid i hi decl
    · rw [fa, ← Array.any_toList, List.any_eq_false]
      intro f hf eq
      simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hf
      rcases hf with (old | rfl) | extra
      · exact absent _ old (beq_iff_eq.mp eq)
      · exact safe ((beq_iff_eq.mp eq).symm.trans p.probeName)
      · exact fresh _ extra (beq_iff_eq.mp eq)
  · refine ⟨nr, ⟨⟨p.probeB, #[], p.rtImps, p.rtImpsAllRt, p.probeName, p.probeSafe,
      ?_, ?_, p.impsB, ?_, p.rtEq, p.expEq, p.globEq, p.initEq, p.memEq, p.dataEq,
      p.cdEq, p.cdescEq⟩⟩⟩
    · simp [Frame.insert,fb]
    · simp only [put,Frame.insert,Frame.actual,fa,Array.push_eq_append,Array.append_assoc, Array.append_empty]
    · simp only [put,p.impsA,filtered p.rtImpsAllRt]

def allSteps : List ResidentLinker.Step :=
  [.getTag, .isShared, .getObjTagNatAvailable, .readProjections, .allocator,
    .closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications,
    .setters, .increments, .releases, .tagSetters]

theorem first_sub (src : Fir.Wasm.Module) (s : ResidentLinker.Step) (h : s ∈ first src) :
    s ∈ allSteps := by
  rw [first,List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp at h <;> subst s <;> decide

theorem last_sub (s : ResidentLinker.Step) (h : s ∈ last) : s ∈ allSteps :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

theorem first_off (src : Fir.Wasm.Module) : .getObjTagNatAvailable ∉ first src := by
  unfold first
  split <;> split <;> decide

/-- The extra premise is only used if the import is present. When it
is absent, the old theorem continues to allow modules without memory. -/
def Ready (xs : Array Fir.Wasm.Import) (src : Array Function) (m : Fir.Wasm.Module) : Prop :=
  ∀ i ∈ xs.toList, i.declaration? = some name →
    i.signature = getObjTagNatSignature ∧ m.memory = some residentMemory ∧
    ∀ f ∈ src.toList, f.name ≠ name

def batch (m : Fir.Wasm.Module) := first m ++ .getObjTagNatAvailable :: last

theorem batch_runs (m : Fir.Wasm.Module)
    (ctx : ExtPlan1Context xs src st blocks)
    (init : ExtPlan1Rel xs src st blocks .empty a b)
    (initial : init.newFns.size = 0)
    (ready : Ready xs src b)
    (sub : ∀ s ∈ batch m, s ∈ allSteps)
    (run : rlApplySteps false (batch m) b = .ok c) :
    ∃ d, rlApplySteps false (batch m) a = .ok d ∧
      Nonempty (Outcome xs src st blocks d c) ∧
      (∀ e ∈ c.exports.toList, e ∈ b.exports.toList ∨ 1 ≤ coreFamilyOfName e) := by
  by_cases off : ∀ i ∈ xs.toList, i.declaration? ≠ some name
  · obtain ⟨d,r,⟨rel⟩,exp⟩ := extPlan1Rel_steps_commutes ctx _ sub (fun _ => off) init run
    obtain ⟨fa,fb⟩ := frame_empty rel
    obtain ⟨ia,ib⟩ := extRel_filter_ext_imps ctx rel
    exact ⟨d,r,⟨⟨rel.probeB,rel.probeName,rel.probeSafe,rel.newFns,rel.newFns,
      .unchanged off _,fb,fa,ia.trans (remaining_same off).symm,ib,rel.expEq,
      rel.globEq,rel.initEq,rel.memEq,rel.dataEq,rel.cdEq,rel.cdescEq⟩⟩,exp⟩
  have present : ∃ i ∈ xs.toList, i.declaration? = some name :=
    Classical.byContradiction fun no => off (fun i hi eq => no ⟨i,hi,eq⟩)
  obtain ⟨i,hi,decl⟩ := present
  obtain ⟨sig,mem,absent⟩ := ready i hi decl
  rw [batch,steps_append] at run ⊢
  cases rb : rlApplySteps false (first m) b with
  | error _ => rw [rb] at run; cases run
  | ok q =>
    obtain ⟨u,ra,⟨p⟩,ex⟩ := extPlan1Rel_steps_commutes ctx (first m) (first_sub m)
      (fun h => False.elim (first_off m h)) init rb
    have size : (src ++ st ++ #[p.probeB]).size = b.functions.size := by
      have eq := (frame_empty init).2
      rw [eq]
      simp [initial]
    have pre : Prelude (src ++ st ++ #[p.probeB]).size q := by
      rw [size]
      exact prelude_steps m mem rb
    obtain ⟨add,nr,⟨after⟩⟩ := advance p pre i hi decl sig ctx.extValid absent
    have no : rlApplyStep false .getObjTagNatAvailable q = .ok q := by
      apply skip
      rw [p.impsB]
      intro j hj
      obtain ⟨op,key⟩ := p.rtImpsAllRt j hj
      simp [Import.declaration?,key]
    rw [rb] at run
    rw [ra]
    simp only [Bind.bind, Except.bind] at run ⊢
    rw [rlApplySteps, no] at run
    rw [rlApplySteps, add]
    simp only [Bind.bind, Except.bind] at run ⊢
    have ctx' := remaining_ctx ctx
    obtain ⟨d,r,⟨rel⟩,exp⟩ := extPlan1Rel_steps_commutes ctx' last last_sub
      (fun _ j hj => (remaining_iff.mp hj).2) after run
    obtain ⟨ia,ib⟩ := extRel_filter_ext_imps ctx' rel
    refine ⟨d,r,⟨⟨rel.probeB,rel.probeName,rel.probeSafe,_,_,
      .installed i hi decl sig p.newFns rel.newFns,?_,?_,ia,ib,rel.expEq,
      rel.globEq,rel.initEq,rel.memEq,rel.dataEq,rel.cdEq,rel.cdescEq⟩⟩,?_⟩
    · simp only [rel.fnsB, Frame.insert, Array.append_assoc]
    · simp only [rel.fnsA, Frame.insert, Frame.actual, Array.append_assoc]
    · exact fun e he => (exp e he).elim (ex e) Or.inr

variable {pre before after : Array Function}

/-- Locality of the change in the function list. -/
theorem Change.members (h : Change xs before after) (f : Function) :
    f ∈ before.toList → f ∈ after.toList := by
  cases h with
  | unchanged => exact id
  | installed =>
    simp only [Array.toList_append, List.mem_append]
    exact fun h => h.imp_left Or.inl

theorem Change.origin (h : Change xs before after) (f : Function) :
    f ∈ after.toList → f ∈ before.toList ∨ f = tagFn := by
  cases h with
  | unchanged => exact Or.inl
  | installed =>
    simp only [Array.toList_append, List.mem_append, List.mem_singleton]
    rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)

theorem collected_insert (pre post : Array Function) :
    collectRuntimeOps (pre ++ #[tagFn] ++ post) = collectRuntimeOps (pre ++ post) := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  simp only [List.foldl_nil, Array.toList_append, List.foldl_append]
  rw [tag_inert.fold, ← List.foldl_append, ← List.foldl_append]
  have init : ∀ op, (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size +
      (pre ++ #[tagFn] ++ post).size) : Std.HashSet RuntimeOp).contains op =
      (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size +
      (pre ++ post).size) : Std.HashSet RuntimeOp).contains op :=
    fun _ => by rw [Std.HashSet.contains_emptyWithCapacity, Std.HashSet.contains_emptyWithCapacity]
  exact (collectRuntimeOps_foldl_equiv (pre.toList ++ post.toList)
    ((#[] : Array RuntimeOp), (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size +
      (pre ++ #[tagFn] ++ post).size) : Std.HashSet RuntimeOp))
    ((#[] : Array RuntimeOp), (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size +
      (pre ++ post).size) : Std.HashSet RuntimeOp)) rfl init).1

theorem Change.collected (h : Change xs before after) (head : Array Function) :
    collectRuntimeOps (head ++ after) = collectRuntimeOps (head ++ before) := by
  cases h with
  | unchanged => rfl
  | installed _ _ _ _ pre post =>
    simpa only [Array.append_assoc] using collected_insert (head ++ pre) post

def deliver (m : Fir.Wasm.Module) (xs : Array Fir.Wasm.Import)
    (head tail : Array Function) : Fir.Wasm.Module := {
  m with
  functions := head ++ tail
  imports := m.runtimeOperations.mapIdx runtimeImport ++ remaining xs }

theorem Change.identity (h : Change xs before after)
    (off : ∀ i ∈ xs.toList, i.declaration? ≠ some name)
    (fns : a.functions = pre ++ before) (imps : a.imports = a.runtimeOperations.mapIdx runtimeImport ++ xs) :
    deliver a xs pre after = a := by
  cases h with
  | unchanged => simp [deliver,remaining_same off,← fns,← imps]
  | installed i hi decl => exact False.elim (off i hi decl)

theorem Change.cache (h : Change xs before after) (fns : a.functions = pre ++ before)
    (c : CacheGlobalsBacked a) : CacheGlobalsBacked (deliver a xs pre after) := by
  intro f hf
  have known : f ∈ a.functions ∨ f = tagFn := by
    rw [fns]
    change f ∈ pre ++ after at hf
    rcases Array.mem_append.mp hf with old | new
    · exact .inl (Array.mem_append.mpr (.inl old))
    exact (h.origin f (Array.mem_toList_iff.mpr new)).imp_left
      (fun z => Array.mem_append.mpr (.inr (Array.mem_toList_iff.mp z)))
  rcases known with old | rfl
  · exact ImportFacts.cache_of_initializers_eq a _ _ _ _ rfl (c f old)
  · exact cacheGlobalBacked_of_noCacheAccess (noCacheGlobal_of_noGlobalAccess _ _ inert.2)

theorem Change.valid (h : Change xs before after) (fns : a.functions = pre ++ before)
    (p : Form a xs) (v : validateModule a = .ok ()) (mem : a.memory = some residentMemory) :
    validateModule (deliver a xs pre after) = .ok () := by
  cases h with
  | unchanged off fs => simp [deliver,remaining_same off,← fns,← p.imports]; exact v
  | installed i hi decl sig fs gs =>
    let n := deliver a xs pre (fs ++ #[tagFn] ++ gs)
    have perm : n.functions.toList.Perm (a.functions.toList ++ tagFn :: (#[] : Array Function).toList) := by
      simp only [n,deliver, fns, Array.toList_append, List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_left _ (List.perm_append_comm))
    have e : Extension a n xs (remaining xs) :=
      p.promote v i hi tagFn decl (signature.trans sig.symm) #[] (fun _ z => by cases z)
        (by simp) perm rfl (fun _ h => h) rfl rfl mem
    have old := (moduleShapeFacts_iff _).mp (ecValidateModuleParts v).1
    have metaOk := old.memValid _ mem
    apply e.valid_module rfl rfl (fun _ h => Or.inl h) (ImportFacts.operations_nodup a old)
    · change runtimeOperationsValid n n.checkIndex.callSignature? a.runtimeOperations
        (collectRuntimeOps (pre ++ (fs ++ #[tagFn] ++ gs))) = true
      rw [(Change.installed i hi decl sig fs gs).collected pre, ← fns]
      have hOld := (runtimeOperationsValid_iff _ _ _ _).mp old.rtOpsCover
      refine (runtimeOperationsValid_iff _ _ _ _).mpr ⟨hOld.1, fun op hop => ?_⟩
      rcases hOld.2 op hop with hIn | hDC
      · exact .inl hIn
      · right
        cases op with
        | cacheSet nm k =>
          simp only [isDeclaredInitializerCacheSet, Bool.and_eq_true] at hDC ⊢
          refine ⟨hDC.1, ?_⟩
          cases hS : a.checkIndex.callSignature? (.declaration nm) with
          | none => simp [hS] at hDC
          | some sg =>
            rw [hS] at hDC
            rw [e.calls (.declaration nm) sg hS]
            exact hDC.2
        | _ => simp [isDeclaredInitializerCacheSet] at hDC
    · exact firstDuplicateIndexed?_none_nodup _ old.exportsNodup
    · intro d hd
      have ex := old.exportsInFns d hd
      rw [Array.toList_map] at ex ⊢
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ex
      exact List.mem_map.mpr ⟨f,e.retain _ hf,rfl⟩
    · have off := metaOk.2.2.1 "memory" rfl
      rw [← Array.any_toList,List.any_eq_false] at off
      exact fun d hd eq => off d hd (beq_iff_eq.mpr eq)
    · exact metaOk.2.2.2
    · intro f hf
      rw [fns]
      change f ∈ (pre ++ (fs ++ #[tagFn] ++ gs)).toList at hf
      simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hf ⊢
      rcases hf with old | (early | rfl) | rest
      · exact .inl (.inl old)
      · exact .inl (.inr (.inl early))
      · exact .inr (checked n mem)
      · exact .inl (.inr (.inr rest))

end TagCoverage
end Fir.Compiler.LinkCoverageGeneral

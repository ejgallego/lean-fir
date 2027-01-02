module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.HostedClosureStart
public import FirTalos.Binary.ReadWriteOpsPlaced
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.Binary.ReadWriteOpsPlaced
import all FirTalos.Binary.HostedClosureStart

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Binary.HelperStays
open FirTalos.Binary.CompiledAbi (transform_ok)
open FirTalos.Linker (bind_ok)

open Fir.Wasm.Emit.ResidentLinker (applyStep)
open private closureDescriptorApplicationBody beginClosureApplication checkedClosureWord
  retainClosureCapture liveClosureBody requireFlag loadFlags equalsConst
  rewriteRuntimeInstructionBatch validateInput
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (existingClosureApplicationGlobals)
open Fir.Wasm.Emit.ResidentRuntime (clearClosureApplication)
open Fir.Wasm.Emit.ResidentRuntime (retainClosureCaptures)
open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open Fir.Wasm.Emit.ResidentRuntime (takeClosureApplicationFunction takeClosureApplicationName
  ClosureApplicationGlobals ClosureApplicationGlobals.mk closureHeapBody RuntimeBinding
  RuntimeBinding.operation RuntimeBinding.name RuntimeBinding.function
  internalizeOperationsUnchecked validateOutput)
open Fir.Wasm.Emit.ResidentRuntime (offset)
open private array_mapM_mem_exists from FirTalos.Binary.ReadWriteOpsPlaced
open private runtime_batch_forIn_track_mem functionsByName_init_inv
  from FirTalos.Binary.ReadWriteOpsPlaced
open private calls_append_iff from FirTalos.Binary.HostedClosureStart

private theorem calls_append_iff_W {P : Name → Prop} {W : RuntimeOp → Prop}
    {a b : List Instruction} :
    Calls P (a ++ b) W ↔ Calls P a W ∧ Calls P b W := by
  induction a with
  | nil => simp [Calls]
  | cons hd tl ih =>
      simp only [List.cons_append, Calls, ih, and_assoc]

private theorem retainClosureCaptures_calls
    {P : Name → Prop} {W : RuntimeOp → Prop}
    (hInc : W (.inc 1 true)) (ds : Array AbiKind) :
    Calls P (retainClosureCaptures ds) W := by
  have helper : ∀ (i : Nat) (ks : List AbiKind),
      Calls P (ks.zipIdx i |>.flatMap fun p =>
        if p.1.isObjectField then retainClosureCapture p.2 else []) W := by
    intro i ks
    induction ks generalizing i with
    | nil => simp [Calls]
    | cons k ks ih =>
        simp only [List.zipIdx_cons, List.flatMap_cons]
        by_cases hk : k.isObjectField
        · simp only [hk, ↓reduceIte]
          rw [calls_append_iff_W]
          constructor
          · simpa [retainClosureCapture, equalsConst, offset, Calls, CallsOne] using hInc
          · exact ih (i + 1)
        · simp only [hk]
          simpa using ih (i + 1)
  unfold retainClosureCaptures
  exact helper 0 ds.toList

private theorem takeClosure_calls
    {ds : Array (Array AbiKind)} {globs : ClosureApplicationGlobals}
    {recycle : Bool} {tf : Function}
    (hTf : takeClosureApplicationFunction ds globs recycle = .ok tf) :
    Calls (fun n => n = releasedBlockRecyclerName) tf.body
      (fun op => op = .inc 1 true) := by
  have hCallsGen : ∀ (P : Name → Prop) (W : RuntimeOp → Prop),
      (recycle = true → P releasedBlockRecyclerName) → W (.inc 1 true) →
      Calls P tf.body W := by
    intro P W hRecP hInc
    have hCanP : Calls P (canonicalClosureApplicationRelease recycle) W := by
      cases recycle
      · simp [canonicalClosureApplicationRelease, offset, Calls, CallsOne]
      · simp [canonicalClosureApplicationRelease, offset, Calls, CallsOne, hRecP rfl]
    have hDescP : ∀ (rem idx : Nat) (body : List Instruction),
        ds.size - idx ≤ rem →
        closureDescriptorApplicationBody ds globs idx recycle = .ok body →
        Calls P body W := by
      intro rem
      induction rem with
      | zero =>
          intro idx body hRem hBody
          rw [closureDescriptorApplicationBody] at hBody
          have hNotLt : ¬ idx < ds.size := by omega
          simp only [hNotLt, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at hBody
          subst body
          simp [Calls, CallsOne]
      | succ rem ih =>
          intro idx body hRem hBody
          rw [closureDescriptorApplicationBody] at hBody
          by_cases hLt : idx < ds.size
          · simp only [hLt, ↓reduceDIte, Bind.bind, Except.bind] at hBody
            cases hId : checkedClosureWord .descriptorIndex idx with
            | error _ => rw [hId] at hBody; cases hBody
            | ok _ =>
                rw [hId] at hBody
                cases hFx : checkedClosureWord .captureCount ds[idx].size with
                | error _ => rw [hFx] at hBody; cases hBody
                | ok _ =>
                    rw [hFx] at hBody
                    cases hBeg : beginClosureApplication globs ds[idx] recycle with
                    | error _ => rw [hBeg] at hBody; cases hBody
                    | ok bBody =>
                        rw [hBeg] at hBody
                        cases hRest : closureDescriptorApplicationBody ds globs (idx + 1) recycle with
                        | error _ => rw [hRest] at hBody; cases hBody
                        | ok rBody =>
                            rw [hRest] at hBody
                            simp only [pure, Except.pure, Except.ok.injEq] at hBody
                            subst body
                            have hBegP : Calls P bBody W := by
                              unfold beginClosureApplication at hBeg
                              simp only [Bind.bind, Except.bind] at hBeg
                              cases hPc : checkedClosureWord .captureCount (projectedCaptureCount ds[idx]) with
                              | error _ => rw [hPc] at hBeg; cases hBeg
                              | ok pc32 =>
                                  rw [hPc] at hBeg
                                  simp only [pure, Except.pure, Except.ok.injEq] at hBeg
                                  subst bBody
                                  rw [calls_append_iff_W]
                                  have hRet := retainClosureCaptures_calls (P := P) (W := W) hInc ds[idx]
                                  by_cases hZ : (pc32 == 0) = true <;>
                                    simp [hZ, clearClosureApplication, loadFlags, equalsConst,
                                      offset, Calls, CallsOne, calls_append_iff_W, hCanP, hRet]
                            have hRestP := ih (idx + 1) rBody (by omega) hRest
                            simp [equalsConst, offset, Calls, CallsOne, hBegP, hRestP]
          · simp only [hLt, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at hBody
            subst body
            simp [Calls, CallsOne]
    unfold takeClosureApplicationFunction at hTf
    simp only [Bind.bind, Except.bind] at hTf
    cases hDB : closureDescriptorApplicationBody ds globs 0 recycle with
    | error _ => rw [hDB] at hTf; cases hTf
    | ok dBody =>
        rw [hDB] at hTf
        simp only [pure, Except.pure, Except.ok.injEq] at hTf
        subst tf
        have hDBP := hDescP ds.size 0 dBody (Nat.le_refl _) hDB
        unfold closureHeapBody liveClosureBody requireFlag loadFlags equalsConst offset
        simp [Calls, CallsOne, hDBP]
  exact hCallsGen _ _ (fun _ => rfl) rfl

private theorem internalizeOperationsUnchecked_same_of_calls
    {bs : Array RuntimeBinding} {mIn mOut : Module} {fn : Function}
    (hBInt : internalizeOperationsUnchecked bs mIn = .ok mOut)
    (hFnMem : fn ∈ mIn.functions)
    (hCalls : Calls (fun n => n = releasedBlockRecyclerName) fn.body
      (fun op => op = .inc 1 true))
    (hNoInc : ∀ b ∈ bs, RuntimeBinding.operation b ≠ .inc 1 true) :
    ∃ g ∈ mOut.functions, Same fn g := by
  unfold internalizeOperationsUnchecked at hBInt
  peel hBInt
  · cases hBInt
    exact ⟨fn, hFnMem, Same.refl fn⟩
  all_goals
    cases hBInt
    let names := bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
      (fun names binding => names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding))
    have hNamesFree : names.get? (.inc 1 true) = none := by
      cases hFound : names.get? (.inc 1 true) with
      | none => rfl
      | some name =>
          obtain ⟨b, hbMem, hbOp, _⟩ := entry_of hFound
          exact False.elim ((hNoInc b hbMem) hbOp)
    have hBody : fn.body.map (rewriteRuntimeInstructionBatch names) = fn.body := by
      have rwtr : Rewriter (rewriteRuntimeInstructionBatch names) := by
        exact Rewriter.mapCalls _ _
      apply rwtr.fixed
      · intro n hn
        simp [rewriteRuntimeInstructionBatch, Instruction.mapCalls]
      · intro op hop
        have : op = .inc 1 true := hop
        subst op
        simp only [rewriteRuntimeInstructionBatch, Instruction.mapCalls, hNamesFree]
      · exact hCalls
    have hForMem : ∀ (bs' : Array RuntimeBinding)
        (acc out : Array Function × Std.HashMap Name Function × Array Function)
        (g : Function), g ∈ acc.1 →
        (forIn bs' acc fun binding s => (match s.2.1.get? (RuntimeBinding.name binding) with
          | none => pure (ForInStep.yield
              (s.1.push (RuntimeBinding.function binding),
               s.2.1.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding),
               s.2.2.push (RuntimeBinding.function binding)))
          | some existing => do
              unless existing == RuntimeBinding.function binding do
                throw (LinkError.reservedDeclaration (RuntimeBinding.name binding))
              pure (ForInStep.yield s) : Except LinkError _)) = .ok out →
        g ∈ out.1 := by
      intro bs' acc out g hg hFor
      rw [← Array.forIn_toList] at hFor
      generalize bs'.toList = list at hFor
      induction list generalizing acc with
      | nil => cases hFor; exact hg
      | cons b rest ih =>
          rw [List.forIn_cons] at hFor
          cases hGet : acc.2.1.get? (RuntimeBinding.name b) with
          | none =>
              simp only [hGet] at hFor
              exact ih _ (Array.mem_push_of_mem _ hg) hFor
          | some existing =>
              simp only [hGet] at hFor
              by_cases hEq : (existing == RuntimeBinding.function b) = true
              · simp only [hEq, ↓reduceIte] at hFor
                exact ih _ hg hFor
              · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hFor
                cases hFor
    exact ⟨{ fn with body := fn.body.map (rewriteRuntimeInstructionBatch names) },
      hForMem bs _ _ _ (Array.mem_map.mpr ⟨fn, hFnMem, rfl⟩) (by assumption),
      ⟨rfl, rfl, rfl, rfl, hBody⟩⟩

theorem closureMatches_installs_take
    {m out : Module} {ds : Array (Array AbiKind)} {obj rem : Nat}
    (hNonEmpty : (m.runtimeOperations.filter isClosureMatch).isEmpty = false)
    (hExist : existingClosureApplicationGlobals m = .ok (ClosureApplicationGlobals.mk obj rem))
    (hDS : m.closureDescriptors = ds)
    (hStep : applyStep false .closureMatches m = .ok out) :
    ∃ recycle tf g,
      takeClosureApplicationFunction ds (ClosureApplicationGlobals.mk obj rem) recycle = .ok tf ∧
      g ∈ out.functions ∧ Same tf g ∧
      Calls (fun n => n = releasedBlockRecyclerName) tf.body (· = .inc 1 true) := by
  unfold applyStep at hStep
  replace hStep := transform_ok hStep
  unfold ResidentRuntime.internalizeClosureMatches at hStep
  simp [validateInput, hNonEmpty] at hStep
  peel hStep
  unfold validateOutput at hStep
  cases hStep
  rename_i globalsResult globals appFnResult appFn bindingsResult bindings resultResult result
  have hGlobsEq : _ = ClosureApplicationGlobals.mk obj rem :=
    Except.ok.inj ((‹existingClosureApplicationGlobals m = Except.ok _›).symm.trans hExist)
  have hTf := ‹takeClosureApplicationFunction m.closureDescriptors _ _ = Except.ok _›
  rw [hGlobsEq, hDS] at hTf
  have hBindings : ∀ b ∈ bindings, RuntimeBinding.operation b ≠ .inc 1 true := by
    intro b hb hInc
    have hMap := ‹Array.mapM _ _ = Except.ok _›
    obtain ⟨op, hop, hMkB⟩ := array_mapM_mem_exists hMap b hb
    have hMem : op ∈ m.runtimeOperations.filter isClosureMatch := hop
    have hClosure : isClosureMatch op = true := (Array.mem_filter.mp hMem).2
    have hOpEq : RuntimeBinding.operation b = op := by
      cases hN : closureMatchName? m.closureDispatch op with
      | none =>
          rw [hN] at hMkB
          cases hTgt : op.closureTarget? <;> simp [hTgt] at hMkB
      | some name =>
          rw [hN] at hMkB
          obtain ⟨fn, hFn, hEq⟩ := bind_ok hMkB
          cases hEq
          rfl
    rw [hOpEq] at hInc
    cases op <;> simp_all [isClosureMatch]
  have hIntCM := ‹internalizeOperationsUnchecked _ _ = Except.ok out›
  have hCalls := takeClosure_calls hTf
  obtain ⟨g, hGMem, hSame⟩ := internalizeOperationsUnchecked_same_of_calls
    hIntCM Array.mem_push_self hCalls hBindings
  exact ⟨_, _, g, hTf, hGMem, hSame, hCalls⟩

/-- When the allocator recycler is already present, the matcher emits its
take helper with recycling enabled. -/
theorem closureMatches_installs_take_recycling
    {m out : Module} {ds : Array (Array AbiKind)} {obj rem : Nat}
    (hNonEmpty : (m.runtimeOperations.filter isClosureMatch).isEmpty = false)
    (hExist : existingClosureApplicationGlobals m = .ok (ClosureApplicationGlobals.mk obj rem))
    (hDS : m.closureDescriptors = ds)
    (hRecycler : ∃ f ∈ m.functions, f.name = ResidentAllocator.recycleName)
    (hStep : applyStep false .closureMatches m = .ok out) :
    ∃ tf g,
      takeClosureApplicationFunction ds (ClosureApplicationGlobals.mk obj rem) true = .ok tf ∧
      g ∈ out.functions ∧ Same tf g ∧
      Calls (fun n => n = releasedBlockRecyclerName) tf.body (· = .inc 1 true) := by
  unfold applyStep at hStep
  replace hStep := transform_ok hStep
  unfold ResidentRuntime.internalizeClosureMatches at hStep
  simp [validateInput, hNonEmpty] at hStep
  peel hStep
  unfold validateOutput at hStep
  cases hStep
  rename_i globalsResult globals appFnResult appFn bindingsResult bindings resultResult result
  have hGlobsEq : _ = ClosureApplicationGlobals.mk obj rem :=
    Except.ok.inj ((‹existingClosureApplicationGlobals m = Except.ok _›.symm).trans hExist)
  have hTake0 := ‹takeClosureApplicationFunction m.closureDescriptors _ _ = Except.ok _›
  rw [hGlobsEq, hDS] at hTake0
  obtain ⟨recycler, recyclerMem, recyclerName⟩ := hRecycler
  obtain ⟨recyclerIdx, recyclerLt, rfl⟩ := Array.mem_iff_getElem.mp recyclerMem
  have hRecycle : m.functions.any (·.name == releasedBlockRecyclerName) = true := by
    apply Array.any_eq_true.mpr
    exact ⟨recyclerIdx, recyclerLt, by simp [recyclerName, ResidentAllocator.recycleName]⟩
  have hTake : takeClosureApplicationFunction ds
      (ClosureApplicationGlobals.mk obj rem) true = .ok appFnResult := by
    simpa only [hRecycle] using hTake0
  have hBindings : ∀ b ∈ bindings, RuntimeBinding.operation b ≠ .inc 1 true := by
    intro b hb hInc
    have hMap := ‹Array.mapM _ _ = Except.ok _›
    obtain ⟨op, hop, hMkB⟩ := array_mapM_mem_exists hMap b hb
    have hMem : op ∈ m.runtimeOperations.filter isClosureMatch := hop
    have hClosure : isClosureMatch op = true := (Array.mem_filter.mp hMem).2
    have hOpEq : RuntimeBinding.operation b = op := by
      cases hN : closureMatchName? m.closureDispatch op with
      | none =>
          rw [hN] at hMkB
          cases hTgt : op.closureTarget? <;> simp [hTgt] at hMkB
      | some name =>
          rw [hN] at hMkB
          obtain ⟨fn, hFn, hEq⟩ := bind_ok hMkB
          cases hEq
          rfl
    rw [hOpEq] at hInc
    cases op <;> simp_all [isClosureMatch]
  have hIntCM := ‹internalizeOperationsUnchecked _ _ = Except.ok out›
  have hCalls := takeClosure_calls hTake
  obtain ⟨g, hGMem, hSame⟩ := internalizeOperationsUnchecked_same_of_calls
    hIntCM Array.mem_push_self hCalls hBindings
  exact ⟨appFnResult, g, hTake, hGMem, hSame, hCalls⟩

end FirTalos.Linking

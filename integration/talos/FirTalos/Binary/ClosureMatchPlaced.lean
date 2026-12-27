import FirTalos.Binary.ClosureBatch

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code Free Front Placed Falls Layout bind_ok regl reglOne slots)
open FirTalos.Binary.NonAllocatingCoreContract

open private applyStep from Fir.Wasm.Emit.ResidentLinker
open private ClosureApplicationGlobals ClosureApplicationGlobals.mk
  ClosureApplicationGlobals.object ClosureApplicationGlobals.remaining
  closureApplicationGlobalDecls isClosureApplicationOperation
  installClosureApplicationGlobals existingClosureApplicationGlobals
  closureProjectionSuffix? checkedProjectionOffset
  liveClosureBody closureHeapBody requireActiveClosureApplication
  clearClosureApplication finishClosureProjection
  closureProjectionFunction closureMatchFunction
  takeClosureApplicationName takeClosureApplicationFunction
  checkedClosureWord equalsConst loadFlags requireFlag offset
  RuntimeBinding RuntimeBinding.mk
  RuntimeBinding.operation RuntimeBinding.name RuntimeBinding.function
  internalizeOperationsUnchecked rewriteRuntimeInstructionBatch
  validateInput validateOutput
  from Fir.Wasm.Emit.ResidentRuntime
open private runtime_batch_forIn_track_mem functionsByName_init_inv
  from FirTalos.Binary.ReadWriteOpsPlaced
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall

open private calls_append regl_append regl_noGlobals array_mapM_mem_exists noTailCall_of_calls_ne runtime_batch_puts_rooted closureHeapBody_noGlobals closureHeapBody_calls from FirTalos.Binary.ClosureBatch


/-! ## 2. `.closureMatches` `OperationCode` placement -/

section ClosureMatchSection

/-- `.closureMatches` runtime operations. -/
def IsClosureMatch (op : RuntimeOp) : Prop :=
  ResidentRuntime.isClosureMatch op = true

/-- The code for `.closureMatches` calls `closureMatchFunction dispatch true`. -/
def ClosureMatches (dispatch : Array Name) : Maker := fun op p f =>
  ∃ fn arity fixed,
    op = .closureMatches fn arity fixed ∧
    closureMatchFunction dispatch true op = .ok f ∧
    p = [.call (.declaration f.name)]

theorem isClosureMatch_iff {op : RuntimeOp} :
    IsClosureMatch op ↔ ∃ fn arity fixed, op = .closureMatches fn arity fixed := by
  unfold IsClosureMatch ResidentRuntime.isClosureMatch
  cases op <;> simp

private theorem closureMatchName_prefix {dispatch : Array Name} {op : RuntimeOp} {name : Name}
    (h : closureMatchName? dispatch op = some name) :
    ∃ tail, name = .str .anonymous ("fir_cmatch_" ++ tail) := by
  unfold closureMatchName? at h
  cases hC : closureMatchCoordinate? dispatch op with
  | none => simp [hC] at h
  | some coord =>
    simp only [hC, Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨s!"{coord.1}_{coord.2.1}_{coord.2.2}", ?_⟩
    simp only [Name.mkSimple, String.append_assoc]
    rfl

private theorem closureMatch_name_helper_free {name : Name} {tail : String}
    (h : name = .str .anonymous ("fir_cmatch_" ++ tail)) :
    isHelper name = true ∧ Free name ∧ name ≠ takeClosureApplicationName := by
  subst h
  have hUnder : Under "fir_cmatch_" (Name.str .anonymous ("fir_cmatch_" ++ tail)) = true := by
    unfold Under
    rw [List.isPrefixOf_iff_prefix, String.toList_append]
    exact ⟨tail.toList, rfl⟩
  have hHelp : isHelper (Name.str .anonymous ("fir_cmatch_" ++ tail)) = true :=
    Under.helper hUnder (by decide +kernel) (by decide +kernel)
  have hFree : Free (Name.str .anonymous ("fir_cmatch_" ++ tail)) :=
    Under.free hUnder (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hNeTake : Name.str .anonymous ("fir_cmatch_" ++ tail) ≠ takeClosureApplicationName := by
    intro hEq
    have hStr : "fir_cmatch_" ++ tail = "fir_take_closure_application" := by
      injection hEq
    have hPre := congrArg (fun s : String => s.toList.take 11) hStr
    simp [String.toList_append] at hPre
  exact ⟨hHelp, hFree, hNeTake⟩

theorem closureMatchFunction_facts {dispatch : Array Name} {op : RuntimeOp} {f : Function}
    (h : closureMatchFunction dispatch true op = .ok f) :
    isHelper f.name = true ∧
    Free f.name ∧
    Calls (fun n => n = takeClosureApplicationName) f.body ∧
    Settled f ∧
    Still f.body ∧
    f.body ≠ [] := by
  unfold closureMatchFunction at h
  dsimp only at h
  cases hC : closureMatchCoordinate? dispatch op with
  | none =>
    rw [hC] at h
    cases hTgt : op.closureTarget? <;> simp [hTgt] at h
  | some coord =>
    rw [hC] at h
    cases hN : closureMatchName? dispatch op with
    | none => rw [hN] at h; cases h
    | some name =>
      rw [hN] at h
      obtain ⟨tid, _, h⟩ := bind_ok h
      obtain ⟨ar, _, h⟩ := bind_ok h
      obtain ⟨fx, _, h⟩ := bind_ok h
      cases h
      obtain ⟨tail, hPre⟩ := closureMatchName_prefix hN
      obtain ⟨hHelp, hFree, hNeTake⟩ := closureMatch_name_helper_free hPre
      have hCompNoG : NoGlobals (
          [.localGet objectParam,
            .i32Load .uint32 (offset headerAux0Offset)] ++
          equalsConst .uint32 tid ++
          [.localGet objectParam,
            .i32Load .uint32 (offset headerAux1Offset)] ++
          equalsConst .uint32 ar ++
          [.i32And,
            .localGet objectParam,
            .i32Load .uint32 (offset headerAux2Offset)] ++
          equalsConst .uint32 fx ++
          [.i32And,
            .localSet resultLocal]) := by
        simp [equalsConst, NoGlobals, NoGlobalsOne]
      have hCompCalls : Calls (fun n => n = takeClosureApplicationName) (
          [.localGet objectParam,
            .i32Load .uint32 (offset headerAux0Offset)] ++
          equalsConst .uint32 tid ++
          [.localGet objectParam,
            .i32Load .uint32 (offset headerAux1Offset)] ++
          equalsConst .uint32 ar ++
          [.i32And,
            .localGet objectParam,
            .i32Load .uint32 (offset headerAux2Offset)] ++
          equalsConst .uint32 fx ++
          [.i32And,
            .localSet resultLocal]) := by
        simp [equalsConst, Calls, CallsOne]
      have hBodyCalls : Calls (fun n => n = takeClosureApplicationName) (
          closureHeapBody (
            [.localGet objectParam,
              .i32Load .uint32 (offset headerAux0Offset)] ++
            equalsConst .uint32 tid ++
            [.localGet objectParam,
              .i32Load .uint32 (offset headerAux1Offset)] ++
            equalsConst .uint32 ar ++
            [.i32And,
              .localGet objectParam,
              .i32Load .uint32 (offset headerAux2Offset)] ++
            equalsConst .uint32 fx ++
            [.i32And,
              .localSet resultLocal]) ++
          [.localGet resultLocal,
            .ifElse
              [.localGet objectParam,
                .call (.declaration takeClosureApplicationName)]
              []] ++
          [.localGet resultLocal, .ret]) := by
        refine calls_append (calls_append (closureHeapBody_calls hCompCalls)
          (by simp [Calls, CallsOne])) (by simp [Calls, CallsOne])
      have hHelpCalls : Calls (fun n => isHelper n = true) _ :=
        hBodyCalls.imp (fun n hn => by rw [hn]; decide +kernel) _
      have hBodyNoG : NoGlobals (
          closureHeapBody (
            [.localGet objectParam,
              .i32Load .uint32 (offset headerAux0Offset)] ++
            equalsConst .uint32 tid ++
            [.localGet objectParam,
              .i32Load .uint32 (offset headerAux1Offset)] ++
            equalsConst .uint32 ar ++
            [.i32And,
              .localGet objectParam,
              .i32Load .uint32 (offset headerAux2Offset)] ++
            equalsConst .uint32 fx ++
            [.i32And,
              .localSet resultLocal]) ++
          [.localGet resultLocal,
            .ifElse
              [.localGet objectParam,
                .call (.declaration takeClosureApplicationName)]
              []] ++
          [.localGet resultLocal, .ret]) := by
        have hHeapNoG := closureHeapBody_noGlobals hCompNoG
        have hAppNoG : NoGlobals ([.localGet resultLocal,
            .ifElse
              [.localGet objectParam,
                .call (.declaration takeClosureApplicationName)]
              []] ++ [.localGet resultLocal, .ret]) := by
          simp [NoGlobals, NoGlobalsOne]
        have hNoGAppend : ∀ {a b : List Instruction}, NoGlobals a → NoGlobals b → NoGlobals (a ++ b) := by
          intro a
          induction a with
          | nil => intro _ _ hb; exact hb
          | cons i is ih =>
            intro b ha hb
            rw [NoGlobals] at ha
            rw [List.cons_append, NoGlobals]
            exact ⟨ha.1, ih ha.2 hb⟩
        rw [List.append_assoc]
        exact hNoGAppend hHeapNoG hAppNoG
      have hSettled : Settled {
          name := name
          params := #[(objectParam, .tobject)]
          results := #[.uint32]
          locals := #[(resultLocal, .uint32)]
          body := closureHeapBody (
            [.localGet objectParam,
              .i32Load .uint32 (offset headerAux0Offset)] ++
            equalsConst .uint32 tid ++
            [.localGet objectParam,
              .i32Load .uint32 (offset headerAux1Offset)] ++
            equalsConst .uint32 ar ++
            [.i32And,
              .localGet objectParam,
              .i32Load .uint32 (offset headerAux2Offset)] ++
            equalsConst .uint32 fx ++
            [.i32And,
              .localSet resultLocal]) ++
          [.localGet resultLocal,
            .ifElse
              [.localGet objectParam,
                .call (.declaration takeClosureApplicationName)]
              []] ++
          [.localGet resultLocal, .ret] } := by
        refine ⟨hFree.1, hHelpCalls, ?_⟩
        exact noTailCall_of_calls_ne hBodyCalls (fun n hn => by rw [hn]; exact hNeTake.symm)
      exact ⟨hHelp, hFree, hBodyCalls, hSettled, still_of_noGlobals _ hBodyNoG,
        by simp [closureHeapBody]⟩

private theorem closureMatchFunction_name {dispatch : Array Name} {op : RuntimeOp}
    {name : Name} {f : Function}
    (hName : closureMatchName? dispatch op = some name)
    (hFn : closureMatchFunction dispatch true op = .ok f) : f.name = name := by
  unfold closureMatchFunction at hFn
  dsimp only at hFn
  cases hC : closureMatchCoordinate? dispatch op with
  | none =>
    unfold closureMatchName? at hName
    rw [hC] at hName; cases hName
  | some coord =>
    rw [hC, hName] at hFn
    obtain ⟨_, _, hFn⟩ := bind_ok hFn
    obtain ⟨_, _, hFn⟩ := bind_ok hFn
    obtain ⟨_, _, hFn⟩ := bind_ok hFn
    cases hFn; rfl

private theorem takeClosureApplicationFunction_name
    {descriptors : Array (Array AbiKind)} {globals : ClosureApplicationGlobals}
    {recycle : Bool} {f : Function}
    (h : takeClosureApplicationFunction descriptors globals recycle = .ok f) :
    f.name = takeClosureApplicationName := by
  unfold takeClosureApplicationFunction at h
  obtain ⟨_, _, hOk⟩ := bind_ok h
  cases hOk; rfl

theorem closureMatch_doesUnder (source : Fir.Wasm.Module) {op : RuntimeOp}
    (hOp : IsClosureMatch op) :
    DoesUnder (AllocReady source) (ClosureMatches source.closureDispatch) op .closureMatches := by
  obtain ⟨fn, arity, fixed, rfl⟩ := isClosureMatch_iff.mp hOp
  intro ss m ready
  have hDisp : m.closureDispatch = source.closureDispatch := congrArg Prod.fst ready.1
  intro out ok
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  have hPost : Post (fun out => Puts (ClosureMatches source.closureDispatch)
      (.closureMatches fn arity fixed) m.functions out.functions)
    (ResidentRuntime.internalizeClosureMatches m false) := by
    unfold ResidentRuntime.internalizeClosureMatches
    simp only [validateInput, validateOutput, Bool.false_eq_true, ite_false,
      Bind.bind, Except.bind, pure, Except.pure]
    post
    all_goals first | exact (Track.refl _).puts | simp_all
    rename_i globalsResult globals appFnResult appFn bindingsResult bindings resultResult result nonempty globalsEq helperFree appFnEq bindingsEq resultEq
    have hTakeName : appFn.name = takeClosureApplicationName :=
      takeClosureApplicationFunction_name appFnEq
    have hPuts := runtime_batch_puts_rooted (G := ClosureMatches source.closureDispatch)
      (op := .closureMatches fn arity fixed) bindings
      { m with functions := m.functions.push appFn, closureDispatch := source.closureDispatch }
      (fun b hb hbOp => ?_) result resultEq
    · exact Puts.first (Track.refl m.functions |>.push appFn) hPuts
    · obtain ⟨op', _, hMkB⟩ := array_mapM_mem_exists bindingsEq b hb
      cases hN : closureMatchName? source.closureDispatch op' with
      | none =>
        rw [hN] at hMkB
        cases hTgt : op'.closureTarget? <;> simp [hTgt] at hMkB
      | some name =>
        rw [hN] at hMkB
        obtain ⟨f, hFn, hEq⟩ := bind_ok hMkB
        cases hEq
        change op' = .closureMatches fn arity fixed at hbOp
        subst hbOp
        have hFName : f.name = name := closureMatchFunction_name hN hFn
        obtain ⟨hHelp, _, hCalls, hSet, _, hReal⟩ := closureMatchFunction_facts hFn
        refine ⟨hFName, ⟨fn, arity, fixed, rfl, hFn, rfl⟩, fun outFns hNames hMemF => ?_⟩
        refine ⟨⟨f, hMemF, .refl _⟩, hSet, ?_, hHelp, hReal⟩
        refine hCalls.imp (fun n hn => ?_) _
        subst hn
        obtain ⟨h, hHMem, hHName⟩ := hNames appFn Array.mem_push_self
        exact ⟨h, hHMem, hHName.trans hTakeName⟩
  obtain ⟨p, stands, blocks⟩ := hPost out ok
  exact ⟨p, stands, fun i f at_ cells =>
    let ⟨g, there, _, one⟩ := blocks i f at_ cells; ⟨g, there, one⟩⟩

theorem closureMatch_knownUnder (source : Fir.Wasm.Module) (s : ResidentLinker.Step) :
    KnownUnder (AllocReady source) (ClosureMatches source.closureDispatch) IsClosureMatch s := by
  intro plain op hOp
  by_cases own : s = .closureMatches
  · rw [own]; exact closureMatch_doesUnder source hOp
  · refine (Does.other plain ?_).under
    obtain ⟨_, _, _, rfl⟩ := isClosureMatch_iff.mp hOp
    cases s <;> first | rfl | exact absurd rfl own

theorem closureMatch_free {dispatch : Array Name} :
    ∀ op p f, IsClosureMatch op → ClosureMatches dispatch op p f → Free f.name := by
  rintro op p f _ ⟨_, _, _, _, hFn, _⟩
  exact (closureMatchFunction_facts hFn).2.1

theorem closureMatch_calls {dispatch : Array Name} {op : RuntimeOp} {p : List Instruction}
    {f : Function} (made : ClosureMatches dispatch op p f) :
    p = [.call (.declaration f.name)] := by
  obtain ⟨_, _, _, _, _, call⟩ := made
  exact call

theorem closureMatch_falls {dispatch : Array Name} {out : Fir.Wasm.Module}
    {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved (ClosureMatches dispatch) IsClosureMatch out c ρ)
    {op : RuntimeOp} (hOp : IsClosureMatch op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, made, _⟩
  · rw [same]; simp [Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]
  · rw [closureMatch_calls made]; simp [Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]

theorem closureMatch_not_cacheSet :
    ∀ op, IsClosureMatch op → ResidentCache.isCacheSet op = false := by
  intro op hOp
  obtain ⟨_, _, _, rfl⟩ := isClosureMatch_iff.mp hOp
  rfl

end ClosureMatchSection

end FirTalos.Binary.HelperStays

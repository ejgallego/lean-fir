import FirTalos.Binary.ClosureBatch

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code Free Front Placed Falls Layout bind_ok regl reglOne slots)
open FirTalos.Binary.NonAllocatingCoreContract

open private applyStep
  from Fir.Wasm.Emit.ResidentLinker
open private ClosureApplicationGlobals ClosureApplicationGlobals.mk
  ClosureApplicationGlobals.object ClosureApplicationGlobals.remaining
  isClosureApplicationOperation installClosureApplicationGlobals closureProjectionSuffix?
  closureHeapBody requireActiveClosureApplication clearClosureApplication finishClosureProjection
  closureProjectionFunction equalsConst loadFlags RuntimeBinding.mk RuntimeBinding.name
  validateInput validateOutput
  from Fir.Wasm.Emit.ResidentRuntime

open private calls_append regl_append regl_noGlobals array_mapM_mem_exists noTailCall_of_calls_ne
  runtime_batch_puts_rooted closureHeapBody_noGlobals closureHeapBody_calls
  from FirTalos.Binary.ClosureBatch

/-! ## `.closureProj` `OperationCode` placement -/

section ClosureProjSection

/-- Supported `.closureProj` runtime operations. -/
def IsClosureProj (op : RuntimeOp) : Prop :=
  ResidentRuntime.supportsClosureProjection op = true

/-- The code for `.closureProj` calls `closureProjectionFunction` with
application ownership enabled. -/
def ClosureProjs : Maker := fun op p f =>
  ∃ fn arity fixed index result objGlobal remGlobal recycle,
    op = .closureProj fn arity fixed index result ∧
    closureProjectionFunction (ClosureApplicationGlobals.mk objGlobal remGlobal) true
      index result recycle = .ok f ∧
    p = [.call (.declaration f.name)]

/-- Closure projection code with facts about the physical application globals
and whether the installed allocator recycle helper is available. -/
def ClosureProjsWith (P : Nat → Nat → Bool → Prop) : Maker := fun op p f =>
  ∃ fn arity fixed index result objGlobal remGlobal recycle,
    op = .closureProj fn arity fixed index result ∧
    closureProjectionFunction (ClosureApplicationGlobals.mk objGlobal remGlobal) true
      index result recycle = .ok f ∧
    P objGlobal remGlobal recycle ∧
    p = [.call (.declaration f.name)]

/-- Compatibility predicate for clients that only track the two globals. -/
def ClosureProjsAt (P : Nat → Nat → Prop) : Maker :=
  ClosureProjsWith (fun objGlobal remGlobal _ => P objGlobal remGlobal)

theorem closureProjsWith_forget {P : Nat → Nat → Bool → Prop} {op : RuntimeOp}
    {p : List Instruction} {f : Function} (h : ClosureProjsWith P op p f) :
    ClosureProjs op p f := by
  obtain ⟨fn, arity, fixed, index, result, obj, rem, recycle, eq, emit, _, code⟩ := h
  exact ⟨fn, arity, fixed, index, result, obj, rem, recycle, eq, emit, code⟩

theorem closureProjsWith_calls {P : Nat → Nat → Bool → Prop} {op : RuntimeOp}
    {p : List Instruction} {f : Function} (h : ClosureProjsWith P op p f) :
    p = [.call (.declaration f.name)] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, code⟩ := h
  exact code

theorem isClosureProj_iff {op : RuntimeOp} :
    IsClosureProj op ↔
      ∃ fn arity fixed index result,
        op = .closureProj fn arity fixed index result ∧
        (closureProjectionSuffix? result).isSome = true := by
  unfold IsClosureProj ResidentRuntime.supportsClosureProjection
    ResidentRuntime.closureProjectionName? ResidentRuntime.closureProjectionCoordinate?
  cases op with
  | closureProj fn arity fixed index result =>
    cases hSuf : closureProjectionSuffix? result with
    | none => simp [hSuf]
    | some s => simp [hSuf]
  | _ => simp

private theorem closureProjectionName_prefix {index : Nat} {result : AbiKind} {name : Name}
    (h : closureProjectionName? (.closureProj `resident (index + 2) (index + 1) index result) = some name) :
    ∃ tail, name = .str .anonymous ("fir_cproj_" ++ tail) := by
  unfold closureProjectionName? closureProjectionCoordinate? at h
  cases hSuf : closureProjectionSuffix? result with
  | none => simp [hSuf] at h
  | some s =>
    simp only [hSuf, Option.isSome_some, ↓reduceIte, Bind.bind, Option.bind,
      pure, Option.some.injEq] at h
    subst h
    refine ⟨toString index ++ "_" ++ toString s, ?_⟩
    simp only [Name.mkSimple]
    congr 1

private theorem closureProj_name_helper_free {name : Name} {tail : String}
    (h : name = .str .anonymous ("fir_cproj_" ++ tail)) :
    isHelper name = true ∧ Free name ∧ name ≠ ResidentAllocator.recycleName := by
  subst h
  have hUnder : Under "fir_cproj_" (Name.str .anonymous ("fir_cproj_" ++ tail)) = true := by
    unfold Under
    rw [List.isPrefixOf_iff_prefix, String.toList_append]
    exact ⟨tail.toList, rfl⟩
  have hHelp : isHelper (Name.str .anonymous ("fir_cproj_" ++ tail)) = true :=
    FirTalos.Binary.HelperStays.Under.helper hUnder (by decide +kernel) (by decide +kernel)
  have hFree : Free (Name.str .anonymous ("fir_cproj_" ++ tail)) :=
    FirTalos.Binary.HelperStays.Under.free hUnder (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hNeRec : Name.str .anonymous ("fir_cproj_" ++ tail) ≠ ResidentAllocator.recycleName := by
    intro hEq
    have hStr : "fir_cproj_" ++ tail = "fir_heap_recycle" := by
      change Name.str .anonymous ("fir_cproj_" ++ tail) =
        Name.str .anonymous "fir_heap_recycle" at hEq
      injection hEq
    have hPre := congrArg (fun s : String => s.toList.take 10) hStr
    simp [String.toList_append] at hPre
  exact ⟨hHelp, hFree, hNeRec⟩

private theorem canonicalClosureApplicationRelease_noGlobals (recycle : Bool) :
    NoGlobals (canonicalClosureApplicationRelease recycle) := by
  cases recycle <;> simp [canonicalClosureApplicationRelease, NoGlobals, NoGlobalsOne]

private theorem canonicalClosureApplicationRelease_calls (recycle : Bool) :
    Calls (fun n => recycle = true ∧ n = ResidentAllocator.recycleName)
      (canonicalClosureApplicationRelease recycle) := by
  cases recycle <;>
    simp [canonicalClosureApplicationRelease, Calls, CallsOne,
      releasedBlockRecyclerName, ResidentAllocator.recycleName]

private theorem finishClosureProjection_calls (globals : ClosureApplicationGlobals) (recycle : Bool) :
    Calls (fun n => recycle = true ∧ n = ResidentAllocator.recycleName)
      (finishClosureProjection globals recycle) := by
  unfold finishClosureProjection clearClosureApplication loadFlags equalsConst
  have hRel := canonicalClosureApplicationRelease_calls recycle
  simp [Calls, CallsOne, hRel]

theorem closureProjectionFunction_facts {globals : ClosureApplicationGlobals}
    {index : Nat} {result : AbiKind} {recycle : Bool} {f : Function}
    (h : closureProjectionFunction globals true index result recycle = .ok f) :
    isHelper f.name = true ∧
    Free f.name ∧
    Calls (fun n => recycle = true ∧ n = ResidentAllocator.recycleName) f.body ∧
    Settled f ∧
    f.body ≠ [] ∧
    f.name ≠ ResidentAllocator.recycleName := by
  unfold closureProjectionFunction at h
  dsimp only at h
  cases hName : closureProjectionName? (.closureProj `resident (index + 2) (index + 1) index result) with
  | none => rw [hName] at h; cases h
  | some name =>
    rw [hName] at h
    obtain ⟨off, _, hOk⟩ := bind_ok h
    cases hOk
    obtain ⟨tail, hPre⟩ := closureProjectionName_prefix hName
    obtain ⟨hHelp, hFree, hNeRec⟩ := closureProj_name_helper_free hPre
    have hLoadCalls : Calls (fun n => recycle = true ∧ n = ResidentAllocator.recycleName)
        (([.localGet objectParam] ++
          match result.valueType with
          | .i32 => [.i32Load result off]
          | .i64 => [.i64Load result off]
          | .f32 => [.i32Load .uint32 off, .f32ReinterpretI32 .float32]
          | .f64 => [.i64Load .uint64 off, .f64ReinterpretI64 .float]) ++
        [.localSet resultLocal]) := by
      cases result.valueType <;> simp [Calls, CallsOne]
    have hReqCalls : Calls (fun n => recycle = true ∧ n = ResidentAllocator.recycleName)
        (requireActiveClosureApplication globals) := by
      simp [requireActiveClosureApplication, equalsConst, Calls, CallsOne]
    have hBodyCalls : Calls (fun n => recycle = true ∧ n = ResidentAllocator.recycleName)
        (requireActiveClosureApplication globals ++
          closureHeapBody
            (([.localGet objectParam] ++
              match result.valueType with
              | .i32 => [.i32Load result off]
              | .i64 => [.i64Load result off]
              | .f32 => [.i32Load .uint32 off, .f32ReinterpretI32 .float32]
              | .f64 => [.i64Load .uint64 off, .f64ReinterpretI64 .float]) ++
            [.localSet resultLocal]) ++
          finishClosureProjection globals recycle ++
          [.localGet resultLocal, .ret]) := by
      refine calls_append (calls_append (calls_append hReqCalls
        (closureHeapBody_calls hLoadCalls)) (finishClosureProjection_calls globals recycle))
        (by simp [Calls, CallsOne])
    have hHelpCalls : Calls (fun n => isHelper n = true)
        (requireActiveClosureApplication globals ++
          closureHeapBody
            (([.localGet objectParam] ++
              match result.valueType with
              | .i32 => [.i32Load result off]
              | .i64 => [.i64Load result off]
              | .f32 => [.i32Load .uint32 off, .f32ReinterpretI32 .float32]
              | .f64 => [.i64Load .uint64 off, .f64ReinterpretI64 .float]) ++
            [.localSet resultLocal]) ++
          finishClosureProjection globals recycle ++
          [.localGet resultLocal, .ret]) :=
      hBodyCalls.imp (fun n hn => by rw [hn.2]; decide +kernel) _
    have hSettled : Settled {
        name := name
        params := #[(objectParam, .tobject)]
        results := #[result]
        locals := #[(resultLocal, result)]
        body := requireActiveClosureApplication globals ++
          closureHeapBody
            (([.localGet objectParam] ++
              match result.valueType with
              | .i32 => [.i32Load result off]
              | .i64 => [.i64Load result off]
              | .f32 => [.i32Load .uint32 off, .f32ReinterpretI32 .float32]
              | .f64 => [.i64Load .uint64 off, .f64ReinterpretI64 .float]) ++
            [.localSet resultLocal]) ++
          finishClosureProjection globals recycle ++
          [.localGet resultLocal, .ret] } := by
      refine ⟨hFree.1, hHelpCalls, ?_⟩
      exact noTailCall_of_calls_ne hBodyCalls (fun n hn => by rw [hn.2]; exact hNeRec.symm)
    exact ⟨hHelp, hFree, hBodyCalls, hSettled, by simp [requireActiveClosureApplication], hNeRec⟩

private theorem closureProjectionFunction_name {globals : ClosureApplicationGlobals}
    {op : RuntimeOp} {index : Nat} {result : AbiKind} {recycle : Bool} {name : Name} {f : Function}
    (hCoord : closureProjectionCoordinate? op = some (index, result))
    (hName : closureProjectionName? op = some name)
    (hFn : closureProjectionFunction globals true index result recycle = .ok f) :
    f.name = name := by
  unfold closureProjectionName? at hName
  rw [hCoord] at hName
  cases hSuf : closureProjectionSuffix? result with
  | none => simp [hSuf] at hName
  | some s =>
    simp only [hSuf, Bind.bind, Option.bind, pure, Option.some.injEq] at hName
    unfold closureProjectionFunction at hFn
    dsimp only at hFn
    have hProbe : closureProjectionName? (.closureProj `resident (index + 2) (index + 1) index result) =
        some name := by
      unfold closureProjectionName? closureProjectionCoordinate?
      simp only [hSuf, Option.isSome_some, ↓reduceIte, Bind.bind, Option.bind,
        pure, Option.some.injEq]
      simpa [Nat.toString_eq_repr, String.append_assoc] using hName
    rw [hProbe] at hFn
    obtain ⟨_, _, hOk⟩ := bind_ok hFn
    cases hOk; rfl

/-- Global remapping `regl ρ` commutes directly with `closureProjectionFunction`,
mapping `(objGlobal, remGlobal)` to `(ρ objGlobal, ρ remGlobal)`. -/
theorem closureProjectionFunction_regl_ok {objGlobal remGlobal index : Nat}
    {result : AbiKind} {recycle : Bool} {f : Function} (ρ : Nat → Nat)
    (h : closureProjectionFunction (ClosureApplicationGlobals.mk objGlobal remGlobal) true
      index result recycle = .ok f) :
    closureProjectionFunction (ClosureApplicationGlobals.mk (ρ objGlobal) (ρ remGlobal)) true
      index result recycle = .ok { f with body := regl ρ f.body } := by
  unfold closureProjectionFunction at h ⊢
  dsimp only at h ⊢
  cases hName : closureProjectionName? (.closureProj `resident (index + 2) (index + 1) index result) with
  | none => rw [hName] at h; cases h
  | some name =>
    rw [hName] at h
    obtain ⟨off, hOff, hOk⟩ := bind_ok h
    rw [hOff]
    cases hOk
    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Function.mk.injEq, true_and]
    have hReq : regl ρ (requireActiveClosureApplication (ClosureApplicationGlobals.mk objGlobal remGlobal)) =
        requireActiveClosureApplication (ClosureApplicationGlobals.mk (ρ objGlobal) (ρ remGlobal)) := by
      simp [requireActiveClosureApplication, equalsConst, regl, reglOne]
    have hLoadNoG : NoGlobals (([.localGet objectParam] ++
          match result.valueType with
          | .i32 => [.i32Load result off]
          | .i64 => [.i64Load result off]
          | .f32 => [.i32Load .uint32 off, .f32ReinterpretI32 .float32]
          | .f64 => [.i64Load .uint64 off, .f64ReinterpretI64 .float]) ++
        [.localSet resultLocal]) := by
      cases result.valueType <;> simp [NoGlobals, NoGlobalsOne]
    have hHeap : regl ρ (closureHeapBody
        (([.localGet objectParam] ++
          match result.valueType with
          | .i32 => [.i32Load result off]
          | .i64 => [.i64Load result off]
          | .f32 => [.i32Load .uint32 off, .f32ReinterpretI32 .float32]
          | .f64 => [.i64Load .uint64 off, .f64ReinterpretI64 .float]) ++
        [.localSet resultLocal])) =
        closureHeapBody
        (([.localGet objectParam] ++
          match result.valueType with
          | .i32 => [.i32Load result off]
          | .i64 => [.i64Load result off]
          | .f32 => [.i32Load .uint32 off, .f32ReinterpretI32 .float32]
          | .f64 => [.i64Load .uint64 off, .f64ReinterpretI64 .float]) ++
        [.localSet resultLocal]) :=
      regl_noGlobals ρ (closureHeapBody_noGlobals hLoadNoG)
    have hFin : regl ρ (finishClosureProjection (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle) =
        finishClosureProjection (ClosureApplicationGlobals.mk (ρ objGlobal) (ρ remGlobal)) recycle := by
      have hRel : regl ρ (canonicalClosureApplicationRelease recycle) =
          canonicalClosureApplicationRelease recycle :=
        regl_noGlobals ρ (canonicalClosureApplicationRelease_noGlobals recycle)
      unfold finishClosureProjection clearClosureApplication loadFlags equalsConst
      simp only [List.cons_append, List.nil_append, regl, reglOne, hRel]
    have hRet : regl ρ [.localGet resultLocal, .ret] = [.localGet resultLocal, .ret] := by
      simp [regl, reglOne]
    simp only [ite_true, regl_append, hReq, hFin, hRet]
    simp only [List.append_assoc]
    congr 1
    congr 1
    exact hHeap.symm

private theorem closureProj_puts_at {G : Maker} {op : RuntimeOp}
    {m : Fir.Wasm.Module}
    (post : HelperExports.Post (fun out => Puts G op m.functions out.functions)
      (applyStep false .closureProjections m)) :
    DoesAt G op .closureProjections m := by
  intro out ok
  obtain ⟨p, stands, blocks⟩ := post out ok
  refine ⟨p, stands, fun i f at_ cells => ?_⟩
  obtain ⟨g, there, _, placed⟩ := blocks i f at_ cells
  exact ⟨g, there, placed⟩

theorem closureProj_does_with {P : Nat → Nat → Bool → Prop} {op : RuntimeOp}
    (hOp : IsClosureProj op) (m : Fir.Wasm.Module)
    (slots : P (m.cacheGlobalCount + m.globals.size)
      (m.cacheGlobalCount + m.globals.size + 1)
      (m.functions.any (·.name == releasedBlockRecyclerName))) :
    DoesAt (ClosureProjsWith P) op .closureProjections m := by
  obtain ⟨fn, arity, fixed, index, result, rfl, _⟩ := isClosureProj_iff.mp hOp
  apply closureProj_puts_at
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentRuntime.internalizeClosureProjections
  simp only [validateInput, validateOutput, Bool.false_eq_true, ite_false,
    Bind.bind, Except.bind, pure, Except.pure]
  let hasApp := m.runtimeOperations.any isClosureApplicationOperation = true
  let pair := if hasApp then installClosureApplicationGlobals m
    else (m, ClosureApplicationGlobals.mk 0 1)
  have hFnsEq : pair.1.functions = m.functions := by
    dsimp only [pair, installClosureApplicationGlobals]
    split <;> rfl
  post
  rename_i _ bs hBs _ resultMod hUnch
  rw [← hFnsEq]
  refine runtime_batch_puts_rooted (G := ClosureProjsWith P)
    (op := .closureProj fn arity fixed index result) bs pair.1 (fun b hb hbOp => ?_) resultMod hUnch
  · obtain ⟨op', hMemOp, hMkB⟩ := array_mapM_mem_exists hBs b hb
    cases hN : closureProjectionName? op' with
    | none => rw [hN] at hMkB; cases hMkB
    | some name =>
      rw [hN] at hMkB
      cases hC : closureProjectionCoordinate? op' with
      | none => rw [hC] at hMkB; cases hMkB
      | some coord =>
        rw [hC] at hMkB
        obtain ⟨f, hFn, hEq⟩ := bind_ok hMkB
        cases hEq
        change op' = .closureProj fn arity fixed index result at hbOp
        subst hbOp
        have hCoordEq : coord = (index, result) := by
          unfold closureProjectionCoordinate? at hC
          split at hC
          · exact (Option.some.inj hC).symm
          · cases hC; rfl
        subst hCoordEq
        have hFName : f.name = name := closureProjectionFunction_name hC hN hFn
        have hPairRuntime : pair.1.runtimeOperations = m.runtimeOperations := by
          by_cases hHasApp : hasApp <;>
            simp [pair, hHasApp, installClosureApplicationGlobals]
        have hMemRuntime : .closureProj fn arity fixed index result ∈ m.runtimeOperations := by
          have hMemFiltered := (Array.mem_filter.mp hMemOp).1
          rw [hPairRuntime] at hMemFiltered
          exact hMemFiltered
        have hAnyApp : m.runtimeOperations.any isClosureApplicationOperation = true :=
          Array.any_eq_true'.mpr ⟨.closureProj fn arity fixed index result, hMemRuntime, rfl⟩
        have hSlots : P (ClosureApplicationGlobals.object pair.2)
            (ClosureApplicationGlobals.remaining pair.2)
            (pair.1.functions.any (·.name == releasedBlockRecyclerName)) := by
          have hHasApp : hasApp := hAnyApp
          simp only [pair]
          rw [ite_eq_left hHasApp]
          simp only [installClosureApplicationGlobals]
          exact slots
        obtain ⟨hHelp, _, hCalls, hSet, hReal, _⟩ := closureProjectionFunction_facts hFn
        refine ⟨hFName, ⟨fn, arity, fixed, index, result,
            ClosureApplicationGlobals.object pair.2, ClosureApplicationGlobals.remaining pair.2,
            pair.1.functions.any (·.name == releasedBlockRecyclerName), rfl, hFn, hSlots, rfl⟩,
          fun outFns hNames hMemF => ?_⟩
        refine ⟨⟨f, hMemF, .refl _⟩, hSet, ?_, hHelp, hReal⟩
        refine hCalls.imp (fun n hn => ?_) _
        obtain ⟨hAny, rfl⟩ := hn
        obtain ⟨g, hGMem, hGName⟩ := Array.any_eq_true'.mp hAny
        obtain ⟨h, hHMem, hHName⟩ := hNames g hGMem
        exact ⟨h, hHMem, hHName.trans (beq_iff_eq.mp hGName)⟩

theorem closureProj_does_at {P : Nat → Nat → Prop} {op : RuntimeOp}
    (hOp : IsClosureProj op) (m : Fir.Wasm.Module)
    (slots : P (m.cacheGlobalCount + m.globals.size)
      (m.cacheGlobalCount + m.globals.size + 1)) :
    DoesAt (ClosureProjsAt P) op .closureProjections m := by
  exact closureProj_does_with (P := fun obj rem _ => P obj rem) hOp m slots

theorem closureProj_does {op : RuntimeOp} (hOp : IsClosureProj op) :
    Does ClosureProjs op .closureProjections := by
  intro m
  apply (closureProj_does_at (P := fun _ _ => True) hOp _ (by trivial)).mono
  intro p f made
  obtain ⟨fn, arity, fixed, index, result, objGlobal, remGlobal, recycle,
    hOp, hFn, _, hCode⟩ := made
  exact ⟨fn, arity, fixed, index, result, objGlobal, remGlobal, recycle,
    hOp, hFn, hCode⟩

theorem closureProj_known (s : ResidentLinker.Step) : Known ClosureProjs IsClosureProj s := by
  intro plain op hOp
  by_cases own : s = .closureProjections
  · rw [own]; exact closureProj_does hOp
  · refine .other plain ?_
    obtain ⟨_, _, _, _, _, rfl, _⟩ := isClosureProj_iff.mp hOp
    cases s <;> first | rfl | exact absurd rfl own

theorem closureProj_free : ∀ op p f, IsClosureProj op → ClosureProjs op p f → Free f.name := by
  rintro op p f _ ⟨_, _, _, _, _, _, _, _, _, hFn, _⟩
  exact (closureProjectionFunction_facts hFn).2.1

theorem closureProj_calls {op : RuntimeOp} {p : List Instruction} {f : Function}
    (made : ClosureProjs op p f) : p = [.call (.declaration f.name)] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := made
  exact call

theorem closureProj_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved ClosureProjs IsClosureProj out c ρ)
    {op : RuntimeOp} (hOp : IsClosureProj op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, made, _⟩
  · rw [same]; simp [Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]
  · rw [closureProj_calls made]; simp [Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]

theorem closureProj_not_cacheSet : ∀ op, IsClosureProj op → ResidentCache.isCacheSet op = false := by
  intro op hOp
  obtain ⟨_, _, _, _, _, rfl, _⟩ := isClosureProj_iff.mp hOp
  rfl

end ClosureProjSection

end FirTalos.Binary.HelperStays

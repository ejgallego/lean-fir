import FirTalos.Binary.MarkerLoopCode

/-!
# The marker of a binary marks

The function that the linker makes of the generated marker, with or without the loop, does what `Marks` records.
-/

set_option autoImplicit false
namespace FirTalos.MarkerLoop
open Lean (FVarId Name)
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ResidentArrayReads
open Fir.Wasm.Concrete.SpecHeap
open FirTalos.ResidentMark
open Fir.Wasm.Emit (TailCall.rewriteFunction)
open FirTalos.TailCallRefinement (instructions_restartInstructions wasmParamSets wasmLocalInits wasmZeroValue LabelFreshIn
  instructions_eq_of_same_tables)

open private markPersistentName markPersistentFunction descriptorBody ownedBody liveBody alignedBody
  canonicalFreedBody opaqueBody descriptorOwnedFields markCaptureChild markSlots equalsConst trapWhenTrue requireTrue
  u32 constructorLoop arrayLoop objectParam addressLocal flagsLocal kindLocal countLocal captureCountLocal
  descriptorLocal allocationBytesLocal allocationEndLocal cursorLocal indexLocal from Fir.Wasm.Emit.ResidentCache
open private rewriteInstructions rewriteInstruction restartInstructions freshLoopLabel containsDirectSelfTailCall
  functionBodyFallsThrough localsNeedingInitialization containsFVar from Fir.Wasm.Emit.TailCall

/-! ## The rewriting, one instruction at a time -/

section
variable {sm : Fir.Wasm.Module} {f g : Function} {self : Nat} {shapes : Array (Array AbiKind)} {inits : Wasm.Program}

theorem owned_loop (name : f.name = markPersistentName) (vars : Vars g)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (again : ∀ d, FirTalos.instructions sm g (ctx f d) (restartInstructions f (freshLoopLabel f)) = .ok (restart inits d))
    {body : List Instruction} (emitted : ownedBody shapes = .ok body) (d : Nat) :
    FirTalos.instructions sm g (ctx f d) (rwr f body) = .ok (childrenLoop self inits d shapes.toList) := by
  unfold ownedBody at emitted
  cases shaped : descriptorBody shapes 0 with
  | error e => simp [shaped, Bind.bind, Except.bind] at emitted
  | ok cases_ =>
    simp only [shaped, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
    subst emitted
    have slots (loop : FVarId) (labels : FirTalos.LabelContext) :
        FirTalos.instructions sm g labels (rwr f (markSlots loop)) = .ok (slotsProgram self) := by
      rw [slots_same]
      exact slots_adapted loop ((vars _).trans address_at) ((vars _).trans count_at) ((vars _).trans cursor_at) ((vars _).trans index_at) call labels
    have closures := shapes_loop (sm := sm) (g := g) (self := self) name vars call again shapes.size 0 rfl shaped (d + 2)
    have test (code : UInt32) (labels : FirTalos.LabelContext) :
        FirTalos.instructions sm g labels ([.localGet kindLocal] ++ equalsConst .uint32 code) =
          .ok [.localGet 3, .const code, .eq] := by
      simp only [equalsConst, List.cons_append, List.nil_append, FirTalos.instructions, FirTalos.instruction, vars, kind_at,
        Bind.bind, Except.bind, pure, Except.pure]
    have plain (code : UInt32) : ∀ i ∈ [Instruction.localGet kindLocal] ++ equalsConst .uint32 code, Plain f i := by
      simp only [equalsConst, List.cons_append, List.nil_append]
      plain_list
    have marker (labels : FirTalos.LabelContext) :
        FirTalos.instructions sm g labels ([.localGet addressLocal, .i32Load .uint32 (u32 headerAux0Offset)] ++
          equalsConst .uint32 Fir.Wasm.Emit.ResidentContainerLayout.arrayMarker) =
          .ok [.localGet 1, .load32 (UInt32.ofNat (4 * 4)), .const residentArrayMarker, .eq] := by
      rw [marker_eq]
      simp only [equalsConst, u32, headerAux0Offset, List.cons_append, List.nil_append, FirTalos.instructions,
        FirTalos.instruction, vars, address_at, Bind.bind, Except.bind, pure, Except.pure]
    have arrays (labels : FirTalos.LabelContext) : FirTalos.instructions sm g labels (rwr f opaqueBody) =
        .ok ([.localGet 1, .load32 (UInt32.ofNat (4 * 4)), .const residentArrayMarker, .eq] ++
          [.iff 0 0 (slotsProgram self) [.ret]]) := by
      unfold opaqueBody
      refine adapt_branch ?_ (marker _) (slots _ _) ret_adapted
      simp only [equalsConst, List.cons_append, List.nil_append]
      plain_list
    exact adapt_branch (plain _) (test _ _) (slots _ _)
      (adapt_branch (plain _) (test _ _) closures (adapt_branch (plain _) (test _ _) (arrays _) ret_adapted))

theorem live_loop (name : f.name = markPersistentName) (vars : Vars g)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (again : ∀ d, FirTalos.instructions sm g (ctx f d) (restartInstructions f (freshLoopLabel f)) = .ok (restart inits d))
    {body : List Instruction} (emitted : liveBody shapes = .ok body) (d : Nat) :
    FirTalos.instructions sm g (ctx f d) (rwr f body) = .ok (liveLoop self inits d shapes.toList) := by
  unfold liveBody at emitted
  cases owned : ownedBody shapes with
  | error e => simp [owned, Bind.bind, Except.bind] at emitted
  | ok own =>
    simp only [owned, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
    subst emitted
    refine adapt_branch (a := [.localGet 2, .const persistentFlag, .and, .const persistentFlag, .eq]) ?_ ?_ ret_adapted
      (adapt_append ?_ (update_vars vars _) (owned_loop (self := self) name vars call again owned (d + 1)))
    · simp only [equalsConst, List.cons_append, List.nil_append]
      plain_list
    · simp only [equalsConst, List.cons_append, List.nil_append, FirTalos.instructions, FirTalos.instruction, vars,
        flags_at, Bind.bind, Except.bind, pure, Except.pure]
    · simp only [requireTrue, equalsConst, List.cons_append, List.nil_append]
      plain_list

/-- The function of the binary, up to the code for a dead object and what follows the loop. The last pass runs on a copy `h`
of the marker whose locals can have other kinds. -/
theorem mark_loop_kinds {tf : Wasm.Function} {h : Function} (emitted : markPersistentFunction shapes = .ok f)
    (sameName : h.name = f.name) (sameParams : h.params = f.params) (sameBody : h.body = f.body)
    (sameLocals : h.locals.toList.map (·.1) = f.locals.toList.map (·.1))
    (tail : containsDirectSelfTailCall h h.body = true)
    (adapted : FirTalos.function sm (TailCall.rewriteFunction h).1 = .ok tf)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self) :
    ∃ dead extra, tf.body = .loop 0 0 (markLoop self (wasmLocalInits h) shapes.toList dead ++ extra) ::
      FirTalos.functionTerminal sm (TailCall.rewriteFunction h).1 := by
  obtain ⟨aligned, alignedOk, source, vars, params, _⟩ := emitted_shape emitted
  have name : h.name = markPersistentName := sameName.trans (emitted_name emitted)
  have first : (h.params.toList ++ h.locals.toList).map (·.1) = names.map (·.1) := by
    rw [← vars, List.map_append, List.map_append, sameParams, sameLocals]
  have hvars : Vars h := findFVar_congr _ _ first
  have nodup : ((h.params ++ h.locals).toList.map (·.1.name)).Nodup := by
    have := congrArg (List.map (·.name)) first
    rw [List.map_map, List.map_map] at this
    rw [Array.toList_append, show List.map (fun x : FVarId × AbiKind => x.1.name) (h.params.toList ++ h.locals.toList) =
      List.map (fun x : FVarId × AbiKind => x.1.name) names from this]
    exact names_nodup
  obtain ⟨extraSource, eq⟩ := rewritten_body tail
  rw [eq] at adapted ⊢
  generalize gdef : ({ h with body := [.loop (freshLoopLabel h) (rwr h h.body ++ extraSource)] } : Function) = g at adapted ⊢
  have gvars : Vars g := by rw [← gdef]; exact hvars
  have again := fun d => restart_adapted (sm := sm) (g := g) nodup (sameParams ▸ params) (by rw [← gdef]) (by rw [← gdef]) d
  obtain ⟨body, bodyOk, whole⟩ := FirTalos.Correctness.function_preserves_body adapted
  rw [show g.body = [.loop (freshLoopLabel h) (rwr h h.body ++ extraSource)] by rw [← gdef]] at bodyOk
  obtain ⟨inner, innerOk, rfl⟩ := loop_inv bodyOk
  obtain ⟨main, extra, mainOk, _, rfl⟩ := append_inv innerOk
  unfold alignedBody at alignedOk
  cases lived : liveBody shapes with
  | error e => simp [lived, Bind.bind, Except.bind] at alignedOk
  | ok live =>
    simp only [lived, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at alignedOk
    subst alignedOk
    have liveOk := live_loop (sm := sm) (self := self) name gvars call again lived 3
    rw [sameBody, source, outer] at mainOk
    obtain ⟨p1, r1, p2, e1, d1, b1, rfl⟩ := inv_branch (by plain_list) mainOk
    obtain ⟨p3, r3, p4, e3, d3, b3, rfl⟩ := inv_branch (by plain_list) b1
    obtain ⟨p5, _, e5, b5, rfl⟩ := inv_append (by simp only [trapWhenTrue, List.cons_append, List.nil_append]; plain_list) b3
    obtain ⟨p6, p7, p8, e6, e7, b7, rfl⟩ :=
      inv_branch (by simp only [equalsConst, List.cons_append, List.nil_append]; plain_list) b5
    obtain ⟨p9, dead, e9, _, rfl⟩ := inv_append (by plain_list) b7
    refine ⟨dead, extra, ?_⟩
    cases e7.symm.trans liveOk
    cases d1.symm.trans ret_adapted
    cases d3.symm.trans ret_adapted
    simp only [trapWhenTrue, equalsConst, List.cons_append, List.nil_append, FirTalos.instructions,
      FirTalos.instruction, gvars, object_at, address_at, flags_at, kind_at, Bind.bind, Except.bind, pure,
      Except.pure, Except.ok.injEq] at e1 e3 e5 e6 e9
    subst e1 e3 e5 e6 e9
    rw [whole]
    rfl

theorem mark_loop {tf : Wasm.Function} (emitted : markPersistentFunction shapes = .ok f)
    (tail : containsDirectSelfTailCall f f.body = true)
    (adapted : FirTalos.function sm (TailCall.rewriteFunction f).1 = .ok tf)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self) :
    ∃ dead extra, tf.body = .loop 0 0 (markLoop self (wasmLocalInits f) shapes.toList dead ++ extra) ::
      FirTalos.functionTerminal sm (TailCall.rewriteFunction f).1 :=
  mark_loop_kinds emitted rfl rfl rfl rfl tail adapted call
end

/-! ## Both forms -/

section
variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host} {st : Wasm.Store host}

/-- **The marker of a binary marks.** `mark_runs` for the function that the linker's last pass makes of the marker. -/
theorem marker_runs {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {self : Nat} {tables : ClosureTables}
    {s t : MemoryState} {a : Word32}
    (emitted : markPersistentFunction tables.descriptors = .ok f)
    (adapted : FirTalos.function sm (TailCall.rewriteFunction f).1 = .ok tf)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (notImport : module.imports[self]? = none)
    (found : module.funcs[self - module.imports.length]? = some tf)
    (marks : Marks tables s a t) : Visits module env self st s a t := by
  cases tail : containsDirectSelfTailCall f f.body with
  | false =>
    rw [rewritten_same tail] at adapted
    exact mark_runs emitted adapted call notImport found marks
  | true =>
    obtain ⟨dead, extra, body⟩ := mark_loop emitted tail adapted call
    obtain ⟨extraSource, eq⟩ := rewritten_body tail
    rw [eq] at adapted
    obtain ⟨_, _, _, vars, p, r, l⟩ := emitted_shape emitted
    obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
    have params : tf.params.length = 1 := by rw [paramsEq]; simpa using p
    have results : tf.results.length = 0 := by rw [resultsEq]; simpa using r
    have locals_ : tf.locals.map Wasm.ValueType.zero = List.replicate 10 (.i32 0) := by
      rw [localsEq, show f.locals.toList.map _ = (f.locals.toList.map (·.2)).map _ from (List.map_map ..).symm, l]; rfl
    have ten : f.locals.size = 10 := by simpa using congrArg List.length l
    have reset : Resets (wasmLocalInits f) := resets_of_uint32 f p ten fun j fvar kind look => by
      have mem : kind ∈ f.locals.toList.map (·.2) :=
        List.mem_map.mpr ⟨(fvar, kind), Array.mem_toList_iff.mpr (Array.mem_of_getElem? look), rfl⟩
      rw [l] at mem
      exact List.eq_of_mem_replicate mem
    exact loop_runs reset notImport found params results locals_ body marks
end

end FirTalos.MarkerLoop

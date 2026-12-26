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
open FirTalos.ResidentIncrement (SameTail)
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

theorem owned_loop (name : f.name = markPersistentName) (vars : g.params.toList ++ g.locals.toList = names)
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
      exact slots_adapted loop (vars ▸ address_at) (vars ▸ count_at) (vars ▸ cursor_at) (vars ▸ index_at) call labels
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

theorem live_loop (name : f.name = markPersistentName) (vars : g.params.toList ++ g.locals.toList = names)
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
      (adapt_append ?_ (update_adapted vars _) (owned_loop (self := self) name vars call again owned (d + 1)))
    · simp only [equalsConst, List.cons_append, List.nil_append]
      plain_list
    · simp only [equalsConst, List.cons_append, List.nil_append, FirTalos.instructions, FirTalos.instruction, vars,
        flags_at, Bind.bind, Except.bind, pure, Except.pure]
    · simp only [requireTrue, equalsConst, List.cons_append, List.nil_append]
      plain_list

/-- The function of the binary, up to the code for a dead object and what follows the loop. -/
theorem mark_loop {tf : Wasm.Function} (emitted : markPersistentFunction shapes = .ok f)
    (tail : containsDirectSelfTailCall f f.body = true)
    (adapted : FirTalos.function sm (TailCall.rewriteFunction f).1 = .ok tf)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self) :
    ∃ dead extra, tf.body = .loop 0 0 (markLoop self (wasmLocalInits f) shapes.toList dead ++ extra) ::
      FirTalos.functionTerminal sm (TailCall.rewriteFunction f).1 := by
  obtain ⟨aligned, alignedOk, source, vars, params, _⟩ := emitted_shape emitted
  have name := emitted_name emitted
  obtain ⟨extraSource, eq⟩ := rewritten_body tail
  rw [eq] at adapted ⊢
  generalize gdef : ({ f with body := [.loop (freshLoopLabel f) (rwr f f.body ++ extraSource)] } : Function) = g at adapted ⊢
  have gvars : g.params.toList ++ g.locals.toList = names := by rw [← gdef]; exact vars
  have again := fun d => restart_adapted (sm := sm) (g := g) vars params (by rw [← gdef]) (by rw [← gdef]) d
  obtain ⟨body, bodyOk, whole⟩ := FirTalos.Correctness.function_preserves_body adapted
  rw [show g.body = [.loop (freshLoopLabel f) (rwr f f.body ++ extraSource)] by rw [← gdef]] at bodyOk
  obtain ⟨inner, innerOk, rfl⟩ := loop_inv bodyOk
  obtain ⟨main, extra, mainOk, _, rfl⟩ := append_inv innerOk
  unfold alignedBody at alignedOk
  cases lived : liveBody shapes with
  | error e => simp [lived, Bind.bind, Except.bind] at alignedOk
  | ok live =>
    simp only [lived, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at alignedOk
    subst alignedOk
    have liveOk := live_loop (sm := sm) (self := self) name gvars call again lived 3
    rw [source, outer] at mainOk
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
end

/-! ## Both forms -/

section
variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host} {st : Wasm.Store host}

/-- `mark_runs` for a function with the generated body, whatever follows it. -/
theorem generated_runs {tf : Wasm.Function} {self : Nat} {tables : ClosureTables} {dead after : Wasm.Program}
    {s t : MemoryState} {a : Word32}
    (notImport : module.imports[self]? = none) (found : module.funcs[self - module.imports.length]? = some tf)
    (params : tf.params.length = 1) (results : tf.results.length = 0)
    (locals_ : tf.locals.map Wasm.ValueType.zero = List.replicate 10 (.i32 0))
    (body : tf.body = markProgram self tables.descriptors.toList dead ++ after)
    (marks : Marks tables s a t) : Visits module env self st s a t := by
  -- enter the function, and treat the odd and the zero words
  have enter (s : MemoryState) (a : Word32) (t : MemoryState)
      (small : a.value % 2 = 1 ∨ a.value = 0 → s = t)
      (large : a.value % 2 ≠ 1 → a.value ≠ 0 → ∀ mem (Q : Wasm.Assertion host), Held st s mem →
        Done Q st t → Wasm.wp module (heapProgram self tables.descriptors.toList dead) Q { st with mem := mem }
          ⟨[.i32 (UInt32.ofNat a.value)], List.replicate 10 (.i32 0), []⟩ env) :
      Visits module env self st s a t := by
    intro mem tail rel
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
    have word : (UInt32.ofNat a.value).toNat = a.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
    have finish : Done (FirTalos.Correctness.FunctionBodyPost tf (.i32 (UInt32.ofNat a.value) :: tail)
        (fun final values => values = tail ∧ ∃ mem', final = { st with mem := mem' } ∧ Held st t mem'))
        st t := by
      intro mem' rel'
      simp only [FirTalos.Correctness.FunctionBodyPost, results, Wasm.Function.numParams, params, List.take_zero,
        List.nil_append, List.drop_succ_cons, List.drop_zero]
      exact ⟨trivial, mem', rfl, rel'⟩
    rw [body]
    simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
      List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
    simp only [markProgram, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
      Wasm.wp_and_cons]
    have odd : ((1 : UInt32) &&& UInt32.ofNat a.value) = if a.value % 2 = 1 then 1 else 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, word, Nat.and_comm]
      have : a.value &&& (1 : UInt32).toNat = a.value % 2 := Nat.and_two_pow_sub_one_eq_mod a.value 1
      rw [this]
      split <;> simp <;> omega
    rw [odd]
    refine wp_into (locals := ⟨[.i32 (UInt32.ofNat a.value)], List.replicate 10 (.i32 0), []⟩) finish
      fun R finish => ?_
    by_cases isOdd : a.value % 2 = 1
    · rw [ite_eq_left (c := a.value % 2 = 1) isOdd, ite_eq_left (by decide), Wasm.wp_ret_cons]
      exact finish mem (small (.inl isOdd) ▸ rel)
    rw [ite_eq_right (c := a.value % 2 = 1) isOdd, ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
      List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    refine wp_into (locals := ⟨[.i32 (UInt32.ofNat a.value)], List.replicate 10 (.i32 0), []⟩) finish
      fun R finish => ?_
    by_cases zero : a.value = 0
    · rw [ite_eq_left (c := _ = _) (by rw [zero]; rfl), ite_eq_left (by decide), Wasm.wp_ret_cons]
      exact finish mem (small (.inr zero) ▸ rel)
    rw [ite_eq_right (c := _ = _) (fun e => zero (by rw [← word, e]; rfl)), ite_eq_right (by decide)]
    exact large isOdd zero mem R rel finish
  -- a heap object: read its flags
  have object (s : MemoryState) (a : Word32) (t : MemoryState) (hdr : Header)
      (read : s.readLiveHeader a = .ok hdr) (base : heapBase ≤ a.value) (exact_ : hdr.ExactWords s.memory a)
      (next : ∀ mem (Q : Wasm.Assertion host), Held st s mem →
        HeaderAt mem (UInt32.ofNat a.value) hdr → Done Q st t →
        Wasm.wp module (liveProgram self tables.descriptors.toList) Q { st with mem := mem }
          (frame (UInt32.ofNat a.value) hdr.flags 0 0 0 0 0 0) env) :
      Visits module env self st s a t := by
    obtain ⟨heap, _, live, minimum, _, inside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
    have shape := classify_shape a
    rw [heap] at shape
    obtain ⟨nonzero, even, aligned⟩ := shape
    refine enter s a t (fun no => absurd no (by omega)) fun _ _ mem Q rel done => ?_
    have at_ := headerAt rel.toResidentMemoryRel exact_ (by omega)
    have word : (UInt32.ofNat a.value).toNat = a.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
    have above : ¬ UInt32.ofNat a.value < UInt32.ofNat heapBase := by
      rw [UInt32.lt_iff_toNat_lt, word, show (UInt32.ofNat heapBase).toNat = heapBase from
        UInt32.toNat_ofNat_of_lt' (by decide)]
      exact Nat.not_lt.mpr base
    have low : UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) &&& UInt32.ofNat a.value = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.and_comm, UInt32.toNat_and, word]
      exact (Nat.and_two_pow_sub_one_eq_mod a.value 3).trans aligned
    have flagsLive : liveFlag &&& hdr.flags = liveFlag := by
      unfold Header.flags; rw [live]; cases hdr.persistent <;> decide
    let L : Wasm.Locals := ⟨[.i32 (UInt32.ofNat a.value)], List.replicate 10 (.i32 0), []⟩
    have get (vs : List Wasm.Value) : ({ L with values := vs } : Wasm.Locals).get 0 =
      some (.i32 (UInt32.ofNat a.value)) := rfl
    unfold heapProgram
    show Wasm.wp module _ Q _ { L with values := [] } env
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
    rw [ite_eq_right (c := _ < _) above]
    refine wp_when (locals := L) ?_
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_and_cons]
    rw [low]
    refine wp_when (locals := L) ?_
    rw [Wasm.wp_localGet_cons, get]
    simp only []
    rw [Wasm.wp_const_cons, Wasm.wp_add_cons]
    simp only [UInt32.zero_add]
    rw [Wasm.wp_localSet_cons]
    show Wasm.wp module _ Q _ { frame (UInt32.ofNat a.value) 0 0 0 0 0 0 0 with values := [] } env
    refine wp_field (i := 1) at_ rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ Q _ (frame (UInt32.ofNat a.value) hdr.flags 0 0 0 0 0 0) env
    simp only [Wasm.wp_localGet_cons, show (frame (UInt32.ofNat a.value) hdr.flags 0 0 0 0 0 0).get 2 =
      some (.i32 hdr.flags) from rfl, Wasm.wp_const_cons, Wasm.wp_and_cons, flagsLive, Wasm.wp_eq_cons, ite_true]
    refine wp_into done fun R done => ?_
    rw [ite_eq_left (by decide)]
    exact next mem R rel at_ done
  induction marks with
  | @skip s a word =>
    refine enter s a s (fun _ => rfl) fun even nonzero => ?_
    have shape := classify_shape a
    rcases word with word | word <;> rw [word] at shape
    · exact absurd shape even
    · exact absurd shape nonzero
  | @done s a hdr read base exact_ per =>
    refine object s a s hdr read base exact_ fun mem Q rel at_ done => ?_
    have live := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.1
    have flagsPer : persistentFlag &&& hdr.flags = persistentFlag := by
      unfold Header.flags; rw [live, per]; decide
    unfold liveProgram
    simp only [Wasm.wp_localGet_cons, show (frame (UInt32.ofNat a.value) hdr.flags 0 0 0 0 0 0).get 2 =
      some (.i32 hdr.flags) from rfl, Wasm.wp_const_cons, Wasm.wp_and_cons, flagsPer, Wasm.wp_eq_cons, ite_true]
    refine wp_into done fun R done => ?_
    rw [ite_eq_left (by decide), Wasm.wp_ret_cons]
    exact done mem rel
  | @mark s a hdr n at_ u w read base exact_ counted written slots reads _ visits =>
    refine object s a (u n) hdr read base exact_ fun mem Q rel header done => ?_
    obtain ⟨_, _, live, minimum, _, inside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
    have flags : hdr.flags = liveFlag := by unfold Header.flags; rw [live, counted]; decide
    have word : (UInt32.ofNat a.value).toNat = a.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
    have bound := header.bound
    have fits : (UInt32.ofNat a.value).toNat + headerBytes ≤ UInt32.size := by
      rw [word]; exact Nat.le_trans (by omega) rel.size_le
    have rel' := writeMarked rel.toResidentMemoryRel exact_ live (by omega) written
    have inside (k : Nat) (small : k < 8) : (UInt32.ofNat a.value + UInt32.ofNat (4 * k)).toNat + 4 ≤ mem.pages * wasmPageBytes := by
      unfold headerBytes at fits bound
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (n := 4 * k) (by unfold UInt32.size; omega),
        Nat.mod_eq_of_lt (by unfold UInt32.size at fits; omega)]
      omega
    have rel' : Held st _ _ := ⟨rel', rel.tail.trans ((SameTail.write32 (inside 1 (by decide))).trans
      (SameTail.write32 (by rw [ResidentMemoryRel.write32_pages]; exact inside 2 (by decide))))⟩
    have marker := kept (x := liveFlag + persistentFlag) (y := 0) header fits (k := 4) (by decide) rfl
    rw [flags]
    unfold liveProgram
    simp only [Wasm.wp_localGet_cons, show (frame (UInt32.ofNat a.value) liveFlag 0 0 0 0 0 0).get 2 =
      some (.i32 liveFlag) from rfl, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons]
    rw [ite_eq_right (c := persistentFlag &&& liveFlag = persistentFlag) (by decide)]
    refine wp_into done fun R done => ?_
    rw [ite_eq_right (by decide)]
    unfold updateProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show (frame (UInt32.ofNat a.value) liveFlag 0 0 0 0 0 0).get 2 = some (.i32 liveFlag) from rfl,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
    refine wp_unless (by decide) (wp_field (i := 0) header rfl rfl ?_)
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code 0 0 0 0 0 with
      values := [] } env
    refine wp_field (i := 5) header rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 0 0 0 0 with
      values := [] } env
    refine wp_field (i := 6) header rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2 0 0 0 with
      values := [] } env
    refine wp_field (i := 7) header rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ (frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2 hdr.aux3 0 0)
      env
    have one : (UInt32.ofNat (4 * 1)).toNat = 4 := rfl
    have two : (UInt32.ofNat (4 * 2)).toNat = 8 := rfl
    have get (vs : List Wasm.Value) : ({ frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2
      hdr.aux3 0 0 with values := vs } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat a.value)) := rfl
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2 hdr.aux3 0 0
      with values := [] } env
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_store32_cons, one, two,
      ResidentMemoryRel.write32_pages]
    rw [ite_eq_right (by unfold headerBytes wasmPageBytes at bound; omega),
      ite_eq_right (by unfold headerBytes wasmPageBytes at bound; omega)]
    exact wp_children slots reads visits bound marker rel' done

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

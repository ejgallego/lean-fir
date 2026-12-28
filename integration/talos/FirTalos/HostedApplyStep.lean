import Batteries.Tactic.OpenPrivate
import FirTalos.HostedApplyRun

/-!
# Calling an apply function in the general simulation

`apply_step` is the one lemma for a call of `apply_n`. The target has the closure
and the arguments on the stack, before the call. The source applies the
closure. A site without a row and a row with too many arguments start it, each
with its own frames. There are three cases:

- too few arguments: the row makes a new closure, and the frames forward it to
  the site;
- enough arguments: the row calls the function, below a forwarding frame;
- too many: the row calls the function, below a pending frame.
-/

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open FirTalos.HostedReuse (pap_call_ends)
open FirTalos.ClosureShapes (KindsFit)
open private split_program from FirTalos.HostedContinuation
open private transfer_charge from FirTalos.HostedClosureTransfer
open private decode_word32_fields from FirTalos.HostedClosureCreate
open private PersistentPreserved persistentPreserved_trans from FirTalos.HostedBalancedRC
open private transferred_keeps same_decl from FirTalos.HostedGeneralClosureCall
open private packed_captures from FirTalos.HostedGeneralClosureUnder

variable {mod : Spec.Module} {entry : Name} {art : HostedArtifact} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {services : HostServices} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
  {budgetGuard : Prop} {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
  {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}

/-- What the module and the lowering give for the apply functions. `targets` are the functions that have rows. -/
structure ApplyModule (mod : Spec.Module) (entry : Name) (art : HostedArtifact) (tables : ClosureTables)
    (hosts : FirTalos.Concrete.ResolvedHosts) (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop)
    (reuse : FirTalos.Concrete.Hosting) (targets : Array Spec.Decl) : Prop where
  checked : Spec.checkModule .bits32 mod = true
  noInit : mod.initOrder = []
  unrefined : Unrefined.unrefined mod entry = true
  resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts
  tablesEq : tables = .ofModule art.symbolic
  known : ClosuresResolve art.symbolic
  fits : ∀ {f ks d}, mod.program.findDecl? f = some d → (f, ks) ∈ tables.shapes →
    ∃ params, declarationParameterKinds? mod.program d = some params ∧ KindsFit ks params
  /-- Every function that a closure can have is a target. -/
  covers : ∀ {f ks d}, mod.program.findDecl? f = some d → (f, ks) ∈ tables.shapes → d ∈ targets
  inProgram : ∀ t ∈ targets, t ∈ mod.program.decls
  callee : ∀ decl body, mod.program.findDecl? decl.name = some decl → Spec.boxedABI decl = true →
    decl.value = .code body → Nonempty (GeneralInternalFuncEntry mod art caches closureCands decl body)
  applies : ∀ {n i : Nat}, callIndex? art.symbolic (.declaration (applyName n)) = some i →
    ∃ e : ApplyEntry mod art targets n, i = art.symbolic.imports.size + e.idx
  framed : ∀ {sf wf a k}, ApplyFrame mod art caches closureCands
    (GeneralFrameStackRel mod art caches closureCands CustomFrame) sf wf a k → CustomFrame sf wf a k
  mono : ∀ {sf wf a a' k}, CustomFrame sf wf a k → a.Extends a' → CustomFrame sf wf a' k

/-- **Calling `apply_n`.** `st` is the state where the step begins. -/
theorem apply_step {targets : Array Spec.Decl}
    (known : ApplyModule mod entry art tables hosts caches closureCands CustomFrame reuse targets)
    {base : List Spec.Location} {g : Nat → Spec.Cut .bits32} {lax : Bool}
    (preserved : Spec.Preserved mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) base g true lax)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse)
    {rt : Spec.Runtime .bits32} {store : Wasm.Store Host} {am : AddrMap} (sameTrace : rt.trace = st.rt.trace)
    (sameEvents : store.host.runtime.trace = st.store.host.runtime.trace)
    (sameWorld : store.host.runtime.world = st.store.host.runtime.world)
    (around : Around mod art tables services oracle tgt budgetGuard input init am0 reuse rt am store)
    {sf : List (Spec.Frame .bits32)} {frames : List StructuredWasmFrame} {ls : Wasm.Locals} {rest : Wasm.Program}
    {a : Word32} {fields : List Word32} {v : Spec.Value .bits32} {args : Array (Spec.Value .bits32)}
    (frame : ResultFrame mod art caches closureCands (GeneralFrameStackRel mod art caches closureCands CustomFrame) sf
      (.call 1 [] { ls with values := (fieldValues (a :: fields)).reverse } rest :: frames) am .tobject)
    (related : SpecValueRel am (.word32 a) v)
    (values : TraceRel (SpecValueRel am) (fields.map ConcreteValue.word32).toArray args)
    {n time : Nat} (nLe : st.n ≤ n) (timeLe : st.time ≤ time)
    (source : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.apply v args, sf, rt⟩)
    {callId : Nat} (called : callIndex? art.symbolic (.declaration (applyName args.size)) = some callId)
    (reached : atTime (returnMachine (readInstance art init) (services.trap tgt) art.adapted.wasmModule hosts.env)
      initial time = .inr ⟨store, .running { ls with values := (fieldValues (a :: fields)).reverse }
        (.call callId :: rest), frames⟩) : Stepped st := by
  obtain ⟨checked, noInit, unrefined, resolved, tablesEq, closures, fits, covers, inProgram, callee, applies, framed,
    mono⟩ := known
  subst tablesEq
  -- the source
  rcases apply_closure source with fault | ⟨loc, c, f, arity, fixed, rfl, live, shape⟩
  · exact ⟨.sourceFault (n + 1) rt.trace fault sameTrace, trivial⟩
  rcases apply_object source live shape with fault |
    ⟨decl, env, heap, _, found, boxed, flag, count, lt, bound, effect, atNext⟩
  · exact ⟨.sourceFault (n + 1) rt.trace fault sameTrace, trivial⟩
  have declMem : decl ∈ mod.program.decls := Array.mem_of_find?_eq_some found
  have declName : decl.name = f := by simpa using Array.find?_some found
  subst f
  have plain := Unrefined.unrefined_param unrefined (Unrefined.applied_entered noInit source found boxed flag) found
  obtain ⟨roots, wf⟩ : ∃ roots, Spec.HeapWF mod rt roots := ⟨_, _, (preserved.owned _ _ source).heap⟩
  obtain ⟨params, k, paramKinds, paramCount, passes, resultKind, passK⟩ :=
    boxed_kinds (program := mod.program) boxed
  rw [count] at paramCount
  -- the apply function
  obtain ⟨e, rfl⟩ := applies called
  have fieldCount : fields.length = args.size := by simpa using values.1
  obtain ⟨out, empty, slots, load0, loads, ⟨image⟩, atBody⟩ := apply_enter e fieldCount related values reached
  have atSlots := apply_slots (program := mod.program) (targets := targets) args.size
  have emitted := e.emitted
  change instructions _ _ _ (compileClosureCandidateChainFrom [.unreachable] _ ++ [.localGet applyResultId, .ret]) = _
    at emitted
  obtain ⟨chain, last, emitChain, emitLast, progEq⟩ := split_program emitted
  have lastEq : last = [.localGet (args.size + 1), .ret] := by
    simp only [instructions, instruction, atSlots.2.1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitLast
    exact emitLast.symm
  rw [progEq, lastEq, List.append_assoc] at atBody
  -- the row
  have tests := match_call around.dispatch around.descriptors around.ready around.idle around.heapRel wf related live
    shape lt effect
  have inTargets : decl ∈ targets := by
    obtain ⟨_, _, _, yes⟩ := tests decl.name arity fixed.size
    obtain ⟨_, ks, _, _, _, _, _, packed⟩ := yes (by simp)
    exact covers found packed
  have unique : ∀ d' ∈ targets, d'.name = decl.name → d' = decl := fun d' mem name =>
    same_decl (Spec.checkModule_sound checked).typed.names (inProgram d' mem) declMem name
  rcases run_rows tests atSlots.1 art.adaptedFromSource resolved load0 empty _ (fun r mem => by
      obtain ⟨_, _, _, _, _, _, made⟩ := applyCandidates_mem mem
      exact ⟨_, _, _, applyCandidateAt_test made⟩) _ _ _ _ _ emitChain atBody with
    ⟨depth, r, labels', rowCode, mem₁, ks, lanes, left, mem, same, emitRow, pending, caps, packed, atRow⟩ | ⟨no, _⟩
  case inr =>
    obtain ⟨r, mem, same⟩ := apply_row_mem (n := args.size) inTargets paramKinds passes
      (by rw [paramCount]; exact lt) resultKind passK
    rw [paramCount] at same
    exact absurd same (no r mem)
  obtain ⟨_, _, rowEq⟩ := apply_row mem same unique paramKinds passes resultKind passK
  have fit : KindsFit ks params := by
    obtain ⟨params', kinds', fit⟩ := fits found packed
    cases Option.some.inj (kinds'.symm.trans paramKinds)
    exact fit
  -- the captures
  rw [rowEq, List.append_assoc] at emitRow
  obtain ⟨loadCode, more, emitLoad, emitMore, rfl⟩ := split_program emitRow
  obtain ⟨argCode, callCode, emitArgs, emitCall, rfl⟩ := split_program emitMore
  rw [← projects_count fit, caps.count] at pending
  rw [paramCount] at emitLoad
  obtain ⟨mem₂, n₂, time₂, words, done, le, loadedWords, atArgs⟩ :=
    load_captures caps fit atSlots.1 art.adaptedFromSource resolved (List.range fixed.size)
      (fun i mem => List.mem_range.mp mem) out mem₁ left _ _ _ load0 pending emitLoad atRow
  have noneLeft := done.idle
  subst n₂
  obtain ⟨cursor, heapRel, _⟩ := id done
  -- the arguments
  generalize takenEq : min args.size (params.size - fixed.size) = taken at *
  have enough : taken ≤ args.size := by omega
  have inside : fixed.size + taken ≤ params.size := by omega
  have atCall := load_words (load_passed (word := fun i => fields[i]?.getD .zero) (fun i lt => by
      have := loads i (fields[i]'(by omega)) (List.getElem?_eq_getElem (by omega))
      rw [this, List.getElem?_eq_getElem (by omega), Option.getD_some])
    _ (fun p mem => by
      have := List.snd_lt_of_mem_zipIdx mem
      simp only [Array.length_toList, Array.size_extract] at this
      omega) _ emitArgs) _ _ atArgs
  have loaded := passed_loaded inside enough loadedWords values
  generalize allWords : words ++ (params.extract fixed.size (fixed.size + taken)).toList.zipIdx.map
    (fun p => passedWord p.1 (fields[p.2]?.getD .zero)) = all at loaded
  have stackEq : (((params.extract fixed.size (fixed.size + taken)).toList.zipIdx.map
      fun p => passedWord p.1 (fields[p.2]?.getD .zero)).map objectArg).reverse ++
      ((words.map objectArg).reverse ++ out.values) = (fieldValues all).reverse := by
    rw [empty, List.append_nil, ← List.reverse_append, ← List.map_append, allWords]
    rfl
  rw [stackEq] at atCall
  generalize callTime : time₂ + _ = time₃ at atCall
  have timeLe₃ : st.time ≤ time₃ := by omega
  generalize storeEq : inApplication store mem₂ ⟨a, decl.name, arity, ks, lanes⟩ 0 = taking at atCall
  have charged : ∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
      mem₂.heapCursor ≤ heapBase + heapBytes heap + reserve := by
    intro reserve before
    rw [cursor, transfer_charge live effect]
    exact before
  have around₂ : Around mod art (.ofModule art.symbolic) services oracle tgt budgetGuard input init am0 reuse
      { rt with heap := heap } am taking := by
    subst storeEq
    exact
      { traceRel := around.traceRel, worldEq := around.worldEq, hiddenWorld := around.hiddenWorld
        cachesRel := around.cachesRel.frame (.refl _) ⟨rfl, rfl, rfl⟩
        genuineLift := fun hGen hP => around.genuineLift hGen (persistentPreserved_trans (transferred_keeps live effect) hP)
        amExt := around.amExt, heapRel := heapRel, descriptors := around.descriptors, ready := rfl
        chargeKeep := fun hG {extra} b => charged (traceBytes rt.trace + extra) (around.chargeKeep hG b)
        idle := rfl, dispatch := around.dispatch }
  have allSize : (fixed ++ args).size = fixed.size + args.size := Array.size_append
  by_cases under : fixed.size + args.size < params.size
  · -- a new closure
    have takenAll : taken = args.size := by omega
    subst takenAll
    have whole : (fixed ++ args).extract 0 (fixed.size + args.size) = fixed ++ args := by
      rw [← allSize, Array.extract_size]
    rw [whole] at loaded
    have less : (fixed ++ args).size < arity := by omega
    rw [ite_eq_left less] at atNext
    rw [Array.extract_eq_self_of_le (Nat.le_of_lt less)] at bound
    have made := packed_captures (fixed := fixed ++ args) (args := #[]) (fields := []) plain boxed paramKinds
      (by simp only [Array.append_empty]; omega) (by simpa only [Array.append_empty] using bound) loaded
      ⟨rfl, fun i left _ => by simp at left⟩
    simp only [Array.append_empty, List.append_nil] at made
    obtain ⟨newCaps, newFields⟩ := made
    have wordCount : all.length = (fixed ++ args).size := by simpa using newCaps.size
    have small : arity < UInt32.size := by
      rw [← count]
      exact Nat.lt_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp boxed).1).1).2) (by decide : 65536 < UInt32.size)
    have decoded := decode_word32_fields 0 (params.extract 0 (fixed ++ args).size).toList all
      (by rw [Array.length_toList, newCaps.count, wordCount]) (fun k mem => newFields k (Array.mem_toList_iff.mp mem))
    unfold rowCall at emitCall
    rw [ite_eq_left under, paramCount, ← allSize] at emitCall
    obtain ⟨id_, calledPap⟩ : ∃ i, callIndex? art.symbolic (.runtime (.partialApply decl.name arity (fixed ++ args).size
        (params.extract 0 (fixed ++ args).size) .tobject)) = some i := by
      obtain ⟨i, _, called, _⟩ := adapted_call_set emitCall
      exact ⟨i, called⟩
    let d : LCNF.LetDecl .impure := ⟨applyResultId, .anonymous, LCNF.ImpureType.tobject, .erased⟩
    have ends := pap_call_ends (rt := { rt with heap := heap }) (d := d)
      (sc := applyScope args.size (.object (.heap loc)) args) (tail := .unreach LCNF.ImpureType.tobject) (sFrames := sf)
      (next := ⟨.code (Spec.boundScope (applyScope args.size (.object (.heap loc)) args) applyResultId
          (Spec.alloc heap (.closure decl.name arity (fixed ++ args))).2) (.unreach LCNF.ImpureType.tobject),
        sf, { rt with heap := (Spec.alloc heap (.closure decl.name arity (fixed ++ args))).1 }⟩)
      (store := taking) (outer := []) art.adaptedFromSource resolved closures around₂.dispatch around₂.descriptors rfl
      around₂.heapRel calledPap emitCall newCaps less small newCaps.count ((List.length_map _).trans wordCount)
      (by simpa [fieldValues] using decoded) image rfl rfl
      (fun t ty => by cases ty; rfl) (by rw [List.append_nil, empty, List.append_nil]; exact atCall)
    have events : taking.host.runtime.trace = store.host.runtime.trace := by rw [← storeEq]; rfl
    have world : taking.host.runtime.world = store.host.runtime.world := by rw [← storeEq]; rfl
    rcases ends with
      ⟨v, out', mem₃, am', nextEq, ⟨obj, hvObj⟩, _, persStep, ext, postHeap, keepCharge, ⟨img'⟩, outEq, later⟩ |
      ⟨failAt, witness, cut, noRoom, idxEq, classified, liveAt, stopped⟩
    · have newValue : v = (Spec.alloc heap (.closure decl.name arity (fixed ++ args))).2 := by
        have := congrArg Spec.State.control nextEq
        simp only [Spec.Control.code.injEq] at this
        have env := congrArg Spec.Scope.env this.1
        simp only [Spec.boundScope, List.cons.injEq, Prod.mk.injEq] at env
        exact env.1.2.symm
      have empty' : out'.values = [] := outEq.trans empty
      have bound' : (Spec.boundScope (applyScope args.size (.object (.heap loc)) args) d.fvarId v).get applyResultId =
          .ok v := by simp [Spec.boundScope, Spec.Scope.get, Spec.need, d]
      obtain ⟨w', inOut, rel'⟩ := img'.reads trivial bound'
      obtain ⟨dest', slot', loadedR⟩ := img'.physical inOut
      cases Option.some.inj (slot'.symm.trans atSlots.2.1)
      obtain ⟨w', rfl⟩ : ∃ w, w' = .word32 w := by rw [hvObj] at rel'; cases rel' <;> exact ⟨_, rfl⟩
      have back := leave_apply frame.top loadedR empty' later
      have finish := fun time₄ => finish_result (n := n + 1) (time := time₄) (w := w') (CustomFrame := CustomFrame) mono st (frame.mono ext)
        (rt := { rt with heap := (Spec.alloc heap (.closure decl.name arity (fixed ++ args))).1 })
        (store := replaceHeap taking mem₃) sameTrace
        { traceRel := around₂.traceRel, worldEq := around₂.worldEq, hiddenWorld := around₂.hiddenWorld
          cachesRel := around₂.cachesRel.replaceHeap ext _
          genuineLift := fun hGen hP => around₂.genuineLift hGen (persistentPreserved_trans persStep hP)
          amExt := around₂.amExt.trans ext, heapRel := postHeap, descriptors := around₂.descriptors, ready := rfl
          chargeKeep := fun hG {extra} b =>
            keepCharge (traceBytes rt.trace + extra) (around₂.chargeKeep hG b)
          idle := around₂.idle, dispatch := around₂.dispatch }
        (show ValueMatchesKind .tobject v from .inl ⟨obj, hvObj⟩)
      refine finish _ (show st.n ≤ n + 1 by omega)
        (Nat.le_trans timeLe₃ (show time₃ ≤ time₃ + 2 + depth + 4 by omega)) rel' ?_ back
      rw [newValue]
      exact atNext
    · rw [events, world, sameEvents, sameWorld] at classified stopped
      refine ⟨.exhaustion failAt witness cut ?_ idxEq classified liveAt stopped, trivial⟩
      intro hG extra hWithin room hSmall
      have hSmallBound := hSmall (n + 1) _ atNext
      dsimp only at hSmallBound noRoom
      exact noRoom (traceBytes rt.trace + extra) (around₂.chargeKeep hG hWithin) (by omega)
  · -- the function
    have takenEq' : fixed.size + taken = arity := by omega
    rw [ite_eq_right (by omega : ¬ (fixed ++ args).size < arity)] at atNext
    rw [takenEq'] at loaded
    unfold rowCall at emitCall
    rw [ite_eq_right under, List.cons_append, ← List.singleton_append] at emitCall
    obtain ⟨callProg, afterProg, emitOne, emitAfter, rfl⟩ := split_program emitCall
    obtain ⟨storeCode, excess, emitStore, emitExcess, rfl⟩ := split_program emitAfter
    rw [store_emitted emitStore] at atCall
    obtain ⟨funId, calledFun, rfl⟩ : ∃ i, callIndex? art.symbolic (.declaration decl.name) = some i ∧
        callProg = [.call i] := by
      cases have_ : callIndex? art.symbolic (.declaration decl.name) with
      | none => simp [instructions, instruction, have_, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at emitOne
      | some i =>
        simp only [instructions, instruction, have_, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitOne
        exact ⟨i, rfl, emitOne.symm⟩
    have wholeSize : ((fixed ++ args).extract 0 arity).size = decl.params.size := by
      simp only [Array.size_extract]; omega
    have enter := fun (sf' : List (Spec.Frame .bits32)) rest' frames' => enter_function (sf := sf') (rest := rest')
      (frames := frames') (whole := (fixed ++ args).extract 0 arity) (words := all) (callId := funId) (n := n + 1) (time := time₃)
      (ls := out) (rt := { rt with heap := heap }) checked st found boxed plain paramKinds resultKind
      (fun body isCode => callee decl body found boxed isCode) sameTrace around₂
    by_cases excessive : params.size - fixed.size < args.size
    · rw [ite_eq_left excessive] at emitExcess
      obtain ⟨next, calledNext, rfl⟩ := excess_emitted emitExcess
      have less : arity < (fixed ++ args).size := by omega
      rw [ite_eq_left less] at atNext
      have takenIs : params.size - fixed.size = taken := by omega
      rw [takenIs] at atCall calledNext excessive
      have extraAt : ∀ i, i < args.size - taken →
          ((fixed ++ args).extract arity (fixed ++ args).size)[i]? = args[taken + i]? := by
        intro i lt
        rw [Array.getElem?_extract, ite_eq_left (by omega), Array.getElem?_append_right (by omega)]
        congr 1; omega
      refine enter _ _ _ (.inr ⟨_, _, rfl⟩) (by omega) timeLe₃ wholeSize loaded atNext (framed ?_) calledFun atCall
      refine ApplyFrame.pending (n := args.size) (taken := taken) (fields := fields.drop taken) depth slots passK excessive
        (by simp only [Array.size_extract]; omega) (fun i w at_ => ?_) ?_ calledNext frame
      · rw [List.getElem?_drop] at at_
        exact loads (taken + i) w at_
      · refine ⟨by simp only [List.size_toArray, List.length_map, List.length_drop, Array.size_extract]; omega,
          fun i left right => ?_⟩
        have lt : i < args.size - taken := by
          simp only [List.size_toArray, List.length_map, List.length_drop] at left; omega
        have here := extraAt i lt
        rw [Array.getElem?_eq_getElem right, Array.getElem?_eq_getElem (by omega)] at here
        rw [Option.some.inj here]
        have := values.2 (taken + i) (by simp only [List.size_toArray, List.length_map]; omega) (by omega)
        simpa using this
    · rw [ite_eq_right excessive] at emitExcess
      have none_ : excess = [] := by
        simp only [instructions, pure, Except.pure, Except.ok.injEq] at emitExcess; exact emitExcess.symm
      subst none_
      rw [ite_eq_right (by omega : ¬ arity < (fixed ++ args).size)] at atNext
      rw [List.append_nil] at atCall
      exact enter _ _ _ (.inl frame.bind) (by omega) timeLe₃ wholeSize loaded atNext
        (framed (.result (.forward (n := args.size) depth slots passK frame))) calledFun atCall

end FirTalos.HostedSteps

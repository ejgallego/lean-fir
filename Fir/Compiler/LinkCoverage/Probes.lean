import Fir.Compiler.LinkCoverage.Definitions

/-! Facts for the programs that exposed the four original gaps. -/

namespace Fir.Compiler.LinkCoverage

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage

open Internal

attribute [local instance] instReflBEqFVarId_fir instLawfulBEqFVarId_fir instReflBEqSignature instLawfulBEqSignature
  instDecidableEqFVarId_fir instLawfulHashableFVarId_fir instLawfulHashableAbiKind
  instLawfulHashableArrayAbiKind instLawfulHashableCallTarget instLawfulBEqImportKey
  instLawfulHashableImportKey instLawfulBEqValueType instDecidableEqAbiKind
  instLawfulBEqMemoryDecl

/-! ## Part 1: Formal Counterexamples to `Covers (binaryBackend)` (4 Genuine Linker Gaps) -/

private theorem compileBinaryArtifact_error_of_link_error
    {program : ImpureProgram} {entries : Array Name} {source : Fir.Wasm.Module}
    {err : ResidentPanicReport.Error}
    (hTail : lowerWithTailCalls program = .ok source)
    (hLink : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy
        (BinaryNames.prepare source) (entries.map binaryName))
      (BinaryNames.prepare source) = .error err) :
    compileBinaryArtifact program entries = .error (binaryReportError err) := by
  unfold compileBinaryArtifact
  simp only [hTail, hLink, Except.mapError, Bind.bind, Except.bind]

theorem route_empty_initializers {m : Fir.Wasm.Module} {entries : Array Name}
    (hInit : m.initializers = #[]) :
    CachedExport.route m entries = .ok m := by
  unfold CachedExport.route
  rw [← Array.foldlM_toList]
  have hOne : ∀ e, ceRouteOne m e = .ok m := by
    intro e
    unfold ceRouteOne
    simp only [hInit]
    have hFind : (#[] : Array Name).findIdx? (fun x => x == e) = none := by
      unfold Array.findIdx? Array.findIdx?.loop
      simp
    rw [hFind]
    rfl
  induction entries.toList with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldlM_cons, hOne x, Bind.bind, Except.bind]
      exact ih

private theorem utf8GetAux_ne_dot :
    ∀ (cs : List Char) (p i : String.Pos.Raw),
      (∀ c ∈ cs, c ≠ '.') → String.Pos.Raw.utf8GetAux cs p i ≠ '.'
  | [], _, _, _ => by simp [String.Pos.Raw.utf8GetAux]
  | c :: cs, p, i, h => by
      unfold String.Pos.Raw.utf8GetAux
      split
      · exact h c List.mem_cons_self
      · exact utf8GetAux_ne_dot cs _ i (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem extract_go2_eq_self :
    ∀ (cs : List Char) (p i : String.Pos.Raw),
      p.byteIdx + (cs.map Char.utf8Size).sum ≤ i.byteIdx →
      String.Pos.Raw.extract.go₂ cs p i = cs
  | [], _, _, _ => by unfold String.Pos.Raw.extract.go₂; rfl
  | c :: cs, p, i, h => by
      unfold String.Pos.Raw.extract.go₂
      have hc := Char.utf8Size_pos c
      simp only [List.map_cons, List.sum_cons] at h
      have hNe : p ≠ i := by
        intro hEq; subst hEq; omega
      rw [ite_eq_right hNe]
      congr 1
      apply extract_go2_eq_self
      simp only [String.Pos.Raw.byteIdx_add_char]
      omega

private theorem utf8ByteSize_ofList :
    ∀ (cs : List Char), (String.ofList cs).utf8ByteSize = (cs.map Char.utf8Size).sum
  | [] => rfl
  | c :: cs => by
      have hApp : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
        rw [← String.toList_inj, String.toList_append, String.toList_singleton,
          String.toList_ofList, String.toList_ofList]
        rfl
      rw [hApp, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
        utf8ByteSize_ofList cs]
      simp

private theorem extract_zero_of_rawEndPos_le {s : String} {i : String.Pos.Raw}
    (hEnd : s.rawEndPos ≤ i) :
    String.Pos.Raw.extract s 0 i = s := by
  unfold String.Pos.Raw.extract
  dsimp only
  by_cases h0 : (0 : String.Pos.Raw).byteIdx ≥ i.byteIdx
  · rw [ite_eq_left h0]
    have hSz0 : s.utf8ByteSize = 0 := by
      simp only [String.Pos.Raw.le_iff, String.rawEndPos, String.Pos.Raw.byteIdx_zero] at hEnd h0
      omega
    exact (String.utf8ByteSize_eq_zero_iff.mp hSz0).symm
  · rw [ite_eq_right h0]
    cases hList : s.toList with
    | nil =>
        have : s = "" := by
          have := String.ofList_toList (s := s)
          rw [hList] at this; exact this.symm
        subst this; rfl
    | cons c cs =>
        unfold String.Pos.Raw.extract.go₁
        rw [ite_eq_left rfl]
        have hSum : ((c :: cs).map Char.utf8Size).sum = s.utf8ByteSize := by
          have hOf := utf8ByteSize_ofList s.toList
          rw [String.ofList_toList, hList] at hOf
          exact hOf.symm
        have hLe : (0 : String.Pos.Raw).byteIdx + ((c :: cs).map Char.utf8Size).sum ≤ i.byteIdx := by
          rw [hSum]
          simp only [String.Pos.Raw.le_iff, String.rawEndPos, String.Pos.Raw.byteIdx_zero] at hEnd ⊢
          omega
        rw [extract_go2_eq_self (c :: cs) 0 i hLe, ← hList, String.ofList_toList]

theorem splitOnAux_no_dot {s : String} (hNoDot : ∀ c ∈ s.toList, c ≠ '.') :
    ∀ (i : String.Pos.Raw),
      String.splitOnAux s "." 0 i 0 [] = [s] := by
  intro i
  have go : ∀ (b i j : String.Pos.Raw) (r : List String),
      b = 0 → j = 0 → r = [] → String.splitOnAux s "." b i j r = [s] := by
    intro b i j r hb hj hr
    fun_induction String.splitOnAux s "." b i j r with
    | case1 b i j r hEnd r' =>
        subst hb; subst hr
        simp only [r', List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq,
          and_true]
        have hGe : s.rawEndPos ≤ i := by
          unfold String.Pos.Raw.atEnd at hEnd
          exact decide_eq_true_eq.mp hEnd
        exact extract_zero_of_rawEndPos_le hGe
    | case2 b i j r _ hEq _ _ _ _ =>
        subst hj
        exfalso
        have hDot : String.Pos.Raw.get "." 0 = '.' := rfl
        rw [hDot] at hEq
        exact utf8GetAux_ne_dot s.toList 0 i hNoDot (beq_iff_eq.mp hEq)
    | case3 b i j r _ hEq _ _ _ _ =>
        subst hj
        exfalso
        have hDot : String.Pos.Raw.get "." 0 = '.' := rfl
        rw [hDot] at hEq
        exact utf8GetAux_ne_dot s.toList 0 i hNoDot (beq_iff_eq.mp hEq)
    | case4 _ _ _ _ _ _ ih => exact ih hb rfl hr
  exact go 0 i 0 [] rfl rfl rfl

private theorem probe_toString :
    rlRewriteProbeName.toString = "_fir_resident_link_rewrite_probe" := by
  have hNoEsc : nameNeedsNoEscape "_fir_resident_link_rewrite_probe" (by decide +kernel) = true := by
    unfold nameNeedsNoEscape
    have h2 : (Lean.isIdFirst ("_fir_resident_link_rewrite_probe").front &&
        (("_fir_resident_link_rewrite_probe").toRawSubstring.drop 1).all Lean.isIdRest) = true := by
      simp only [Bool.and_eq_true]
      refine ⟨by decide +kernel, ?_⟩
      simp only [Substring.Raw.all]
      have hList : (("_fir_resident_link_rewrite_probe").toRawSubstring.drop 1).toSlice?.get!.copy.toList =
          "fir_resident_link_rewrite_probe".toList := by decide +kernel
      simp [hList]; decide
    rw [h2, Bool.or_true]
  have hEscPart : Name.escapePart "_fir_resident_link_rewrite_probe" false =
      some "_fir_resident_link_rewrite_probe" := by
    unfold Name.escapePart
    rw [dite_eq_left (by decide +kernel)]
    simp only [hNoEsc, Bool.not_false, Bool.true_and, ↓reduceIte]
  unfold rlRewriteProbeName Name.toString Name.toStringWithToken Name.toStringWithSep
  simp only [nameMaybeEscape]
  split
  · rw [hEscPart]; rfl
  · rfl

theorem binaryName_ne_probe (n : Name) :
    binaryName n ≠ rlRewriteProbeName := by
  intro hEq
  have hNo := Fir.Wasm.Symbol.binaryName_not_underscore_fir n
  rw [hEq, probe_toString] at hNo
  exact absurd hNo (by decide +kernel)

theorem availableCallSiteRewrites_empty_of_empty
    {steps : Array ResidentLinker.Step} {m : Fir.Wasm.Module}
    (hImp : m.imports = #[]) (hOps : m.runtimeOperations = #[]) :
    rlAvailableCallSiteRewrites steps m = #[] := by
  unfold rlAvailableCallSiteRewrites
  simp only [hImp, hOps]
  have hFilt : ∀ (xs : Array ResidentCallSite.Rewrite),
      xs.filter (fun rewrite =>
        match rewrite.target with
        | .declaration declaration => ((#[] : Array Fir.Wasm.Import).filterMap (·.declaration?)).contains declaration
        | .runtime operation => (#[] : Array RuntimeOp).contains operation) = #[] := by
    intro xs
    apply Array.ext'
    simp only [Array.toList_filter, List.filter_eq_nil_iff]
    intro r _
    cases r.target with
    | declaration d => simp
    | runtime op => simp
  exact hFilt _

private theorem firstDuplicateIndexed?_none_of_nodup_gen {α : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (values : Array α)
    (unique : values.toList.Nodup) : valFirstDup? values = none := by
  let initial : Std.HashSet α := Std.HashSet.emptyWithCapacity values.size
  have hAbsent := valDupPassAbsent values.toList initial initial unique
    (fun _ _ => by simp [initial]) (fun _ => by simp [initial])
  rw [valDupScan, Array.find?_eq_none]
  intro q hq
  rw [← Array.foldl_toList]
  have hq' := hAbsent q
  simp [initial] at hq' ⊢
  exact hq'

private theorem checkInstructions_mono
    {ctx1 ctx2 : CheckContext} {stack : Option OperandStack} {code : List Instruction}
    {flow : Flow}
    (hFn : ctx1.function = ctx2.function)
    (hLocs : ctx1.locals = ctx2.locals ∧ ctx1.localIndex? = ctx2.localIndex?)
    (hLabels : ctx1.labels = ctx2.labels)
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (hGlobs : ∀ (i : Nat) (k : AbiKind),
      ctx1.globalKinds[i]? = some k → ctx2.globalKinds[i]? = some k)
    (hCalls : ∀ t s, ctx1.callSignature? t = some s → ctx2.callSignature? t = some s)
    (hOk : checkInstructions ctx1 stack code = .ok flow) :
    checkInstructions ctx2 stack code = .ok flow := by
  cases code with
  | nil => exact hOk
  | cons op rest =>
      rw [checkInstructions_cons] at hOk ⊢
      cases hFirst : checkInstruction ctx1 stack op with
      | error e => simp [hFirst, Bind.bind, Except.bind] at hOk
      | ok f =>
          simp only [hFirst, Bind.bind, Except.bind] at hOk
          cases hTail : checkInstructions ctx1 f.fallthrough rest with
          | error e => simp [hTail] at hOk
          | ok g =>
              simp only [hTail, pure, Except.pure, Except.ok.injEq] at hOk
              have hOne : checkInstruction ctx2 stack op = .ok f := by
                have hLocalEq : ∀ x, ctx1.localKind? x = ctx2.localKind? x := by
                  intro x; unfold CheckContext.localKind?; rw [hLocs.1, hLocs.2]
                have hLabelEq : ∀ l, ctx1.findLabel? l = ctx2.findLabel? l := by
                  intro l; unfold CheckContext.findLabel?; rw [hLabels]
                have hLoadMono : ∀ k, valCheckLoadPhysical ctx1 stack k = .ok f →
                    valCheckLoadPhysical ctx2 stack k = .ok f := by
                  intro k hL
                  unfold valCheckLoadPhysical at hL ⊢
                  cases hM1 : ctx1.module.memory.isSome with
                  | false =>
                      simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hL
                  | true =>
                      rw [hM1, hFn] at hL
                      rw [hMem hM1]
                      exact hL
                have hStoreMono : ∀ k, valCheckStorePhysical ctx1 stack k = .ok f →
                    valCheckStorePhysical ctx2 stack k = .ok f := by
                  intro k hS
                  unfold valCheckStorePhysical at hS ⊢
                  cases hM1 : ctx1.module.memory.isSome with
                  | false =>
                      simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hS
                  | true =>
                      rw [hM1, hFn] at hS
                      rw [hMem hM1]
                      exact hS
                have hUnaryMono : ∀ vt k, valCheckUnaryPhysical ctx1 stack vt k = .ok f →
                    valCheckUnaryPhysical ctx2 stack vt k = .ok f := by
                  intro vt k hU
                  unfold valCheckUnaryPhysical at hU ⊢
                  rw [hFn] at hU; exact hU
                have hBinaryMono : ∀ vt k, valCheckBinaryPhysical ctx1 stack vt k = .ok f →
                    valCheckBinaryPhysical ctx2 stack vt k = .ok f := by
                  intro vt k hB
                  unfold valCheckBinaryPhysical at hB ⊢
                  rw [hFn] at hB; exact hB
                cases op with
                | localGet x =>
                    simp only [checkInstruction_unfold, hLocalEq x, hFn] at hFirst ⊢; exact hFirst
                | localGetObject x =>
                    simp only [checkInstruction_unfold, hLocalEq x, hFn] at hFirst ⊢; exact hFirst
                | localSet x =>
                    simp only [checkInstruction_unfold, hLocalEq x, hFn] at hFirst ⊢; exact hFirst
                | globalGet i k =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    cases hG : ctx1.globalKinds[i]? with
                    | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at hFirst
                    | some ek =>
                        rw [hG, hFn] at hFirst
                        rw [hGlobs i ek hG]
                        exact hFirst
                | globalSet i k =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    cases hG : ctx1.globalKinds[i]? with
                    | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at hFirst
                    | some ek =>
                        rw [hG, hFn] at hFirst
                        rw [hGlobs i ek hG]
                        exact hFirst
                | call t =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    cases hC : ctx1.callSignature? t with
                    | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hFirst
                    | some sig =>
                        rw [hC, hFn] at hFirst
                        rw [hCalls t sig hC]
                        exact hFirst
                | i32Load k _ | i32Load8U k _ | i32Load8S k _ | i32Load16U k _ | i32Load16S k _
                | i64Load k _ | i64Load8S k _ | i64Load8U k _ | i64Load16S k _ | i64Load16U k _
                | i64Load32S k _ | i64Load32U k _ =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    split at hFirst
                    · next hvt => rw [ite_eq_left hvt]; exact hLoadMono k hFirst
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                | f32Load _ =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    exact hLoadMono .float32 hFirst
                | f64Load _ =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    exact hLoadMono .float hFirst
                | i32Store k _ | i32Store8 k _ | i32Store16 k _
                | i64Store k _ | i64Store8 k _ | i64Store16 k _ | i64Store32 k _ =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    split at hFirst
                    · next hvt => rw [ite_eq_left hvt]; exact hStoreMono k hFirst
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                | f32Store _ =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    exact hStoreMono .float32 hFirst
                | f64Store _ =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    exact hStoreMono .float hFirst
                | memorySize =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    cases hM1 : ctx1.module.memory.isSome with
                    | false => simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                    | true =>
                        rw [hM1] at hFirst
                        rw [hMem hM1]
                        exact hFirst
                | memoryGrow =>
                    rw [checkInstruction_unfold] at hFirst; rw [checkInstruction_unfold]; dsimp only at hFirst ⊢
                    cases hM1 : ctx1.module.memory.isSome with
                    | false => simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                    | true =>
                        rw [hM1, hFn] at hFirst
                        rw [hMem hM1]
                        exact hFirst
                | block label body =>
                    simp only [checkInstruction_unfold, Bind.bind, Except.bind] at hFirst ⊢
                    cases hB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels } stack body with
                    | error e => simp [hB] at hFirst
                    | ok bf =>
                        have hB2 := checkInstructions_mono
                          (ctx1 := { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels })
                          (ctx2 := { ctx2 with labels := ⟨label, stack⟩ :: ctx2.labels })
                          hFn hLocs (by simp [hLabels]) hMem hGlobs hCalls hB
                        rw [hB] at hFirst
                        rw [hFn] at hFirst
                        rw [hB2]
                        exact hFirst
                | loop label body =>
                    simp only [checkInstruction_unfold, Bind.bind, Except.bind] at hFirst ⊢
                    cases hB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels } stack body with
                    | error e => simp [hB] at hFirst
                    | ok bf =>
                        have hB2 := checkInstructions_mono
                          (ctx1 := { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels })
                          (ctx2 := { ctx2 with labels := ⟨label, stack⟩ :: ctx2.labels })
                          hFn hLocs (by simp [hLabels]) hMem hGlobs hCalls hB
                        rw [hB] at hFirst
                        rw [hFn] at hFirst
                        rw [hB2]
                        exact hFirst
                | ifElse thenBody elseBody =>
                    simp only [checkInstruction_unfold, Bind.bind, Except.bind] at hFirst ⊢
                    cases hIn : stack.mapM (fun s => popKinds ctx1.function.name s [.uint32]) with
                    | error e => simp [hIn] at hFirst
                    | ok bIn =>
                        simp only [hIn] at hFirst
                        cases hT : checkInstructions ctx1 bIn thenBody with
                        | error e => simp [hT] at hFirst
                        | ok tf =>
                            simp only [hT] at hFirst
                            cases hE : checkInstructions ctx1 bIn elseBody with
                            | error e => simp [hE] at hFirst
                            | ok ef =>
                                have hT2 := checkInstructions_mono hFn hLocs hLabels hMem hGlobs hCalls hT
                                have hE2 := checkInstructions_mono hFn hLocs hLabels hMem hGlobs hCalls hE
                                simp only [hE] at hFirst
                                rw [← hFn, hIn]
                                simp only [hT2, hE2]
                                exact hFirst
                | br label =>
                    simp only [checkInstruction_unfold, hLabelEq label, hFn] at hFirst ⊢; exact hFirst
                | ret =>
                    simp only [checkInstruction_unfold, hFn] at hFirst ⊢; exact hFirst
                | unreachable => exact hFirst
                | _ =>
                    simp only [checkInstruction_unfold, valCheckUnaryPhysical, valCheckBinaryPhysical,
                      hFn] at hFirst ⊢
                    exact hFirst
              have hRest2 := checkInstructions_mono hFn hLocs hLabels hMem hGlobs hCalls hTail
              simp only [hOne, hRest2, Bind.bind, Except.bind, pure, Except.pure]
              exact congrArg Except.ok hOk
termination_by sizeOf code
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem validateFunction_mono
    {m1 m2 : Fir.Wasm.Module} {fn : Function}
    (hMem : m1.memory.isSome = true → m2.memory.isSome = true)
    (hGlobs : ∀ (i : Nat) (k : AbiKind),
      (validationContext m1.checkIndex m1 fn).globalKinds[i]? = some k →
      (validationContext m2.checkIndex m2 fn).globalKinds[i]? = some k)
    (hCalls : ∀ t s, (validationContext m1.checkIndex m1 fn).callSignature? t = some s →
      (validationContext m2.checkIndex m2 fn).callSignature? t = some s)
    (hOk : Fir.Wasm.validateFunction m1 fn = .ok ()) :
    Fir.Wasm.validateFunction m2 fn = .ok () := by
  obtain ⟨hLocNd, hLabNd, flow, hChk, hBr, hFall⟩ := validateFunction_facts hOk
  refine validateFunction_ok_of_nodup m2 fn hLocNd hLabNd flow ?_ (by simp [hBr]) hFall
  exact checkInstructions_mono
    (ctx1 := validationContext m1.checkIndex m1 fn)
    (ctx2 := validationContext m2.checkIndex m2 fn)
    rfl ⟨rfl, rfl⟩ rfl hMem hGlobs hCalls hChk

theorem validateFunction_resetFunction
    {m : Fir.Wasm.Module} (hMem : m.memory.isSome = true) :
    Fir.Wasm.validateFunction m (ResidentPanicReport.resetFunction floorReportDescriptor) = .ok () := by
  refine validateFunction_ok_of_nodup m (ResidentPanicReport.resetFunction floorReportDescriptor)
    (by simp [ResidentPanicReport.resetFunction])
    (by simp [ResidentPanicReport.resetFunction, collectLabels, collectLabelsInstruction])
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  simp only [ResidentPanicReport.resetFunction, validationContext, checkInstructions_cons,
    checkInstructions_nil, checkInstruction_unfold, valCheckStorePhysical, hMem,
    Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
  rfl

theorem linker_checkInstructions_append (ctx : CheckContext) :
    ∀ (xs ys : List Instruction) (stack : Option OperandStack),
      checkInstructions ctx stack (xs ++ ys) =
        (checkInstructions ctx stack xs >>= fun first =>
          checkInstructions ctx first.fallthrough ys >>= fun tail =>
            pure { fallthrough := tail.fallthrough, branches := first.branches ++ tail.branches })
  | [], ys, stack => by
      simp only [List.nil_append, checkInstructions_nil, Bind.bind, Except.bind, pure, Except.pure]
      cases h : checkInstructions ctx stack ys with
      | error e => rfl
      | ok g => rfl
  | x :: xs, ys, stack => by
      simp only [List.cons_append, checkInstructions_cons, Bind.bind, Except.bind, pure, Except.pure]
      cases h1 : checkInstruction ctx stack x with
      | error e => rfl
      | ok f1 =>
          dsimp only
          rw [linker_checkInstructions_append ctx xs ys f1.fallthrough]
          cases h2 : checkInstructions ctx f1.fallthrough xs with
          | error e => rfl
          | ok f2 =>
              simp only [Bind.bind, Except.bind, pure, Except.pure]
              cases h3 : checkInstructions ctx f2.fallthrough ys with
              | error e => rfl
              | ok f3 => simp [List.append_assoc]

theorem validateFunction_appendFunction
    {m : Fir.Wasm.Module} (hMem : m.memory.isSome = true) :
    Fir.Wasm.validateFunction m (ResidentPanicReport.appendFunction floorReportDescriptor) = .ok () := by
  let fn := ResidentPanicReport.appendFunction floorReportDescriptor
  have hLocNd : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup := by
    simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals, rprMessageParam,
      rprUsedLocal, rprRemainingLocal, rprRecordLocal, rprLengthLocal, rprIndexLocal]
  have hNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by
    simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals, rprMessageParam,
      rprUsedLocal, rprRemainingLocal, rprRecordLocal, rprLengthLocal, rprIndexLocal]
  have hLabNd : (collectLabels fn.body).Nodup := by
    simp [fn, ResidentPanicReport.appendFunction, rprRequireField, rprAppendRecord,
      rprAppendOverflowWhen, rprAppendHeader, collectLabels, collectLabelsInstruction]
  let ctx0 : CheckContext := validationContext m.checkIndex m fn
  have hLk : ∀ (ls : List LabelTarget) (p : FVarId × AbiKind),
      p ∈ (fn.params ++ fn.locals).toList →
      ({ ctx0 with labels := ls }).localKind? p.1 = some p.2 :=
    fun ls p hp => validationContext_localKind_of_nodup m.checkIndex m fn ls hNameNd p hp
  have hMsg : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprMessageParam = some .object :=
    fun ls => hLk ls (rprMessageParam, .object) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hUsed : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprUsedLocal = some .uint32 :=
    fun ls => hLk ls (rprUsedLocal, .uint32) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hRem : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprRemainingLocal = some .uint32 :=
    fun ls => hLk ls (rprRemainingLocal, .uint32) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hRec : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprRecordLocal = some .uint32 :=
    fun ls => hLk ls (rprRecordLocal, .uint32) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hLen : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprLengthLocal = some .uint32 :=
    fun ls => hLk ls (rprLengthLocal, .uint32) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hIdx : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprIndexLocal = some .uint32 :=
    fun ls => hLk ls (rprIndexLocal, .uint32) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hCtxMem : ∀ ls, ({ ctx0 with labels := ls }).module.memory.isSome = true := fun _ => hMem
  have hCtxFn : ∀ ls, ({ ctx0 with labels := ls }).function = fn := fun _ => rfl
  let ctx : CheckContext := { ctx0 with labels := [] }
  have hStepReq : ∀ off exp,
      checkInstructions ctx (some []) (rprRequireField off exp) = .ok { fallthrough := some [], branches := [] } := by
    intro off exp
    simp only [rprRequireField, ctx, checkInstructions_cons, checkInstructions_nil,
      checkInstruction_unfold, valCheckLoadPhysical, valCheckBinaryPhysical, valRepKind,
      mergeFallthrough, hCtxMem, hMsg, Bind.bind, Except.bind, pure, Except.pure,
      Option.mapM, Option.map]
    rfl
  have hStepLen : checkInstructions ctx (some [])
      [.localGet rprMessageParam, .i32Load .uint32 (rprU32 Concrete.headerAux1Offset),
       .localSet rprLengthLocal] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction_unfold,
      valCheckLoadPhysical, hCtxMem, hMsg, hLen, Bind.bind, Except.bind, pure,
      Except.pure, Option.mapM, Option.map]
    rfl
  have hStepRecHead : checkInstructions ctx (some []) [
      rprAppendHeader floorReportDescriptor,
      .i32Load .uint32 (rprU32 ResidentPanicReport.overflowOffset),
      .ifElse [.ret] [],
      rprAppendHeader floorReportDescriptor,
      .i32Load .uint32 (rprU32 ResidentPanicReport.usedOffset),
      .localSet rprUsedLocal,
      .i32Const .uint32 (rprU32 floorReportDescriptor.capacity),
      .localGet rprUsedLocal,
      .i32Sub,
      .localSet rprRemainingLocal] = .ok { fallthrough := some [], branches := [] } := by
    simp only [rprAppendHeader, ctx, checkInstructions_cons, checkInstructions_nil,
      checkInstruction_unfold, valCheckLoadPhysical, valCheckBinaryPhysical, valRepKind,
      mergeFallthrough, hCtxMem, hUsed, hRem, Bind.bind, Except.bind, pure,
      Except.pure, Option.mapM, Option.map]
    rfl
  have hStepOv1 : checkInstructions ctx (some []) (rprAppendOverflowWhen floorReportDescriptor [
      .localGet rprRemainingLocal,
      .i32Const .uint32 (rprU32 ResidentPanicReport.recordHeaderBytes),
      .i32LtU]) = .ok { fallthrough := some [], branches := [] } := by
    simp only [rprAppendOverflowWhen, rprAppendHeader, List.cons_append, List.nil_append,
      ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction_unfold,
      valCheckStorePhysical, valCheckBinaryPhysical, valRepKind, mergeFallthrough,
      hCtxMem, hRem, Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have hStepOv2 : checkInstructions ctx (some []) (rprAppendOverflowWhen floorReportDescriptor [
      .localGet rprRemainingLocal,
      .i32Const .uint32 (rprU32 ResidentPanicReport.recordHeaderBytes),
      .i32Sub,
      .localGet rprLengthLocal,
      .i32LtU]) = .ok { fallthrough := some [], branches := [] } := by
    simp only [rprAppendOverflowWhen, rprAppendHeader, List.cons_append, List.nil_append,
      ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction_unfold,
      valCheckStorePhysical, valCheckBinaryPhysical, valRepKind, mergeFallthrough,
      hCtxMem, hRem, hLen, Bind.bind, Except.bind, pure, Except.pure,
      Option.mapM, Option.map]
    rfl
  have hStepSetRec : checkInstructions ctx (some []) [
      .localGet rprUsedLocal,
      .i32Const .uint32 (rprU32 (floorReportDescriptor.start + ResidentPanicReport.reportHeaderBytes)),
      .i32Add,
      .localSet rprRecordLocal] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction_unfold,
      valCheckBinaryPhysical, valRepKind, hUsed, hRec, Bind.bind, Except.bind, pure,
      Except.pure, Option.mapM, Option.map]
    rfl
  have hStepCopy : checkInstructions ctx (some []) [
      .i32Const .uint32 0,
      .localSet rprIndexLocal,
      .loop rprCopyLoop [
        .localGet rprIndexLocal,
        .localGet rprLengthLocal,
        .i32LtU,
        .ifElse [
          .localGet rprRecordLocal,
          .localGet rprIndexLocal,
          .i32Add,
          .localGet rprMessageParam,
          .localGet rprIndexLocal,
          .i32Add,
          .i32Load8U .uint32 (rprU32 Concrete.headerBytes),
          .i32Store8 .uint32 (rprU32 ResidentPanicReport.recordHeaderBytes),
          .localGet rprIndexLocal,
          .i32Const .uint32 1,
          .i32Add,
          .localSet rprIndexLocal,
          .br rprCopyLoop] []]] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction_unfold,
      valCheckLoadPhysical, valCheckStorePhysical, valCheckBinaryPhysical, valRepKind,
      mergeFallthrough, CheckContext.findLabel?, hCtxMem, hMsg, hRec, hLen, hIdx,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have hStepTail : checkInstructions ctx (some []) [
      .localGet rprRecordLocal,
      .localGet rprLengthLocal,
      .i32Store .uint32 0,
      rprAppendHeader floorReportDescriptor,
      .localGet rprUsedLocal,
      .i32Const .uint32 (rprU32 ResidentPanicReport.recordHeaderBytes),
      .i32Add,
      .localGet rprLengthLocal,
      .i32Add,
      .i32Store .uint32 (rprU32 ResidentPanicReport.usedOffset),
      .ret] = .ok { fallthrough := none, branches := [] } := by
    simp only [rprAppendHeader, ctx, checkInstructions_cons, checkInstructions_nil,
      checkInstruction_unfold, valCheckStorePhysical, valCheckBinaryPhysical, valRepKind,
      hCtxMem, hUsed, hRec, hLen, Bind.bind, Except.bind, pure, Except.pure,
      Option.mapM, Option.map]
    rfl
  refine validateFunction_ok_of_nodup m fn hLocNd hLabNd { fallthrough := none, branches := [] }
    ?_ rfl (fun _ h => by cases h)
  change checkInstructions ctx (some []) fn.body = _
  simp only [fn, ResidentPanicReport.appendFunction, rprAppendRecord, linker_checkInstructions_append,
    hStepReq, hStepLen, hStepRecHead, hStepOv1, hStepOv2, hStepSetRec, hStepCopy, hStepTail,
    Bind.bind, Except.bind, pure, Except.pure, List.append_nil]

theorem refineFunctionLocals_empty (fn : Function) :
    ResidentCallSite.refineFunctionLocals #[] fn = fn := by
  have hOnce : ∀ s, rcsStateFn (rcsRefineOnce #[] s) = rcsStateFn s := by
    intro s
    unfold rcsRefineOnce
    dsimp only
    cases hf : rcsStateFn s with
    | mk nm ps rs ls bd =>
        congr 1
        apply Array.ext'
        simp only [Array.toList_map]
        exact List.map_id _
  have hLoop : ∀ n s, rcsStateFn (ResidentCallSite.refineFunctionLocals.loop #[] n s) = rcsStateFn s := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ k ih =>
        intro s
        unfold ResidentCallSite.refineFunctionLocals.loop
        dsimp only
        split
        · exact hOnce s
        · rw [ih]; exact hOnce s
  unfold ResidentCallSite.refineFunctionLocals
  exact hLoop _ _

@[simp] def NoCheckedDecInstr : Instruction → Prop
  | .call (.runtime (.dec _ true _)) => False
  | .block _ body | .loop _ body => ∀ i ∈ body, NoCheckedDecInstr i
  | .ifElse t e => (∀ i ∈ t, NoCheckedDecInstr i) ∧ (∀ i ∈ e, NoCheckedDecInstr i)
  | _ => True

theorem specializeCheckedDecrementInstructions_no_dec (locals : LocalKinds) :
    ∀ (instrs : List Instruction),
      (∀ i ∈ instrs, NoCheckedDecInstr i) →
      rrSpecDecInstrs locals instrs = instrs
  | [], _ => by unfold rrSpecDecInstrs; rfl
  | .localGet value :: .call (.runtime (.dec amount true objF)) :: rest, hNo =>
      False.elim (by simpa [NoCheckedDecInstr] using hNo _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | instr :: rest, hNo => by
      have hNot1 : ¬ (∃ value amount objF tail,
          instr = .localGet value ∧ rest = .call (.runtime (.dec amount true objF)) :: tail) := by
        rintro ⟨_, _, _, _, _, hEq⟩
        have hBad := hNo _ (List.mem_cons_of_mem _ (hEq ▸ List.mem_cons_self))
        simp [NoCheckedDecInstr] at hBad
      have hHead := hNo instr List.mem_cons_self
      have hRest := specializeCheckedDecrementInstructions_no_dec locals rest
        (fun i hi => hNo i (List.mem_cons_of_mem _ hi))
      have hStep : rrSpecDecInstrs locals (instr :: rest) =
          (match instr with
          | .block label body => .block label (rrSpecDecInstrs locals body)
          | .loop label body => .loop label (rrSpecDecInstrs locals body)
          | .ifElse thenBody elseBody =>
              .ifElse (rrSpecDecInstrs locals thenBody) (rrSpecDecInstrs locals elseBody)
          | other => other) :: rrSpecDecInstrs locals rest := by
        cases instr with
        | localGet v =>
            cases rest with
            | nil => conv => lhs; unfold rrSpecDecInstrs
            | cons i2 r2 =>
                cases i2 with
                | call t =>
                    cases t with
                    | declaration _ => conv => lhs; unfold rrSpecDecInstrs
                    | runtime op =>
                        cases op with
                        | dec a ck o =>
                            cases ck with
                            | false => conv => lhs; unfold rrSpecDecInstrs
                            | true => exact absurd ⟨v, a, o, r2, rfl, rfl⟩ hNot1
                        | _ => conv => lhs; unfold rrSpecDecInstrs
                | _ => conv => lhs; unfold rrSpecDecInstrs
        | _ => conv => lhs; unfold rrSpecDecInstrs
      rw [hStep, hRest]
      congr 1
      cases instr with
      | block label body =>
          dsimp only
          rw [specializeCheckedDecrementInstructions_no_dec locals body (by simpa using hHead)]
      | loop label body =>
          dsimp only
          rw [specializeCheckedDecrementInstructions_no_dec locals body (by simpa using hHead)]
      | ifElse t e =>
          simp only [NoCheckedDecInstr] at hHead
          dsimp only
          rw [specializeCheckedDecrementInstructions_no_dec locals t hHead.1,
            specializeCheckedDecrementInstructions_no_dec locals e hHead.2]
      | _ => rfl
termination_by instrs => sizeOf instrs
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

@[simp] def NoDirectSelfCall (fnName : Name) : Instruction → Prop
  | .call (.declaration callee) => callee ≠ fnName
  | .block _ body | .loop _ body => ∀ i ∈ body, NoDirectSelfCall fnName i
  | .ifElse t e => (∀ i ∈ t, NoDirectSelfCall fnName i) ∧ (∀ i ∈ e, NoDirectSelfCall fnName i)
  | _ => True

private theorem containsDirectSelfTailCall_false_of_no_self (fn : Function) :
    ∀ (instrs : List Instruction),
      (∀ i ∈ instrs, NoDirectSelfCall fn.name i) →
      tcContainsSelf fn instrs = false
  | [], _ => rfl
  | [.call (.declaration callee), .ret], h => by
      have hNe : callee ≠ fn.name := by simpa using h _ List.mem_cons_self
      simp [tcContainsSelf, hNe]
  | [.call (.declaration callee), .localSet result, .localGet returned, .ret], h => by
      have hNe : callee ≠ fn.name := by simpa using h _ List.mem_cons_self
      simp [tcContainsSelf, hNe]
  | instr :: rest, h => by
      have hHead := h instr List.mem_cons_self
      have hRest := containsDirectSelfTailCall_false_of_no_self fn rest
        (fun i hi => h i (List.mem_cons_of_mem _ hi))
      have hInstr : tcInstrContainsSelf fn instr = false := by
        cases instr with
        | block _ body => exact containsDirectSelfTailCall_false_of_no_self fn body (by simpa using hHead)
        | loop _ body => exact containsDirectSelfTailCall_false_of_no_self fn body (by simpa using hHead)
        | ifElse t e =>
            simp only [NoDirectSelfCall] at hHead
            simp only [tcInstrContainsSelf,
              containsDirectSelfTailCall_false_of_no_self fn t hHead.1,
              containsDirectSelfTailCall_false_of_no_self fn e hHead.2]
            rfl
        | _ => rfl
      cases instr with
      | call t =>
          cases t with
          | declaration callee =>
              have hNe : callee ≠ fn.name := by simpa using hHead
              cases rest with
              | nil =>
                  conv => lhs; unfold tcContainsSelf
                  rw [hInstr, hRest]; rfl
              | cons i2 r2 =>
                  cases i2 with
                  | ret =>
                      cases r2 with
                      | nil =>
                          conv => lhs; unfold tcContainsSelf
                          simp [hNe]
                      | cons _ _ =>
                          conv => lhs; unfold tcContainsSelf
                          rw [hInstr, hRest]; rfl
                  | localSet _ =>
                      cases r2 with
                      | nil =>
                          conv => lhs; unfold tcContainsSelf
                          rw [hInstr, hRest]; rfl
                      | cons i3 r3 =>
                          cases i3 with
                          | localGet _ =>
                              cases r3 with
                              | nil =>
                                  conv => lhs; unfold tcContainsSelf
                                  rw [hInstr, hRest]; rfl
                              | cons i4 r4 =>
                                  cases i4 with
                                  | ret =>
                                      cases r4 with
                                      | nil =>
                                          conv => lhs; unfold tcContainsSelf
                                          simp [hNe]
                                      | cons _ _ =>
                                          conv => lhs; unfold tcContainsSelf
                                          rw [hInstr, hRest]; rfl
                                  | _ =>
                                      conv => lhs; unfold tcContainsSelf
                                      rw [hInstr, hRest]; rfl
                          | _ =>
                              conv => lhs; unfold tcContainsSelf
                              rw [hInstr, hRest]; rfl
                  | _ =>
                      conv => lhs; unfold tcContainsSelf
                      rw [hInstr, hRest]; rfl
          | runtime _ =>
              conv => lhs; unfold tcContainsSelf
              rw [hInstr, hRest]; rfl
      | _ =>
          conv => lhs; unfold tcContainsSelf
          rw [hInstr, hRest]; rfl
termination_by instrs => sizeOf instrs
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

@[simp] def LinkerNoRuntimeOpInstr : Instruction → Prop
  | .call (.runtime _) => False
  | .block _ body | .loop _ body => ∀ i ∈ body, LinkerNoRuntimeOpInstr i
  | .ifElse t e => (∀ i ∈ t, LinkerNoRuntimeOpInstr i) ∧ (∀ i ∈ e, LinkerNoRuntimeOpInstr i)
  | _ => True

theorem collectRuntimeOpsFromInstrs_no_ops :
    ∀ (instrs : List Instruction) (acc : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ i ∈ instrs, LinkerNoRuntimeOpInstr i) →
      instrs.foldl collectRuntimeOpsFrom.collectInstruction acc = acc
  | [], acc, _ => rfl
  | instr :: rest, acc, h => by
      have hHead := h instr List.mem_cons_self
      have hOne : collectRuntimeOpsFrom.collectInstruction acc instr = acc := by
        cases instr with
        | call t =>
            cases t with
            | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
            | runtime _ => simp at hHead
        | block _ body =>
            unfold collectRuntimeOpsFrom.collectInstruction
            exact collectRuntimeOpsFromInstrs_no_ops body acc (by simpa using hHead)
        | loop _ body =>
            unfold collectRuntimeOpsFrom.collectInstruction
            exact collectRuntimeOpsFromInstrs_no_ops body acc (by simpa using hHead)
        | ifElse t e =>
            simp only [LinkerNoRuntimeOpInstr] at hHead
            unfold collectRuntimeOpsFrom.collectInstruction
            rw [collectRuntimeOpsFromInstrs_no_ops t acc hHead.1,
              collectRuntimeOpsFromInstrs_no_ops e acc hHead.2]
        | _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
      simp only [List.foldl_cons, hOne]
      exact collectRuntimeOpsFromInstrs_no_ops rest acc (fun i hi => h i (List.mem_cons_of_mem _ hi))
termination_by instrs => sizeOf instrs
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem collectRuntimeOpsFrom_no_ops (ops : Array RuntimeOp) (fns : Array Function)
    (h : ∀ f ∈ fns, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i) :
    collectRuntimeOpsFrom ops fns = ops := by
  unfold collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  have go : ∀ (fs : List Function) (acc : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fs, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i) →
      fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) acc = acc := by
    intro fs acc hfs
    induction fs generalizing acc with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.foldl_cons,
          collectRuntimeOpsFromInstrs_no_ops f.body acc (hfs f List.mem_cons_self)]
        exact ih acc (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
  rw [go fns.toList _ (fun f hf => h f (Array.mem_toList_iff.mp hf))]

theorem collectRuntimeOps_eq_empty_of_no_ops (fns : Array Function)
    (h : ∀ f ∈ fns, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i) :
    collectRuntimeOps fns = #[] :=
  collectRuntimeOpsFrom_no_ops #[] fns h

theorem list_map_eq_self_of_forall {α : Type} (l : List α) (f : α → α)
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private def instrNoCheckedDec : Instruction → Bool
  | .call (.runtime (.dec _ true _)) => false
  | .block _ body | .loop _ body => body.all instrNoCheckedDec
  | .ifElse t e => t.all instrNoCheckedDec && e.all instrNoCheckedDec
  | _ => true
termination_by i => sizeOf i

private theorem noCheckedDecInstr_of_bool :
    ∀ (i : Instruction), instrNoCheckedDec i = true → NoCheckedDecInstr i := by
  intro i h
  cases hi : i with
  | call t =>
      cases t with
      | declaration _ => simp [NoCheckedDecInstr]
      | runtime op =>
          cases op with
          | dec _ ck _ =>
              cases ck with
              | true => subst hi; simp [instrNoCheckedDec] at h
              | false => simp [NoCheckedDecInstr]
          | _ => simp [NoCheckedDecInstr]
  | block _ body =>
      simp only [NoCheckedDecInstr]
      intro x hx
      have hAll : body.all instrNoCheckedDec = true := by subst hi; simpa [instrNoCheckedDec] using h
      exact noCheckedDecInstr_of_bool x (List.all_eq_true.mp hAll x hx)
  | loop _ body =>
      simp only [NoCheckedDecInstr]
      intro x hx
      have hAll : body.all instrNoCheckedDec = true := by subst hi; simpa [instrNoCheckedDec] using h
      exact noCheckedDecInstr_of_bool x (List.all_eq_true.mp hAll x hx)
  | ifElse t e =>
      simp only [NoCheckedDecInstr]
      have hAnd : t.all instrNoCheckedDec = true ∧ e.all instrNoCheckedDec = true := by
        subst hi; simpa [instrNoCheckedDec, Bool.and_eq_true] using h
      exact ⟨fun x hx => noCheckedDecInstr_of_bool x (List.all_eq_true.mp hAnd.1 x hx),
             fun x hx => noCheckedDecInstr_of_bool x (List.all_eq_true.mp hAnd.2 x hx)⟩
  | _ => simp [NoCheckedDecInstr]
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    have hSz := List.sizeOf_lt_of_mem hx
    simp_wf
    omega

def instrNoDirectSelfCall (fnName : Name) : Instruction → Bool
  | .call (.declaration callee) => callee != fnName
  | .block _ body | .loop _ body => body.all (instrNoDirectSelfCall fnName)
  | .ifElse t e => t.all (instrNoDirectSelfCall fnName) && e.all (instrNoDirectSelfCall fnName)
  | _ => true
termination_by i => sizeOf i

theorem noDirectSelfCall_of_bool (fnName : Name) :
    ∀ (i : Instruction), instrNoDirectSelfCall fnName i = true → NoDirectSelfCall fnName i := by
  intro i h
  cases hi : i with
  | call t =>
      cases t with
      | declaration callee =>
          simp only [NoDirectSelfCall]
          subst hi; simpa [instrNoDirectSelfCall, bne_iff_ne] using h
      | runtime _ => simp [NoDirectSelfCall]
  | block _ body =>
      simp only [NoDirectSelfCall]
      intro x hx
      have hAll : body.all (instrNoDirectSelfCall fnName) = true := by
        subst hi; simpa [instrNoDirectSelfCall] using h
      exact noDirectSelfCall_of_bool fnName x (List.all_eq_true.mp hAll x hx)
  | loop _ body =>
      simp only [NoDirectSelfCall]
      intro x hx
      have hAll : body.all (instrNoDirectSelfCall fnName) = true := by
        subst hi; simpa [instrNoDirectSelfCall] using h
      exact noDirectSelfCall_of_bool fnName x (List.all_eq_true.mp hAll x hx)
  | ifElse t e =>
      simp only [NoDirectSelfCall]
      have hAnd : t.all (instrNoDirectSelfCall fnName) = true ∧
          e.all (instrNoDirectSelfCall fnName) = true := by
        subst hi; simpa [instrNoDirectSelfCall, Bool.and_eq_true] using h
      exact ⟨fun x hx => noDirectSelfCall_of_bool fnName x (List.all_eq_true.mp hAnd.1 x hx),
             fun x hx => noDirectSelfCall_of_bool fnName x (List.all_eq_true.mp hAnd.2 x hx)⟩
  | _ => simp [NoDirectSelfCall]
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    have hSz := List.sizeOf_lt_of_mem hx
    simp_wf
    omega

private def instrNoRuntimeOp : Instruction → Bool
  | .call (.runtime _) => false
  | .block _ body | .loop _ body => body.all instrNoRuntimeOp
  | .ifElse t e => t.all instrNoRuntimeOp && e.all instrNoRuntimeOp
  | _ => true
termination_by i => sizeOf i

private theorem noRuntimeOpInstr_of_bool :
    ∀ (i : Instruction), instrNoRuntimeOp i = true → LinkerNoRuntimeOpInstr i := by
  intro i h
  cases hi : i with
  | call t =>
      cases t with
      | declaration _ => simp [LinkerNoRuntimeOpInstr]
      | runtime _ => subst hi; simp [instrNoRuntimeOp] at h
  | block _ body =>
      simp only [LinkerNoRuntimeOpInstr]
      intro x hx
      have hAll : body.all instrNoRuntimeOp = true := by subst hi; simpa [instrNoRuntimeOp] using h
      exact noRuntimeOpInstr_of_bool x (List.all_eq_true.mp hAll x hx)
  | loop _ body =>
      simp only [LinkerNoRuntimeOpInstr]
      intro x hx
      have hAll : body.all instrNoRuntimeOp = true := by subst hi; simpa [instrNoRuntimeOp] using h
      exact noRuntimeOpInstr_of_bool x (List.all_eq_true.mp hAll x hx)
  | ifElse t e =>
      simp only [LinkerNoRuntimeOpInstr]
      have hAnd : t.all instrNoRuntimeOp = true ∧ e.all instrNoRuntimeOp = true := by
        subst hi; simpa [instrNoRuntimeOp, Bool.and_eq_true] using h
      exact ⟨fun x hx => noRuntimeOpInstr_of_bool x (List.all_eq_true.mp hAnd.1 x hx),
             fun x hx => noRuntimeOpInstr_of_bool x (List.all_eq_true.mp hAnd.2 x hx)⟩
  | _ => simp [LinkerNoRuntimeOpInstr]
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    have hSz := List.sizeOf_lt_of_mem hx
    simp_wf
    omega

theorem appendFunction_no_runtime_ops :
    ∀ i ∈ (ResidentPanicReport.appendFunction floorReportDescriptor).body, LinkerNoRuntimeOpInstr i := by
  have hAll : (ResidentPanicReport.appendFunction floorReportDescriptor).body.all instrNoRuntimeOp = true := by
    decide +kernel
  exact fun i hi => noRuntimeOpInstr_of_bool i (List.all_eq_true.mp hAll i hi)

theorem resetFunction_no_runtime_ops :
    ∀ i ∈ (ResidentPanicReport.resetFunction floorReportDescriptor).body, LinkerNoRuntimeOpInstr i := by
  have hAll : (ResidentPanicReport.resetFunction floorReportDescriptor).body.all instrNoRuntimeOp = true := by
    decide +kernel
  exact fun i hi => noRuntimeOpInstr_of_bool i (List.all_eq_true.mp hAll i hi)

theorem appendFunction_no_checked_dec :
    ∀ i ∈ (ResidentPanicReport.appendFunction floorReportDescriptor).body, NoCheckedDecInstr i := by
  have hAll : (ResidentPanicReport.appendFunction floorReportDescriptor).body.all instrNoCheckedDec = true := by
    decide +kernel
  exact fun i hi => noCheckedDecInstr_of_bool i (List.all_eq_true.mp hAll i hi)

theorem resetFunction_no_checked_dec :
    ∀ i ∈ (ResidentPanicReport.resetFunction floorReportDescriptor).body, NoCheckedDecInstr i := by
  have hAll : (ResidentPanicReport.resetFunction floorReportDescriptor).body.all instrNoCheckedDec = true := by
    decide +kernel
  exact fun i hi => noCheckedDecInstr_of_bool i (List.all_eq_true.mp hAll i hi)

theorem appendFunction_no_self_call :
    ∀ i ∈ (ResidentPanicReport.appendFunction floorReportDescriptor).body,
      NoDirectSelfCall (ResidentPanicReport.appendFunction floorReportDescriptor).name i := by
  have hAll : (ResidentPanicReport.appendFunction floorReportDescriptor).body.all
      (instrNoDirectSelfCall (ResidentPanicReport.appendFunction floorReportDescriptor).name) = true := by
    decide +kernel
  exact fun i hi => noDirectSelfCall_of_bool _ i (List.all_eq_true.mp hAll i hi)

theorem resetFunction_no_self_call :
    ∀ i ∈ (ResidentPanicReport.resetFunction floorReportDescriptor).body,
      NoDirectSelfCall (ResidentPanicReport.resetFunction floorReportDescriptor).name i := by
  have hAll : (ResidentPanicReport.resetFunction floorReportDescriptor).body.all
      (instrNoDirectSelfCall (ResidentPanicReport.resetFunction floorReportDescriptor).name) = true := by
    decide +kernel
  exact fun i hi => noDirectSelfCall_of_bool _ i (List.all_eq_true.mp hAll i hi)

theorem tailCall_rewriteFunction_eq_of_no_self (fn : Function)
    (hNo : ∀ i ∈ fn.body, NoDirectSelfCall fn.name i) :
    (TailCall.rewriteFunction fn).1 = fn := by
  unfold TailCall.rewriteFunction
  rw [containsDirectSelfTailCall_false_of_no_self fn fn.body hNo]
  rfl

private theorem validateOperations_ok_of_all :
    ∀ (ops : List RuntimeOp) (idx : Nat),
      (∀ op ∈ ops, op.abiWellFormed = true) →
      (∀ op ∈ ops, op.isClosure = false) →
      validateOperations ops idx = .ok ()
  | [], _, _, _ => rfl
  | op :: rest, idx, hWF, hNoClo => by
      simp only [validateOperations, hWF op List.mem_cons_self,
        hNoClo op List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
      exact validateOperations_ok_of_all rest (idx + 1)
        (fun o ho => hWF o (List.mem_cons_of_mem _ ho))
        (fun o ho => hNoClo o (List.mem_cons_of_mem _ ho))

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ (xs : List α) (n : Nat) (x : α) (i : Nat), (x, i) ∈ xs.zipIdx n → x ∈ xs
  | [], _, _, _, h => by simp at h
  | y :: ys, n, x, i, h => by
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩ | hRest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx ys (n + 1) x i hRest)

theorem forIn_list_except_ok {α ε : Type} (xs : List α)
    (f : α → Unit → Except ε (ForInStep Unit))
    (h : ∀ x ∈ xs, f x () = .ok (.yield ())) :
    (forIn xs () f) = .ok () := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.forIn_cons, h x List.mem_cons_self, Bind.bind, Except.bind]
      exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem forIn_array_except_ok {α ε : Type} (xs : Array α)
    (f : α → Unit → Except ε (ForInStep Unit))
    (h : ∀ x ∈ xs, f x () = .ok (.yield ())) :
    (forIn xs () f) = .ok () := by
  rw [← Array.forIn_toList]
  exact forIn_list_except_ok xs.toList f (fun x hx => h x (Array.mem_toList_iff.mp hx))

private theorem forM_array_except_ok {α ε : Type} (xs : Array α)
    (f : α → Except ε Unit)
    (h : ∀ x ∈ xs, f x = .ok ()) :
    xs.forM f = .ok () := by
  simp only [Array.forM, ← Array.foldlM_toList]
  have go : ∀ (ys : List α), (∀ x ∈ ys, f x = .ok ()) →
      ys.foldlM (fun _ x => f x) () = .ok () := by
    intro ys hys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
        simp only [List.foldlM_cons, hys y List.mem_cons_self, Bind.bind, Except.bind]
        exact ih (fun z hz => hys z (List.mem_cons_of_mem _ hz))
  exact go xs.toList (fun x hx => h x (Array.mem_toList_iff.mp hx))

theorem validateModule_ok_of_parts (m : Fir.Wasm.Module)
    (hFnNd : (m.functions.map (·.name)).toList.Nodup)
    (hCdNd : m.closureDispatch.toList.Nodup)
    (hDescNd : m.closureDescriptors.toList.Nodup)
    (hOpsClosure : ∀ op ∈ m.runtimeOperations,
      (∀ n, op.closureTarget? = some n → n ∈ m.closureDispatch) ∧
      (∀ d, op.closureDescriptor? = some d → d ∈ m.closureDescriptors))
    (hCover : runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) = true)
    (hOpsWF : ∀ op ∈ m.runtimeOperations, op.abiWellFormed = true)
    (hOpsNoClo : ∀ op ∈ m.runtimeOperations, op.isClosure = false)
    (hImpPre : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 = .ok ())
    (hImpKeyNd : (m.imports.map (·.key)).toList.Nodup)
    (hImpNameNd : (m.imports.map fun i => (i.moduleName, i.itemName)).toList.Nodup)
    (hDeclNd : ((m.imports.filterMap (·.declaration?)) ++ m.functions.map (·.name)).toList.Nodup)
    (hExpNd : m.exports.toList.Nodup)
    (hExpIn : ∀ e ∈ m.exports, e ∈ m.functions.map (·.name))
    (hMemOk : match m.memory with
      | some mem =>
          mem.pagesMin.toNat ≤ 65536 ∧
          (∀ pMax, mem.pagesMax = some pMax → mem.pagesMin.toNat ≤ pMax.toNat ∧ pMax.toNat ≤ 65536) ∧
          (∀ expName, mem.exportName = some expName → ∀ e ∈ m.exports, e.toString ≠ expName) ∧
          (∀ seg ∈ m.dataSegments, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536)
      | none => m.dataSegments.isEmpty = true)
    (hInitNd : m.initializers.toList.Nodup)
    (hInitSig : ∀ init ∈ m.initializers,
      ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
        sig.params.isEmpty = true ∧ sig.results.size = 1)
    (hLazyOk : m.lazyCacheInitializersValid = true)
    (hGlobOk : ∀ g ∈ m.globals, g.kind.valueType = g.init.valueType)
    (hFnsOk : ∀ fn ∈ m.functions, Fir.Wasm.validateFunction m fn = .ok ()) :
    Fir.Wasm.validateModule m = .ok () := by
  have hShape : valModuleShapeWithIndex m.checkIndex m = .ok () := by
    unfold valModuleShapeWithIndex
    dsimp only
    have hD1 := firstDuplicateIndexed?_none_of_nodup_gen (m.functions.map (·.name)) hFnNd
    have hD2 := firstDuplicateIndexed?_none_of_nodup_gen m.closureDispatch hCdNd
    have hD3 := firstDuplicateIndexed?_none_of_nodup_gen m.closureDescriptors hDescNd
    have hD4 := firstDuplicateIndexed?_none_of_nodup_gen (m.imports.map (·.key)) hImpKeyNd
    have hD5 := firstDuplicateIndexed?_none_of_nodup_gen (m.imports.map fun i => (i.moduleName, i.itemName)) hImpNameNd
    have hD6 := firstDuplicateIndexed?_none_of_nodup_gen
      ((m.imports.filterMap (·.declaration?)) ++ m.functions.map (·.name)) hDeclNd
    have hD7 := firstDuplicateIndexed?_none_of_nodup_gen m.exports hExpNd
    have hD8 := firstDuplicateIndexed?_none_of_nodup_gen m.initializers hInitNd
    have hValOps := validateOperations_ok_of_all m.runtimeOperations.toList 0
      (fun op hop => hOpsWF op (Array.mem_toList_iff.mp hop))
      (fun op hop => hOpsNoClo op (Array.mem_toList_iff.mp hop))
    rw [hD1, hD2, hD3]
    dsimp only [Bind.bind, Except.bind]
    rw [forIn_array_except_ok (h := by
      intro op hop
      have ⟨hCT, hCD⟩ := hOpsClosure op hop
      cases h1 : op.closureTarget? with
      | none =>
          cases h2 : op.closureDescriptor? with
          | none => rfl
          | some d =>
              have hIn := (ecHashSetContainsIff m.closureDescriptors d).mpr (hCD d h2)
              simp [hIn, pure, Except.pure]
      | some n =>
          have hIn1 := (ecHashSetContainsIff m.closureDispatch n).mpr (hCT n h1)
          simp only [hIn1, ↓reduceIte]
          cases h2 : op.closureDescriptor? with
          | none => rfl
          | some d =>
              have hIn2 := (ecHashSetContainsIff m.closureDescriptors d).mpr (hCD d h2)
              simp [hIn2, pure, Except.pure])]
    rw [hCover, hValOps, hImpPre, hD4, hD5, hD6, hD7]
    simp only [↓reduceIte, pure, Except.pure]
    rw [forIn_array_except_ok (h := by
      intro e he
      have hIn := (ecHashSetContainsIff (m.functions.map (·.name)) e).mpr (hExpIn e he)
      simp [hIn])]
    dsimp only
    have hTailFinish : ∀ (r : Except SymbolicError Unit),
        r = (do
          if (valFirstDup? m.initializers).isSome then
            throw (SymbolicError.invalidInitializer m.initializers[0]!)
          for initializer in m.initializers do
            let some signature := m.checkIndex.callSignature? (.declaration initializer) |
              throw (SymbolicError.invalidInitializer initializer)
            unless signature.params.isEmpty && signature.results.size == 1 do
              throw (SymbolicError.invalidInitializer initializer)
          for (global, index) in m.globals.toList.zipIdx do
            unless global.kind.valueType == global.init.valueType do
              throw (SymbolicError.invalidGlobalInitializer index)) →
        r = .ok () := by
      intro r hr; rw [hr]
      rw [hD8]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
        pure, Except.pure]
      rw [forIn_array_except_ok (h := by
        intro init hinit
        obtain ⟨sig, hSig, hP, hR⟩ := hInitSig init hinit
        simp [hSig, hP, hR])]
      dsimp only
      rw [forIn_list_except_ok (h := by
        intro ⟨g, idx⟩ hMem
        have hg : g ∈ m.globals := Array.mem_toList_iff.mp (mem_of_mem_zipIdx m.globals.toList 0 g idx hMem)
        simp [hGlobOk g hg])]
    cases hM : m.memory with
    | none =>
        rw [hM] at hMemOk
        simp only [hMemOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hTailFinish _ rfl
    | some mem =>
        rw [hM] at hMemOk
        obtain ⟨hMin, hMax, hExpCol, hData⟩ := hMemOk
        have hExpAny : ∀ expName, mem.exportName = some expName →
            m.exports.any (·.toString == expName) = false := by
          intro expName hEN
          cases hAny : m.exports.any (·.toString == expName) with
          | false => rfl
          | true =>
              obtain ⟨i, hi, hEq⟩ := Array.any_iff_exists.mp hAny
              exact absurd (beq_iff_eq.mp hEq.2.2) (hExpCol expName hEN m.exports[i] (Array.getElem_mem hEq.2.1))
        simp only [hMin, ↓reduceIte]
        have hFinishData : ∀ (r : Except SymbolicError Unit),
            r = (do
              for (segment, index) in m.dataSegments.toList.zipIdx do
                unless segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 do
                  throw (SymbolicError.dataSegmentOutOfBounds index)
              if (valFirstDup? m.initializers).isSome then
                throw (SymbolicError.invalidInitializer m.initializers[0]!)
              for initializer in m.initializers do
                let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                  throw (SymbolicError.invalidInitializer initializer)
                unless signature.params.isEmpty && signature.results.size == 1 do
                  throw (SymbolicError.invalidInitializer initializer)
              for (global, index) in m.globals.toList.zipIdx do
                unless global.kind.valueType == global.init.valueType do
                  throw (SymbolicError.invalidGlobalInitializer index)) →
            r = .ok () := by
          intro r hr; rw [hr]
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          rw [forIn_list_except_ok (h := by
            intro ⟨seg, idx⟩ hMem
            have hs : seg ∈ m.dataSegments := Array.mem_toList_iff.mp (mem_of_mem_zipIdx m.dataSegments.toList 0 seg idx hMem)
            simp [hData seg hs])]
          dsimp only
          exact hTailFinish _ rfl
        cases hPM : mem.pagesMax with
        | none =>
            cases hEN : mem.exportName with
            | none => exact hFinishData _ rfl
            | some en =>
                simp only [hExpAny en hEN, Bool.false_eq_true, ↓reduceIte]
                exact hFinishData _ rfl
        | some pMax =>
            obtain ⟨h1, h2⟩ := hMax pMax hPM
            simp only [h1, h2, decide_true, Bool.and_true, ↓reduceIte]
            cases hEN : mem.exportName with
            | none => exact hFinishData _ rfl
            | some en =>
                simp only [hExpAny en hEN, Bool.false_eq_true, ↓reduceIte]
                exact hFinishData _ rfl
  have hLazy : valLazyCacheInitializers m = .ok () := by
    unfold valLazyCacheInitializers
    simp [hLazyOk, pure, Except.pure]
  have hFns : m.functions.forM (valFunctionWithIndex m.checkIndex m) = .ok () :=
    forM_array_except_ok m.functions (valFunctionWithIndex m.checkIndex m) hFnsOk
  unfold Fir.Wasm.validateModule
  simp only [hShape, hLazy, hFns, Bind.bind, Except.bind]

/-- Counterexample 1 (`bugs/FIR-BUG-wasm-none-binary-linker-rewrite-probe-name.md`):
a single-declaration module named `_fir_resident_link_rewrite_probe` that passes
`Accepted` and `binaryBackend.Supported` yet fails `ResidentPanicReport.link`
and `compileBinaryArtifact`. -/
def probeNameCounterexampleDecl : LCNF.Decl .impure := {
  name := `_fir_resident_link_rewrite_probe
  levelParams := []
  type := LCNF.ImpureType.uint32
  params := #[{ fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.uint32, borrow := false }]
  value := .code (.return ⟨`u⟩)
  inlineAttr? := none
}

def probeNameCounterexampleProgram : ImpureProgram :=
  { decls := #[probeNameCounterexampleDecl] }

def probeNameCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram probeNameCounterexampleProgram

private theorem probeNameCounterexample_hygienic :
    ImpureHygiene.declHygienic probeNameCounterexampleDecl = true := by
  simp [ImpureHygiene.declHygienic, probeNameCounterexampleDecl, ImpureHygiene.paramIds,
    ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
    bindersUnique_go_nil, ImpureHygiene.codeScoped, LCNF.ImpureType.uint32]

theorem probeNameCounterexample_accepted :
    Accepted probeNameCounterexampleModule `_fir_resident_link_rewrite_probe := by
  refine .of_tier1 ?_ (by decide +kernel)
  unfold Spec.checkTier1Ownership Spec.checkWith
  have hMod : Spec.checkModule .bits32 probeNameCounterexampleModule = true := by
    have hHyg := probeNameCounterexample_hygienic
    have hChk : (Spec.Check.declaration .bits32 .leanC probeNameCounterexampleProgram
        probeNameCounterexampleDecl).isOk = true := by decide +kernel
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC probeNameCounterexampleProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']
        intro d hd
        simp only [probeNameCounterexampleProgram, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; exact hHyg
      · rw [Array.all_eq_true']
        intro d hd
        simp only [probeNameCounterexampleProgram, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; exact hChk
    simp only [Spec.checkModule, probeNameCounterexampleModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']
    intro d hd
    simp only [probeNameCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    subst hd; decide +kernel
  rw [hMod]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hCert : (Spec.RC.certify true .bits32 probeNameCounterexampleModule
      `_fir_resident_link_rewrite_probe).isOk = true := by decide +kernel
  cases hC : Spec.RC.certify true .bits32 probeNameCounterexampleModule
      `_fir_resident_link_rewrite_probe with
  | ok _ => rfl
  | error e => simp [hC, Except.isOk, Except.toBool] at hCert

theorem probeNameCounterexample_supported :
    WasmSupported probeNameCounterexampleProgram := by
  have hHyg := probeNameCounterexample_hygienic
  unfold WasmSupported supportedProgram
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
  rw [Array.all_eq_true']
  intro d hd
  simp only [probeNameCounterexampleProgram, List.mem_toArray,
    List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  simp only [supportedDecl, hHyg]
  decide +kernel

end Fir.Compiler.LinkCoverage

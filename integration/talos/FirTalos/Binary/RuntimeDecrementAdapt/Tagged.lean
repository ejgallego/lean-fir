import FirTalos.Binary.NonAllocatingCoreContract
import FirTalos.Binary.DecrementTypes
import FirTalos.Binary.DecrementSlots
import FirTalos.HostedAdapterCoverage
import FirTalos.HostedProtocolRoutedAdapt

/-!
# Tagged entry parameters and internal writes

Legal related inputs determine the initial tagged locals. The execution
hypothesis concerns subsequent writes and arguments of internal calls.
-/
set_option autoImplicit false

namespace FirTalos.Binary.RuntimeDecrementAdapt

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm (CallTarget Function Instruction RuntimeOp AbiKind CheckContext OperandStack Flow
  validateModule validateFunction checkInstruction checkInstructions collectLabels)
open Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Lean.Compiler
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.HostedTrace
open FirTalos.SilentRuns FirTalos.HostedSteps FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledDecode FirTalos.Binary.HelperStays
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.RuntimeDecrementBridge
open FirTalos.DecrementPass
open private hostedLookupExport_source_fields from FirTalos.HostedBackend
open FirTalos.Linking
open FirTalos.Renaming (Mod ok_bind)
open private checkedParamRows addDeclarationParams_checkedRows from FirTalos.HostedBackend

section TaggedKindsBridge

private def taggedLocalsSmall (f : Function) (ls : Wasm.Locals) : Prop :=
  ∀ i, kindAt f i = some .tagged → ∃ v, ls.get i = some v ∧ Shape.small.Fits v

private def taggedCallStack : List StructuredWasmFrame → List Function → Prop
  | [], [] => True
  | .label _ _ _ :: fr, fs => taggedCallStack fr fs
  | .loop _ _ _ _ _ :: fr, fs => taggedCallStack fr fs
  | .call _ _ ls _ :: fr, f :: fs => taggedLocalsSmall f ls ∧ taggedCallStack fr fs
  | _, _ => False

private theorem locals_set_get_eq {ls ls' : Wasm.Locals} {j i : Nat} {v : Wasm.Value}
    (hSet : ls.set? j v = some ls') :
    ls'.get i = if i = j then some v else ls.get i := by
  obtain ⟨ps, lcs, vs⟩ := ls
  simp only [Wasm.Locals.set?] at hSet
  by_cases h1 : j < ps.length
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hSet
    subst hSet
    simp only [Wasm.Locals.get, List.length_set]
    by_cases h2 : i < ps.length
    · simp only [h2, ↓reduceIte]
      by_cases hEq : i = j
      · subst hEq; simp [h1]
      · simp [hEq, List.getElem?_set_ne (Ne.symm hEq)]
    · have hNe : i ≠ j := by omega
      simp [h2, hNe]
  · simp only [h1, ↓reduceIte] at hSet
    by_cases h2 : j < ps.length + lcs.length
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hSet
      subst hSet
      simp only [Wasm.Locals.get, List.length_set]
      by_cases h3 : i < ps.length
      · have hNe : i ≠ j := by omega
        simp [h3, hNe]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : i < ps.length + lcs.length
        · simp only [h4, ↓reduceIte]
          by_cases hEq : i = j
          · subst hEq; simp [show i - ps.length < lcs.length by omega]
          · have hSubNe : j - ps.length ≠ i - ps.length := by omega
            simp [hEq, List.getElem?_set_ne hSubNe]
        · have hNe : i ≠ j := by omega
          simp [h4, hNe]
    · simp [h2] at hSet

private theorem toLocals_taggedSmall {m : Mod} {f : Function} {w : Wasm.Function}
    (hFn : FirTalos.function m f = .ok w) {args : List Wasm.Value}
    (hLen : args.length = f.params.size)
    (hArgs : ∀ i, i < f.params.size → kindAt f i = some .tagged →
      ∀ v, args[i]? = some v → Shape.small.Fits v) :
    taggedLocalsSmall f (w.toLocals args) := by
  obtain ⟨hP, hL, _⟩ := function_preserves_signature hFn
  intro i hKind
  unfold kindAt slots at hKind
  obtain ⟨⟨x, k⟩, hAt, hEqK⟩ := Option.map_eq_some_iff.mp hKind
  dsimp only at hEqK; subst hEqK
  have hPSize : w.params.length = f.params.size := by simp [hP]
  have hLSize : w.locals.length = f.locals.size := by simp [hL]
  unfold Wasm.Function.toLocals Wasm.Locals.get
  by_cases hLt : i < f.params.size
  · have hLtArgs : i < args.length := by omega
    simp only [hLtArgs, ↓reduceIte]
    refine ⟨args[i], List.getElem?_eq_getElem hLtArgs,
      hArgs i hLt (by unfold kindAt slots; rw [hAt]; rfl) args[i] (List.getElem?_eq_getElem hLtArgs)⟩
  · have hGeArgs : ¬ i < args.length := by omega
    simp only [hGeArgs, ↓reduceIte]
    have hAtLoc : f.locals.toList[i - f.params.size]? = some (x, .tagged) := by
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hLt)] at hAt
      simpa using hAt
    have hLocTy : w.locals[i - args.length]? = some .i32 := by
      rw [hL, hLen, List.getElem?_map, hAtLoc]
      rfl
    have hLtTotal : i < args.length + (w.locals.map Wasm.ValueType.zero).length := by
      have hLocLt : i - f.params.size < f.locals.size := by
        have := (List.getElem?_eq_some_iff.mp hAtLoc).1; simpa using this
      simp [hLen, hLSize]; omega
    simp only [hLtTotal, ↓reduceIte, List.getElem?_map, hLocTy]
    exact ⟨.i32 0, rfl, 0, rfl, .inl rfl⟩

/-- **Direct `TaggedKinds id` from `DecrementPass.SmallRun` for ANY `Wasm.HostEnv Host`**
(including `hostsSrc.env` from `resolveHostsIn (.lists CallGuard.strict)`!).
Needs neither `RulesHold` nor standard `resolveHosts`. -/
theorem taggedKinds_id_of_smallRun {R : Type}
    {m : Mod} {spell : Name → String} {pre : AdaptedModule}
    {env : Wasm.HostEnv Host}
    {trace : Wasm.Store Host → Array ConcreteExternalEvent}
    {terminal : Wasm.Store Host → List Wasm.Value → Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classify : Nat → Wasm.Store Host → Behavior ConcreteExternalEvent R ExhaustionWitness}
    {j : Nat} {f₀ : Function} {w : Wasm.Function}
    {st : Wasm.Store Host} {ls₀ : Wasm.Locals}
    (adapted : FirTalos.adapt m spell = .ok pre)
    (_found : m.functions[j]? = some f₀)
    (_func : pre.wasmModule.funcs[j]? = some w)
    (entry : taggedLocalsSmall f₀ ls₀)
    (small : DecrementPass.SmallRun m pre.wasmModule
      (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule env)
      ⟨st, .running ls₀ w.body, []⟩ f₀) :
    TaggedKinds id m pre.wasmModule
      (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule env)
      ⟨st, .running ls₀ w.body, []⟩ f₀ := by
  let step := targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule env
  let start : StructuredWasmState Host := ⟨st, .running ls₀ w.body, []⟩
  have hInv : ∀ t s fs, atTime step start t = .inr s →
      Active (fun j => m.functions[j]?) pre.wasmModule step start f₀ t fs →
      match fs with
      | [] => False
      | f :: rest =>
          (match s.control with
           | .running ls _ | .breaking _ ls => taggedLocalsSmall f ls
           | _ => True) ∧
          taggedCallStack s.frames rest := by
    intro t
    induction t with
    | zero =>
      intro s fs hAt hAct
      cases hAt; cases hAct
      exact ⟨entry, trivial⟩
    | succ t ih =>
      intro s fs hAt hAct
      cases hAct with
      | @step _ fsPrev _ sPrev sNext hActPrev hNow hNext hMoves =>
        have hEqSNext : sNext = s := Sum.inr.inj (hNext.symm.trans hAt)
        subst sNext
        have hPrev := ih sPrev fsPrev hNow hActPrev
        cases hEqS : sPrev with | mk stP ctrlP frP =>
          subst hEqS
          have hStep : step t ⟨stP, ctrlP, frP⟩ = .inr s := by
            rw [atTime_succ, hNow] at hAt; exact hAt
          cases moved hStep with
          | flat hFlat hExec =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest =>
                obtain ⟨hLocP, hStackP⟩ := hPrev
                refine ⟨?_, hStackP⟩
                rcases flat_locals hFlat hExec with ⟨_, hP, hL⟩ | ⟨idx, v, vs, rfl, hVals, hSet⟩
                · intro i hK
                  obtain ⟨v, hGet, hFits⟩ := hLocP i hK
                  exact ⟨v, by unfold Wasm.Locals.get at hGet ⊢; rw [hP, hL]; exact hGet, hFits⟩
                · intro i hK
                  rw [locals_set_get_eq hSet]
                  by_cases hEq : i = idx
                  · subst hEq
                    exact ⟨v, by simp, small.writes hNow hActPrev rfl hVals hK⟩
                  · simp only [hEq, ↓reduceIte]
                    obtain ⟨u, hGet, hFits⟩ := hLocP i hK
                    exact ⟨u, hGet, hFits⟩
            | enter _ _ _ hD => simp at hD
            | leave hD => simp at hD
          | host hImp hHost hInvk =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest =>
                obtain ⟨hLocP, hStackP⟩ := hPrev
                exact ⟨hLocP, hStackP⟩
            | enter hCall hNone _ _ =>
              cases hCall
              rw [hImp] at hNone
              cases hNone
            | leave hD => simp at hD
          | enter hNone hFuncAt =>
            cases hMoves with
            | stay hD => simp [Endless.callDepth] at hD
            | enter hCall hNone' hModAt _ =>
              cases hCall
              rename_i lsCall k wCallee p g hDepth
              cases fsPrev with
              | nil => exact hPrev.elim
              | cons f rest =>
                obtain ⟨hLocP, hStackP⟩ := hPrev
                obtain ⟨w', hW', hFnOk, _⟩ := (DecrementPass.functions_at adapted).2 hModAt
                rw [hFuncAt] at hW'; cases hW'
                obtain ⟨hEnough, hCallFits⟩ := small.calls hNow hActPrev rfl hNone hModAt
                have hPSize : wCallee.numParams = g.params.size := by
                  simp [Wasm.Function.numParams, (function_preserves_signature hFnOk).1]
                have hLenTake : (lsCall.values.take wCallee.numParams).reverse.length = g.params.size := by
                  rw [List.length_reverse, List.length_take, hPSize]
                  exact Nat.min_eq_left hEnough
                refine ⟨toLocals_taggedSmall hFnOk hLenTake fun i hLt hK v hAtV =>
                  hCallFits i hLt hK v (by rwa [← hPSize]), hLocP, hStackP⟩
            | leave hD => simp [Endless.callDepth] at hD; omega
          | block =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | loop =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | yes =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | no =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | br =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp at hD
            | leave hD => simp at hD
          | ret =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨trivial, hPrev.2⟩
            | enter _ _ _ hD => simp at hD
            | leave hD => simp at hD
          | endTop =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨trivial, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | endLabel =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | endLoop =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | endCall =>
            cases hMoves with
            | stay hD => simp [Endless.callDepth] at hD
            | enter _ _ _ hD => simp [Endless.callDepth] at hD; omega
            | leave =>
              cases fs with
              | nil => exact hPrev.2.elim
              | cons fCaller rest =>
                refine ⟨?_, hPrev.2.2⟩
                intro i hKind
                obtain ⟨v, hGet, hFits⟩ := hPrev.2.1 i hKind
                exact ⟨v, by simpa [Wasm.Locals.get] using hGet, hFits⟩
          | retTop =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨trivial, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | retLabel =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨trivial, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | retLoop =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨trivial, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | retCall =>
            cases hMoves with
            | stay hD => simp [Endless.callDepth] at hD
            | enter _ _ _ hD => simp [Endless.callDepth] at hD; omega
            | leave =>
              cases fs with
              | nil => exact hPrev.2.elim
              | cons fCaller rest =>
                refine ⟨?_, hPrev.2.2⟩
                intro i hKind
                obtain ⟨v, hGet, hFits⟩ := hPrev.2.1 i hKind
                exact ⟨v, by simpa [Wasm.Locals.get] using hGet, hFits⟩
          | breakLabel =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | outLabel =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | again =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
          | outLoop =>
            cases hMoves with
            | stay =>
              cases fs with
              | nil => exact hPrev.elim
              | cons f rest => exact ⟨hPrev.1, hPrev.2⟩
            | enter _ _ _ hD => simp [Endless.callDepth] at hD
            | leave hD => simp [Endless.callDepth] at hD
  intro t s f fs ls i k p hNow hAct hCtrl hKind _
  have hAct' : Active (fun j => m.functions[j]?) pre.wasmModule step start f₀ t (f :: fs) := by
    have hSrcEq : DecrementPass.source id m = fun j => m.functions[j]? := by
      funext idx; unfold DecrementPass.source; simp
    rwa [hSrcEq] at hAct
  have hSt := hInv t s (f :: fs) hNow hAct'
  rw [hCtrl] at hSt
  obtain ⟨v, hGet, x, rfl, hFits⟩ := hSt.1 i hKind
  exact ⟨x, hGet, Shape.small_uncounted hFits⟩

/-- Unconditional entry-slot `taggedLocalsSmall` from `LegalInput` + `RelatedStart`
+ `DecrementTypes.matches_small`. -/
theorem entry_taggedLocalsSmall_of_legal_related
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32}
    {artifact : CompiledArtifact typedBinaryBackend mod.program entries entry}
    {h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry}
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (_dDec : Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded)
    {input : SourceInput} {init : TargetInit}
    (ok : LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input)
    {blocks : ReleasedBlockIndex}
    (start : RelatedStart (BinaryBlocks artifact.artifact blocks) artifact input init)
    {f : Function} {w : Wasm.Function}
    (hFnAt : h.artifact.symbolic.functions[h.exportSymbol.sourceIndex]? = some f)
    (hWAt : h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some w) :
    taggedLocalsSmall f (entryLocals w (binaryHostedInit artifact.artifact rows blocks init)) := by
  have hCompiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨_, hSame, _⟩ := EntryLink.compiled hCompiled h empty
  have checked : Spec.checkModule .bits32 mod = true := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith at accepted
    cases eq : Spec.checkModule .bits32 mod with
    | false => simp [eq] at accepted
    | true => rfl
  obtain ⟨_, decl, raw, hDecl, hLowerDecl, hSymEq⟩ := hostedCompiled_origin h checked
  have hNoCached : entry ∉ Fir.Wasm.cachedDeclarationNames mod.program := by
    have hInitEq : h.artifact.symbolic.initializers = #[] := by rw [hSame, empty]
    obtain ⟨rawM, hLowRaw, _, _, hTabInit, _⟩ :=
      Coverage.lowerWithTailCalls_preserves_module_tables
        (compileBinaryArtifact_source hCompiled)
    have hEmptyC : Fir.Wasm.cachedDeclarationNames mod.program = #[] := by
      have := hTabInit.symm.trans empty
      exact (Coverage.lower_success_field_equations hLowRaw).2.1.symm.trans this
    simp [hEmptyC]
  have hSymFnEq : f = h.exportSymbol.symbolicFunction := by
    obtain ⟨_, _, hAtSrc, _, _, _⟩ := hostedLookupExport_source_fields h.exported
    exact Option.some.inj (hFnAt.symm.trans hAtSrc)
  have hRewEq : f = (TailCall.rewriteFunction raw).1 := hSymFnEq.trans (hSymEq hNoCached)
  have hParamsEq : f.params = raw.params := by
    rw [hRewEq]; exact (TailCall.rewriteFunction_preservesHeader raw).2.1
  -- Extract `addDeclarationParams` from `hLowerDecl`
  have hDeclParams : ∀ (i : Nat) (x : FVarId), f.params[i]? = some (x, .tagged) →
      ∃ p, decl.params[i]? = some p ∧ Fir.Wasm.abiKind? p.type = .ok (some .tagged) := by
    have hUnique := FirTalos.checkedModule_declarationParams_nodup checked hDecl
    unfold Fir.Wasm.lowerDecl Fir.Wasm.lowerDeclWithClosureCandidates at hLowerDecl
    cases hVal : decl.value with
    | extern _ => simp [hVal, pure, Except.pure] at hLowerDecl
    | code body =>
      simp only [hVal, bind, Except.bind] at hLowerDecl
      cases hAdd : Fir.Wasm.addDeclarationParams mod.program decl with
      | error _ => simp [hAdd] at hLowerDecl
      | ok paramLocals =>
        simp only [hAdd] at hLowerDecl
        cases hCol : Fir.Wasm.collectLocals [] body with
        | error _ => simp [hCol] at hLowerDecl
        | ok bodyLocals =>
          simp only [hCol] at hLowerDecl
          cases hRef : Fir.Wasm.refineNamedCallLocalKinds mod.program bodyLocals body with
          | error _ => simp [hRef] at hLowerDecl
          | ok refLocals =>
            simp only [hRef] at hLowerDecl
            obtain ⟨compiledBody, _, hLowerDecl⟩ := ok_bind hLowerDecl
            have hRawParams : raw.params = paramLocals.reverse.toArray := by
              cases hEff : Fir.Wasm.effectiveDeclarationResultKind? decl with
              | some k =>
                simp only [hEff, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hLowerDecl
                subst hLowerDecl; rfl
              | none =>
                simp only [hEff] at hLowerDecl
                cases hRK : Fir.Wasm.resultKinds decl.type with
                | error _ => simp [hRK, throw, throwThe, MonadExceptOf.throw] at hLowerDecl
                | ok rs =>
                  simp only [hRK, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hLowerDecl
                  subst hLowerDecl; rfl
            rw [addDeclarationParams_checkedRows hUnique] at hAdd
            cases hRows : checkedParamRows mod.program decl decl.params.toList with
            | error _ => simp [hRows, Except.map] at hAdd
            | ok rows =>
              simp only [hRows, Except.map, Except.ok.injEq] at hAdd
              subst paramLocals
              rw [hParamsEq, hRawParams, List.reverse_reverse]
              intro i x hAt
              have hAtList : rows[i]? = some (x, .tagged) := by simpa using hAt
              have hGo : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (rs : Fir.Wasm.LocalKinds),
                  checkedParamRows mod.program decl ps = .ok rs →
                  ∀ (j : Nat), rs[j]? = some (x, Fir.Wasm.AbiKind.tagged) →
                  ∃ p : Lean.Compiler.LCNF.Param .impure, ps[j]? = some p ∧
                    Fir.Wasm.abiKind? p.type = .ok (some Fir.Wasm.AbiKind.tagged) := by
                intro ps
                induction ps with
                | nil =>
                  intro rs hR j hAtJ
                  simp [checkedParamRows, pure, Except.pure] at hR
                  subst rs; simp at hAtJ
                | cons p ps ih =>
                  intro rs hR j hAtJ
                  unfold checkedParamRows at hR
                  rw [List.mapM_cons] at hR
                  cases hK : Fir.Wasm.checkedDeclarationParamKind mod.program decl p with
                  | error _ => simp [hK, bind, Except.bind] at hR
                  | ok k =>
                    rw [hK] at hR
                    change (checkedParamRows mod.program decl ps).bind
                      (fun xs => .ok ((p.fvarId, k) :: xs)) = .ok rs at hR
                    cases hRest : checkedParamRows mod.program decl ps with
                    | error _ => rw [hRest] at hR; cases hR
                    | ok rest =>
                      rw [hRest] at hR; cases hR
                      cases j with
                      | zero =>
                        cases hAtJ
                        unfold Fir.Wasm.checkedDeclarationParamKind at hK
                        cases hCK : Fir.Wasm.checkedAbiKind? p.type with
                        | error _ => simp [hCK, bind, Except.bind] at hK
                        | ok opt =>
                          rw [hCK] at hK
                          cases opt with
                          | none => simp [pure, Except.pure, bind, Except.bind] at hK
                          | some k0 =>
                            simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hK
                            split at hK
                            · cases hK
                            · subst hK
                              unfold Fir.Wasm.checkedAbiKind? at hCK
                              cases hAK : Fir.Wasm.abiKind? p.type with
                              | error _ => simp [hAK, throw, throwThe, MonadExceptOf.throw] at hCK
                              | ok opt' =>
                                rw [hAK] at hCK
                                simp only [pure, Except.pure, Except.ok.injEq] at hCK
                                refine ⟨p, rfl, ?_⟩
                                simpa [hCK] using hAK
                      | succ j => exact ih rest hRest j hAtJ
              obtain ⟨p, hAtP, hAbi⟩ := hGo decl.params.toList rows hRows i hAtList
              exact ⟨p, by simpa using hAtP, hAbi⟩
  obtain ⟨_, hW'At, hFnOk, _⟩ := (DecrementPass.functions_at h.artifact.adaptedFromSource).2 hFnAt
  rw [hWAt] at hW'At; cases hW'At
  obtain ⟨world, am, state, hArgRel⟩ := start
  obtain ⟨d', hD', hInputs⟩ := ok.args.params
  rw [hDecl] at hD'; cases hD'
  have hArgsLen : init.args.size = f.params.size := by
    have hInLen : input.args.size = decl.params.size := by
      have hL : ∀ ps vs, Fir.LeanIR.Spec.RC.Inputs (a := .bits32) ps vs → vs.length = ps.length := by
        intro ps vs hI; induction hI with | nil => rfl | cons _ _ _ ih => simp [ih]
      simpa using hL decl.params.toList input.args.toList hInputs
    have hPSize : f.params.size = decl.params.size := by
      have hAr := binary_entry_arity hCompiled (EntryLink.compiled hCompiled h empty).1 artifact.exported ok
      rw [← hSymFnEq] at hAr
      exact hAr.symm.trans hInLen
    exact hArgRel.1.trans (hInLen.trans hPSize.symm)
  unfold entryLocals
  refine toLocals_taggedSmall hFnOk (by simp [binaryHostedInit, hArgsLen]) ?_
  intro i hLt hKind v hAtV
  simp only [binaryHostedInit, List.getElem?_map] at hAtV
  obtain ⟨c, hAtC, rfl⟩ := Option.map_eq_some_iff.mp hAtV
  have hAtCArr : init.args[i]? = some c := by simpa using hAtC
  have hLtInit : i < init.args.size := (Array.getElem?_eq_some_iff.mp hAtCArr).1
  have hLtIn : i < input.args.size := hArgRel.1 ▸ hLtInit
  have hValRel : SpecValueRel am c (input.args[i]'hLtIn) := by
    have hEqC : init.args[i]'hLtInit = c := (Array.getElem?_eq_some_iff.mp hAtCArr).2
    rw [← hEqC]; exact hArgRel.2 i hLtInit hLtIn
  unfold kindAt slots at hKind
  rw [List.getElem?_append_left (by simpa using hLt)] at hKind
  obtain ⟨⟨x, k⟩, hAtP, hEqK⟩ := Option.map_eq_some_iff.mp hKind
  dsimp only at hEqK; subst hEqK
  obtain ⟨p, hAtDeclP, hAbi⟩ := hDeclParams i x (by simpa using hAtP)
  have hHasType : (input.args[i]'hLtIn).matchesType .tagged = true := by
    have hGo : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (vs : List (Spec.Value .bits32)),
        Fir.LeanIR.Spec.RC.Inputs ps vs →
        ∀ (k : Nat) (p : Lean.Compiler.LCNF.Param .impure) (v : Spec.Value .bits32),
          ps[k]? = some p → vs[k]? = some v →
          Fir.Wasm.abiKind? p.type = .ok (some .tagged) → v.matchesType .tagged = true := by
      intro ps vs hI
      induction hI with
      | nil => intro _ _ _ h; cases h
      | cons hTy hHas _ ih =>
        intro k p' v' hp hv hTg
        cases k with
        | zero =>
          cases hp; cases hv
          rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? _ _ hTy] at hTg
          cases hTg' : (‹Fir.LeanIR.ImpureType›) with
          | tagged => subst hTg'; exact hHas.matches
          | scalar s => cases s <;> simp [hTg', Fir.Wasm.impureTypeToAbiKind?] at hTg
          | _ => simp [hTg', Fir.Wasm.impureTypeToAbiKind?] at hTg
        | succ k => exact ih k p' v' hp hv hTg
    exact hGo decl.params.toList input.args.toList hInputs i p (input.args[i]'hLtIn)
      (by simpa using hAtDeclP) (by simp [hLtIn]) hAbi
  exact DecrementPass.matches_small hValRel hHasType

/-- Vacuous `TaggedKinds id` when no function in `m.functions` declares any `.tagged`
parameter or local. -/
theorem taggedKinds_id_of_noTaggedSlots {R : Type}
    {m : Mod} {mod : Wasm.Module}
    {step : SilentRuns.Step Host ConcreteExternalEvent R}
    {start : StructuredWasmState Host} {f₀ : Function}
    (hNo : ∀ f ∈ m.functions, ∀ i, kindAt f i ≠ some .tagged)
    (hF0 : f₀ ∈ m.functions) :
    TaggedKinds id m mod step start f₀ := by
  have hMem : ∀ {t fs}, Active (DecrementPass.source id m) mod step start f₀ t fs →
      ∀ f ∈ fs, f ∈ m.functions := by
    intro t fs hAct
    induction hAct with
    | start => intro f hf; rw [List.mem_singleton.mp hf]; exact hF0
    | step _ _ _ hMv ih =>
      cases hMv with
      | stay => exact ih
      | enter _ _ hAt _ =>
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · unfold DecrementPass.source at hAt
          obtain ⟨g, hG, rfl⟩ := Option.map_eq_some_iff.mp hAt
          exact Array.mem_of_getElem? hG
        · exact ih f hf
      | leave => intro f hf; exact ih f (List.mem_cons_of_mem _ hf)
  intro t s f fs ls i k p _ hAct _ hKind _
  exact absurd hKind (hNo f (hMem hAct f List.mem_cons_self) i)

end TaggedKindsBridge

end FirTalos.Binary.RuntimeDecrementAdapt

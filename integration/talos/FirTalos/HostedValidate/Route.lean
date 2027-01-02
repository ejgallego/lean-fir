module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedValidate.StackLaws
public import FirTalos.ExportRoutingRefinement
import all FirTalos.HostedValidate.StackLaws
import all FirTalos.HostedEntry
import all FirTalos.HostedValidate.Stack

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps FirTalos.ExportRoutingRefinement

open private bind_success from FirTalos.HostedEntry
open private StrictFlow.push_flat popKinds_map_abiKind from FirTalos.HostedValidate.Stack
open private strictFlow_congr checkInstruction_runtime_callSignature?
  checkInstruction_global_kind checkInstruction_decl_callSignature? from FirTalos.HostedValidate.StackLaws

theorem strictBody_of_route {m n : Fir.Wasm.Module} {entries : Array Name}
    (hValM : Fir.Wasm.validateModule m = .ok ())
    (hRoute : Fir.Wasm.Emit.CachedExport.route m entries = .ok n)
    (hValN : Fir.Wasm.validateModule n = .ok ())
    (hStrict : ∀ fn ∈ m.functions.toList, StrictBody m fn) :
    ∀ fn ∈ n.functions.toList, StrictBody n fn := by
  have img := (ExportRoutingRefinement.route_image hValM hRoute).1
  intro fn hFnMem
  obtain ⟨j, hj, hAtJ⟩ := List.mem_iff_getElem.mp hFnMem
  have hjSz : j < n.functions.size := by simpa using hj
  have hFnEq : fn = n.functions[j]! := by
    rw [← hAtJ]
    exact Option.some.inj ((Array.getElem?_eq_getElem hjSz).symm.trans
      (Array.getElem?_eq_some_getElem! n.functions j hjSz))
  have hRow := img.row j hjSz
  have hValid := img.valid j hjSz
  have hMem : m.memory = n.memory := by rw [img.data]
  have hGlob : m.globalKinds = n.globalKinds := img.globalKinds hValM
  have hCall : ∀ t sig, m.callSignature? t = some sig → n.callSignature? t = some sig := by
    intro t sig hCS
    have hIdx := FirTalos.ValidateLaws.checkIndex_callSignature_eq (m := m) (tgt := t) ▸ hCS
    -- Call index in m exists via call_present
    have hCI : ∃ i, callIndex? m t = some i := by
      -- Directly from m.callSignature? t = some sig
      cases t with
      | runtime op =>
          simp only [Fir.Wasm.Module.callSignature?] at hCS
          split at hCS
          · next hAny =>
              have hS : (m.imports.findIdx? (fun r => r.operation? == some op)).isSome = true := by
                rw [Array.findIdx?_isSome]
                obtain ⟨imp, hMemI, hKey⟩ := Array.any_eq_true'.mp hAny
                exact Array.any_eq_true'.mpr ⟨imp, hMemI, by simp [Fir.Wasm.Import.operation?, beq_iff_eq.mp hKey]⟩
              obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hS
              exact ⟨i, by simp [callIndex?, findImportTarget?, hi]⟩
          · cases hCS
      | declaration name =>
          simp only [Fir.Wasm.Module.callSignature?] at hCS
          cases hFImp : m.imports.find? (·.declaration? == some name) with
          | some imp =>
              have hS : (m.imports.findIdx? (fun r => r.declaration? == some name)).isSome = true := by
                rw [Array.findIdx?_isSome]
                exact Array.any_eq_true'.mpr ⟨imp, Array.mem_of_find?_eq_some hFImp,
                  (Array.find?_eq_some_iff_getElem.mp hFImp).1⟩
              obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hS
              exact ⟨i, by simp [callIndex?, findImportTarget?, hi]⟩
          | none =>
              rw [hFImp] at hCS
              cases hFFn : m.functions.find? (·.name == name) with
              | none => simp [hFFn] at hCS
              | some f =>
                  have hNoImp : findImportTarget? m (.declaration name) = none := by
                    unfold findImportTarget?
                    rw [Array.findIdx?_eq_none_iff]
                    intro r hr
                    have hN := Array.find?_eq_none.mp hFImp r hr
                    simpa using hN
                  have hS : (m.functions.findIdx? (·.name == name)).isSome = true := by
                    rw [Array.findIdx?_isSome]
                    exact Array.any_eq_true'.mpr ⟨f, Array.mem_of_find?_eq_some hFFn,
                      (Array.find?_eq_some_iff_getElem.mp hFFn).1⟩
                  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hS
                  exact ⟨m.imports.size + i, by simp [callIndex?, hNoImp, findFunctionTarget?, hi]⟩
    obtain ⟨i, hi⟩ := hCI
    exact ((img.stable.call t i hi).2).symm.trans hCS
  cases hPR : (ExportRoutingRefinement.plan m entries).row j with
  | original k =>
      rw [hPR] at hRow hValid
      have hOldMem : m.functions[k]! ∈ m.functions.toList := by
        have hEq := Option.some.inj ((Array.getElem?_eq_getElem hValid).symm.trans
          (Array.getElem?_eq_some_getElem! m.functions k hValid))
        rw [← hEq]; exact Array.getElem_mem_toList hValid
      obtain ⟨outStk, hFlow⟩ := hStrict m.functions[k]! hOldMem
      refine ⟨outStk, ?_⟩
      rw [hFnEq, hRow]
      simp only [ExportRoutingRefinement.Row.symbolic]
      have hFlow' : StrictFlow n
          {m.functions[k]! with name := n.functions[j]!.name} [] []
          (m.functions[k]!).body outStk := by
        exact strictFlow_congr (m₁ := m) (m₂ := n) (fn₁ := m.functions[k]!)
          (fn₂ := {m.functions[k]! with name := n.functions[j]!.name})
          hMem hGlob hCall rfl rfl (fun _ h => h) hFlow
      exact hFlow'
  | cached s evalName =>
      rw [hPR] at hRow hValid
      rw [hFnEq, hRow]
      simp only [ExportRoutingRefinement.Row.symbolic]
      -- Extract globalKinds and callSignatures from validateFunction n fn!
      have hValFn := validateFunction_ok_of_validateModule n fn hValN hFnMem
      obtain ⟨flow, hChk⟩ := checkInstructions_ok_of_validateFunction n fn hValFn
      rw [hFnEq, hRow] at hChk
      simp only [ExportRoutingRefinement.Row.symbolic, loadBody] at hChk
      rw [checkInstructions_cons] at hChk
      obtain ⟨flow1, hGG1, hChk1⟩ := bind_success hChk
      obtain ⟨_, hChk2, _⟩ := bind_success hChk1
      rw [checkInstructions_cons] at hChk2
      obtain ⟨_, hIfChk, hChk3⟩ := bind_success hChk2
      obtain ⟨_, hChk4, _⟩ := bind_success hChk3
      rw [checkInstructions_cons] at hChk4
      obtain ⟨_, hGG2, _⟩ := bind_success hChk4
      have hGFlag := checkInstruction_global_kind (Or.inl hGG1)
      have hGVal := checkInstruction_global_kind (Or.inl hGG2)
      have hGG1Known : checkInstruction (validationContext n.checkIndex n
          { name := n.functions[j]!.name, params := #[], results := #[s.kind], locals := #[],
            body := loadBody s.name s.slot s.kind evalName }) (some [])
          (.globalGet (2 * s.slot) .uint32) =
          .ok { fallthrough := some [.uint32] } := by
        simp [checkInstruction, CheckContext.globalKinds, validationContext, Module.checkIndex,
          hGFlag, pure, Except.pure]
      have flow1Eq : flow1 = { fallthrough := some [.uint32] } :=
        Except.ok.inj (hGG1.symm.trans (by simpa only [loadBody] using hGG1Known))
      rw [flow1Eq] at hIfChk
      have hPop0 : popKinds n.functions[j]!.name [.uint32] [.uint32] = .ok [] := by
        simp [popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines,
          AbiKind.isObjectLike, pure, Except.pure]
      simp only [checkInstruction] at hIfChk
      obtain ⟨ifStack, hPopIf, hIf1⟩ := bind_success hIfChk
      have hPopIf' : Option.mapM (fun stack =>
          popKinds n.functions[j]!.name stack [.uint32]) (some [.uint32]) = .ok (some []) := by
        simp [Option.mapM_some, hPop0]
      have ifStackEq : ifStack = some [] := Except.ok.inj (hPopIf.symm.trans hPopIf')
      rw [ifStackEq] at hIf1
      obtain ⟨fThen, hThenC, hIf2⟩ := bind_success hIf1
      have hThenC' : (Except.ok (ε := SymbolicError)
          ({ fallthrough := some [], branches := [] } : Flow)) = Except.ok (ε := SymbolicError) fThen := by
        change (Except.ok (ε := SymbolicError)
          ({ fallthrough := some [], branches := [] } : Flow)) = Except.ok (ε := SymbolicError) fThen
          at hThenC
        exact hThenC
      have hThenFall : fThen.fallthrough = some [] := by
        exact (congrArg Flow.fallthrough (Except.ok.inj hThenC')).symm
      obtain ⟨elseFlow, hElseChk, _⟩ := bind_success hIf2
      have hElseChkOrig := hElseChk
      rw [checkInstructions_cons] at hElseChk
      obtain ⟨evalFlow, hEvalChk, hE1⟩ := bind_success hElseChk
      have hEvalStep := hEvalChk
      obtain ⟨tailFlow, hE2, hEvalTailWrap⟩ := bind_success hE1
      rw [checkInstructions_cons] at hE2
      obtain ⟨_, hCSChk, _⟩ := bind_success hE2
      have hCSSig := checkInstruction_runtime_callSignature? hValN hCSChk
      obtain ⟨evalSig, hEvalSig⟩ := checkInstruction_decl_callSignature? hEvalChk
      -- From hElseChk starting at some []: evalSig.params = #[] and evalSig.results = #[s.kind]!
      have hEvalFlow : evalSig.params.toList = [] ∧ evalSig.results.toList.map abiKind = [abiKind s.kind] := by
        simp only [checkInstruction] at hEvalChk
        simp only [CheckContext.callSignature?, validationContext,
          FirTalos.ValidateLaws.checkIndex_callSignature_eq, hEvalSig, Option.mapM_some] at hEvalChk
        cases hPopE : popKinds n.functions[j]!.name [] evalSig.params.toList with
        | error _ => simp [hPopE, bind, Except.bind] at hEvalChk
        | ok rem =>
              simp only [hPopE, bind, Except.bind, pure, Except.pure] at hEvalChk
              have hPE : evalSig.params.toList = [] := by
                unfold popKinds at hPopE
                have hLen : evalSig.params.size = 0 := by
                  by_contra hNe
                  have hPos : 0 < evalSig.params.size := Nat.pos_of_ne_zero hNe
                  simp [hPos, bind, Except.bind] at hPopE
                exact List.eq_nil_of_length_eq_zero (by simpa using hLen)
              have hRemNil : rem = [] := by
                unfold popKinds at hPopE
                simp [hPE, pure, Except.pure, stackMatches] at hPopE
                exact hPopE
              subst hRemNil
              -- Now hCSChk ran on some evalSig.results.toList!
              have hEvalFall : evalFlow.fallthrough = some evalSig.results.toList := by
                simp only [Functor.map, Except.map] at hEvalChk

                simpa [List.nil_append] using
                  (congrArg Flow.fallthrough (Except.ok.inj hEvalChk)).symm
              rw [hEvalFall] at hE2
              obtain ⟨cacheFlow, hCS2, hE3⟩ := bind_success hE2
              obtain ⟨cacheTailFlow, hE4, hCSWrap⟩ := bind_success hE3
              simp only [checkInstruction] at hCS2
              simp only [CheckContext.callSignature?, validationContext,
                FirTalos.ValidateLaws.checkIndex_callSignature_eq, hCSSig] at hCS2
              cases hPopCS : popKinds n.functions[j]!.name evalSig.results.toList [s.kind] with
              | error _ => simp [hPopCS, RuntimeOp.signature, bind, Except.bind] at hCS2
              | ok remCS =>
                  simp only [hPopCS, RuntimeOp.signature, Option.mapM_some,
                    Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at hCS2
                  have hCacheFlowFall' : cacheFlow.fallthrough = some (remCS ++ [s.kind]) := by
                    exact (congrArg Flow.fallthrough (Except.ok.inj hCS2)).symm
                  rw [hCacheFlowFall'] at hE4
                  -- Also globalSet (2 * s.slot + 1) s.kind pops [s.kind], i32Const pushes [.uint32],
                  -- globalSet (2 * s.slot) .uint32 pops [.uint32], and else finishes with some []!
                  -- Wait: popKinds evalSig.results.toList [s.kind] = ok remCS gives:
                  -- evalSig.results.toList.map abiKind = remCS.map abiKind ++ [abiKind s.kind],
                  -- and remCS must be [] because else-branch matches then-branch ([]):
                  -- Check hIfChk's stackEquivalent!
                  have hRemCSNil : remCS = [] := by
                    -- Step through globalSet, i32Const, globalSet
                    rw [checkInstructions_cons] at hE4
                    obtain ⟨gs1Flow, hGS1, hE5⟩ := bind_success hE4
                    obtain ⟨gs1TailFlow, hE6, hGS1Wrap⟩ := bind_success hE5
                    simp only [checkInstruction, CheckContext.globalKinds, validationContext,
                      Module.checkIndex, hGVal, beq_self_eq_true, ↓reduceIte,
                      Option.mapM_some, bind, Except.bind] at hGS1
                    cases hPopGS1 : popKinds n.functions[j]!.name (remCS ++ [s.kind]) [s.kind] with
                    | error _ => simp [hPopGS1] at hGS1
                    | ok remGS1 =>
                        have hEqGS1 : remGS1 = remCS := by
                          unfold popKinds at hPopGS1
                          simp only [List.length_append, List.length_singleton] at hPopGS1
                          split at hPopGS1
                          · omega
                          · split at hPopGS1
                            · simp only [pure, Except.pure, Except.ok.injEq] at hPopGS1
                              simpa [Nat.add_sub_cancel] using hPopGS1.symm
                            · simp [throw, throwThe, MonadExceptOf.throw] at hPopGS1
                        subst hEqGS1
                        simp only [hPopGS1, Functor.map, Except.map] at hGS1
                        have hGS1Fall : gs1Flow.fallthrough = some remGS1 := by
                          exact (congrArg Flow.fallthrough (Except.ok.inj hGS1)).symm
                        rw [hGS1Fall] at hE6
                        rw [checkInstructions_cons] at hE6
                        obtain ⟨i32Flow, hI32, hE7⟩ := bind_success hE6
                        obtain ⟨i32TailFlow, hE8, hI32Wrap⟩ := bind_success hE7
                        simp only [checkInstruction, Option.map_some, pure, Except.pure] at hI32

                        have hI32Fall : i32Flow.fallthrough = some (remGS1 ++ [.uint32]) := by
                          exact (congrArg Flow.fallthrough (Except.ok.inj hI32)).symm
                        rw [hI32Fall] at hE8
                        rw [checkInstructions_cons] at hE8
                        obtain ⟨gs2Flow, hGS2, hE9⟩ := bind_success hE8
                        obtain ⟨outLast, hE10, hEEq⟩ := bind_success hE9
                        simp only [checkInstruction, CheckContext.globalKinds, validationContext,
                          Module.checkIndex, hGFlag, beq_self_eq_true, ↓reduceIte,
                          Option.mapM_some, bind, Except.bind] at hGS2
                        cases hPopGS2 : popKinds n.functions[j]!.name (remGS1 ++ [.uint32]) [.uint32] with
                        | error _ => simp [hPopGS2] at hGS2
                        | ok remGS2 =>
                            have hEqGS2 : remGS2 = remGS1 := by
                              unfold popKinds at hPopGS2
                              simp only [List.length_append, List.length_singleton] at hPopGS2
                              split at hPopGS2
                              · omega
                              · split at hPopGS2
                                · simp only [pure, Except.pure, Except.ok.injEq] at hPopGS2
                                  simpa [Nat.add_sub_cancel] using hPopGS2.symm
                                · simp [throw, throwThe, MonadExceptOf.throw] at hPopGS2
                            subst hEqGS2
                            simp only [hPopGS2, Functor.map, Except.map] at hGS2
                            have hGS2Fall : gs2Flow.fallthrough = some remGS2 := by
                              exact (congrArg Flow.fallthrough (Except.ok.inj hGS2)).symm
                            rw [hGS2Fall] at hE10
                            simp only [checkInstructions] at hE10
                            have hE10Fall : outLast.fallthrough = some remGS2 := by
                              exact (congrArg Flow.fallthrough (Except.ok.inj hE10)).symm
                            rw [hE10Fall] at hEEq
                            have hElseFlowFall : elseFlow.fallthrough = some remGS2 := by
                              simp only [pure, Except.pure] at hEEq hI32Wrap hGS1Wrap hCSWrap hEvalTailWrap
                              have hI32TailFall : i32TailFlow.fallthrough = some remGS2 := by
                                simpa using (congrArg Flow.fallthrough (Except.ok.inj hEEq)).symm
                              have hGS1TailFall : gs1TailFlow.fallthrough = some remGS2 := by
                                simpa using ((congrArg Flow.fallthrough (Except.ok.inj hI32Wrap)).symm).trans hI32TailFall
                              have hCacheTailFall : cacheTailFlow.fallthrough = some remGS2 := by
                                simpa using ((congrArg Flow.fallthrough (Except.ok.inj hGS1Wrap)).symm).trans hGS1TailFall
                              have hTailFall : tailFlow.fallthrough = some remGS2 := by
                                simpa using ((congrArg Flow.fallthrough (Except.ok.inj hCSWrap)).symm).trans hCacheTailFall
                              simpa using ((congrArg Flow.fallthrough
                                (Except.ok.inj hEvalTailWrap)).symm).trans hTailFall
                            -- hEEq propagates elseFlow.fallthrough = some remCS up to hIf2
                            simp only [checkInstructions, bind, Except.bind, pure, Except.pure,
                              mergeFallthrough] at hIf2
                            -- In hIf1, thenFlow.fallthrough = some [], elseFlow.fallthrough = some remCS
                            -- stackEquivalent [] remCS = true implies remCS.length = 0!
                            obtain ⟨fElse, hElseC, hMerge⟩ := bind_success hIf2
                            have hFlowEq : fElse = elseFlow :=
                              Except.ok.inj (hElseC.symm.trans hElseChkOrig)
                            have hElseEq : fElse.fallthrough = some remGS2 := by
                              rw [hFlowEq, hElseFlowFall]
                            rw [hElseEq] at hMerge
                            rw [hThenFall] at hMerge
                            obtain ⟨merged, hMergeCall, _⟩ := bind_success hMerge
                            have hEqv : stackEquivalent [] remGS2 = true := by
                              by_cases heq : stackEquivalent [] remGS2 = true
                              · exact heq
                              · simp [heq] at hMergeCall
                            simp only [stackEquivalent, stackMatches, Bool.and_eq_true,
                              beq_iff_eq, List.length_nil] at hEqv
                            exact List.eq_nil_of_length_eq_zero hEqv.1.1.symm
                  have hResMap := popKinds_map_abiKind hPopCS
                  rw [hRemCSNil, List.map_nil, List.nil_append] at hResMap
                  exact ⟨hPE, hResMap⟩
      refine ⟨[], ?_⟩
      simp only [loadBody]
      have hElseFlow : StrictFlow n
          { name := n.functions[j]!.name, params := #[], results := #[s.kind], locals := #[],
            body := loadBody s.name s.slot s.kind evalName } [none] []
          [.call (.declaration evalName),
            .call (.runtime (.cacheSet s.name s.kind)),
            .globalSet (2 * s.slot + 1) s.kind,
            .i32Const .uint32 1,
            .globalSet (2 * s.slot) .uint32] [] := by
        refine (StrictFlow.push_flat (pre := []) (outs := [abiKind s.kind]) (by
          simp [physSig?, hEvalSig, hEvalFlow.1, hEvalFlow.2])).append ?_
        refine .flat (pre := []) (ins := [abiKind s.kind]) (outs := [abiKind s.kind])
          (by simp [physSig?, hCSSig, RuntimeOp.signature]) ?_
        refine .flat (pre := []) (ins := [abiKind s.kind]) (outs := [])
          (by simp [physSig?, hGVal]) ?_
        refine (StrictFlow.push_flat (pre := []) (outs := [.i32]) rfl).append ?_
        exact StrictFlow.singleton_flat (pre := []) (by
          simp [physSig?, hGFlag, abiKind, FirTalos.valueType, AbiKind.valueType])
      refine (StrictFlow.push_flat (pre := []) (outs := [.i32]) (by
        simp [physSig?, hGFlag, abiKind, FirTalos.valueType, AbiKind.valueType])).append ?_
      refine .ifElse (pre := []) .nil hElseFlow ?_
      refine (StrictFlow.push_flat (pre := []) (outs := [abiKind s.kind]) (by simp [physSig?, hGVal])).append ?_
      have hRet : StrictFlow n
          { name := n.functions[j]!.name, params := #[], results := #[s.kind], locals := #[],
            body := loadBody s.name s.slot s.kind evalName } []
          ([] ++ (#[s.kind] : Array AbiKind).toList.map abiKind) [.ret] [] := .ret .nil
      simpa [loadBody] using hRet

end FirTalos.HostedValidate

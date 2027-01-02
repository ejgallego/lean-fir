module

public import Fir.LeanIR.CoreBodies
public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedAdapterCoverage
public import FirTalos.HostedProtocolRoutedAdapt
public import FirTalos.Binary.AllocOpsPlaced
public import FirTalos.Binary.CompiledEntry
public import FirTalos.HostedValidate.Bindings
public import FirTalos.HostedValidate.ApplySignature
import all FirTalos.HostedEntry
import all FirTalos.HostedProtocolRoutedAdapt
import all FirTalos.TailCallRefinementSim
import all FirTalos.HostedBackend
import all FirTalos.HostedValidate.StackLaws
import all FirTalos.HostedValidate.Stack
import all Fir.Wasm.Validate

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private bind_success from FirTalos.HostedEntry
open private forIn_list_cons forIn_list_congr forIn_list_except_ok_iff
  checkInstrImmediates step2_body_eq_checkInstrImmediates
  checkBranchDepth_of_function
  from FirTalos.HostedProtocolRoutedAdapt
open private firstDuplicateIndexed?_none_nodup declarationNames_nodup validator_bind_ok
  shape_throw
  from Fir.Wasm.Validate
open Fir.Wasm (validateModuleShapeWithIndex firstDuplicateIndexed? checkUnaryPhysical
  checkBinaryPhysical checkLoadPhysical checkStorePhysical)
open private checkInstructions_unindexed_eq_indexed from FirTalos.TailCallRefinementSim
open Fir.Wasm.Emit.TailCall (zeroValue)
open Fir.Wasm.Emit.TailCall (AssignmentFlow AssignmentFlow.fallthrough
  AssignmentFlow.needsInitialization parameterAssignments localInitializations
  localsNeedingInitialization analyzeInstructions analyzeInstruction)
open Fir.Wasm.Emit.TailCall (freshLoopLabel rewriteInstructions rewriteInstruction
  containsDirectSelfTailCall functionBodyFallsThrough)
open Fir.Wasm.Emit.TailCall (restartInstructions)
open Fir.Wasm.Emit.CachedExport (routeOne)
open private hostedLookupExport_exists_of_sourceFunction from FirTalos.HostedBackend
open private StrictFlow.push_flat from FirTalos.HostedValidate.Stack
open private physSig?_congr strictFlow_congr strictFlow_append_of_flat strictFlow_prepend_stack
  impureType_beq_eq fits_physOfImpure isObjectLike_physOfImpure option_impureType_beq_eq
  fvarId_beq_eq list_lookup_cons_self list_lookup_cons_ne isObjectField_physOfImpure
  mayHeap_physOfImpure leanCompatible_abiKind refines_abiKind abiKind_impureTypeToAbiKind?
  checkedAbiKind_phys checkedAbiKind?_phys checkedDeclarationParamKind_phys
  checkedJoinParamKind_phys boxResultKind_phys letValueKind_phys effectiveLetValueKind_phys
  effectiveDeclarationResultKind?_phys effectiveDeclarationResultKind?_of_nonvoid produced_phys
  checkInstructions_append_inv checkInstruction_runtime_callSignature?
  checkInstruction_global_kind checkInstruction_decl_callSignature? list_filterMapM_mem_source
  list_filterMapM_mem_target array_mapM_ok_iff array_mapM_some_iff lower_functions_and_imports
  addDeclarationParams_kinds checkedDeclarationParameterKinds_of_addDeclarationParams
  binderNamesUnique_nodup lower_decl_callSignature?
  from FirTalos.HostedValidate.StackLaws
open FirTalos.HostedValidate (physOfImpure)

private theorem joinFresh_of_subcode {g : Spec.Check.Context} {whole sub : Spec.Code}
    (hFresh : ∀ j ps rst, g.joins.lookup j = some (ps, rst) →
      ∀ x ∈ Fir.LeanIR.ImpureHygiene.codeBinders whole, x.name ≠ j.name)
    (hSub : ∀ x ∈ Fir.LeanIR.ImpureHygiene.codeBinders sub,
      x ∈ Fir.LeanIR.ImpureHygiene.codeBinders whole) :
    ∀ j ps rst, g.joins.lookup j = some (ps, rst) →
      ∀ x ∈ Fir.LeanIR.ImpureHygiene.codeBinders sub, x.name ≠ j.name := by
  intro j ps rst hJ x hx
  exact hFresh j ps rst hJ x (hSub x hx)

private theorem mem_altsBinders_of_mem {alt : LCNF.Alt .impure} {alts : List (LCNF.Alt .impure)}
    (hAlt : alt ∈ alts) {x : FVarId}
    (hX : x ∈ Fir.LeanIR.ImpureHygiene.codeBinders alt.getCode) :
    x ∈ Fir.LeanIR.ImpureHygiene.altsBinders alts := by
  induction alts with
  | nil => cases hAlt
  | cons first rest ih =>
      rcases List.mem_cons.mp hAlt with hEq | hRest
      · subst first
        simp [Fir.LeanIR.ImpureHygiene.altsBinders, hX]
      · simp only [Fir.LeanIR.ImpureHygiene.altsBinders, List.mem_append]
        exact Or.inr (ih hRest)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
private theorem strictFlow_of_compileCode
    {mod : Spec.Module} {raw : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (hWF : mod.WF .bits32)
    (hLower : Fir.Wasm.lower mod.program = .ok raw)
    (hVal : Fir.Wasm.validateModule raw = .ok ())
    (c : Spec.Code) :
    ∀ {ctx : Fir.Wasm.Context} {g : Spec.Check.Context} {ls : LabelContext}
      {ts : List LabelTarget} {stk? : Option OperandStack} {flow : Flow}
      {code : List Fir.Wasm.Instruction} {ins upd : List (FVarId × AbiKind)},
      ctx.program = mod.program →
      g.program = mod.program →
      g.arch = .bits32 →
      ctx.localKinds = fn.params.toList ++ fn.locals.toList →
      ctx.closureCandidates? = none →
      ((g.result = .void → fn.results = #[]) ∧
       (g.result ≠ .void → ∃ r, fn.results = #[r] ∧ abiKind r = physOfImpure g.result)) →
      (∀ x tx, g.vars.lookup x = some tx →
        ∃ kx, findLocalKind? ctx.localKinds x = some kx ∧ abiKind kx = physOfImpure tx) →
      (∀ b owner, g.tokens.lookup b = some owner →
        ∃ ko, findLocalKind? ctx.localKinds owner = some ko ∧ abiKind ko = .i32) →
      (∀ j ps rst, g.joins.lookup j = some (ps, rst) →
        ∃ jd, findJoinPoint? ctx.joins j = some jd ∧ jd.params = ps ∧
          (findLabel? ls j).isSome = true ∧
          ∀ p ∈ jd.params.toList, ∃ kp tp, ImpureType.ofExpr? p.type = some tp ∧
            findLocalKind? ctx.localKinds p.fvarId = some kp ∧ abiKind kp = physOfImpure tp) →
      collectLocalKindInsertions c = .ok ins →
      collectEffectiveLocalKindUpdates mod.program c = .ok upd →
      (∀ x k, (x, k) ∈ upd → findLocalKind? ctx.localKinds x = some k) →
      (∀ x k, (x, k) ∈ ins → (∀ u ∈ upd, u.1.name ≠ x.name) → findLocalKind? ctx.localKinds x = some k) →
      Fir.LeanIR.ImpureHygiene.BinderNamesUnique (Fir.LeanIR.ImpureHygiene.codeBinders c) →
      (∀ j ps rst, g.joins.lookup j = some (ps, rst) →
        ∀ x ∈ Fir.LeanIR.ImpureHygiene.codeBinders c, x.name ≠ j.name) →
      Spec.Check.code g c = .ok () →
      compileCode ctx c = .ok code →
      checkInstructions { validationContext raw.checkIndex raw fn with labels := ts } stk? code = .ok flow →
      ApplyRows mod.program raw code →
      StrictFlow raw fn ls [] code [] := by
  induction hSz : sizeOf c using Nat.strongRecOn generalizing c with
  | _ sz ih =>
  subst hSz
  intro ctx g ls ts stk? flow code ins upd hProg hGProg hArch hLoc hNoCands hRes hVars hTokens hJoins
    hInsC hUpdC hUpdM hInsJpM hHygC hFresh hSpec hComp hChk hApps
  cases c with
  | «fun» _ _ imp => nomatch imp
  | unreach t =>
      rw [compileCode_unreach_inv hComp]
      exact .unreachable .nil
  | «return» x =>
      obtain ⟨kx, hFX, rfl⟩ := compileCode_return_inv hComp
      simp only [Spec.Check.code, Spec.Check.Context.get] at hSpec
      cases hL : g.vars.lookup x with
      | none => simp [hL, bind, Except.bind] at hSpec
      | some tx =>
          simp only [hL, bind, Except.bind, Spec.Check.requireThat] at hSpec
          split at hSpec
          · next hFit =>
              obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
              have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
              refine (StrictFlow.push_flat (pre := []) (outs := [abiKind kx]) (by simp [physSig?, hLoc ▸ hFX])).append ?_
              by_cases hV : g.result = .void
              · have hFR := hRes.1 hV
                have hRet : StrictFlow raw fn ls ([abiKind kx] ++ fn.results.toList.map abiKind) [.ret] [] :=
                  .ret .nil
                simpa [hFR] using hRet
              · obtain ⟨r, hFR, hRPhys⟩ := hRes.2 hV
                have hKEqR : abiKind kx = abiKind r := by
                  rw [hKPhys, hRPhys]; exact fits_physOfImpure hFit
                have hRet : StrictFlow raw fn ls ([] ++ fn.results.toList.map abiKind) [.ret] [] :=
                  .ret .nil
                simpa [hFR, hKEqR] using hRet
          · cases hSpec
  | jmp j args =>
      have hJmpComp := HostedSteps.compileCode_jmp_inv_gen hComp
      simp only [Spec.Check.code] at hSpec
      cases hLJ : g.joins.lookup j with
      | none => simp [hLJ, throw, throwThe, MonadExceptOf.throw] at hSpec
      | some p =>
          rcases p with ⟨ps, rst⟩
          obtain ⟨jd, hFJ, _, hLbl, hParams⟩ := hJoins j ps rst hLJ
          exact strictFlow_compileJump hLoc hFJ hLbl hParams hJmpComp
  | «let» ld cont =>
      obtain ⟨valCode, restCode, hValC, hRestC, rfl⟩ := Fir.Wasm.compileCode_let_inv hComp
      simp only [Spec.Check.code, Spec.Check.classify] at hSpec
      cases hOT : ImpureType.ofExpr? ld.type with
      | none => simp [hOT, bind, Except.bind] at hSpec
      | some t =>
          simp only [hOT, bind, Except.bind] at hSpec
          obtain ⟨_, hLD, hContSpec⟩ := bind_success hSpec
          simp only [collectLocalKindInsertions] at hInsC
          obtain ⟨kIns, hKIns, hIns1⟩ := bind_success hInsC
          obtain ⟨insCont, hInsCont, hInsEq⟩ := bind_success hIns1
          simp only [pure, Except.pure, Except.ok.injEq] at hInsEq; subst ins
          simp only [collectEffectiveLocalKindUpdates] at hUpdC
          obtain ⟨kEff, hKEff, hUpd1⟩ := bind_success hUpdC
          obtain ⟨updCont, hUpdCont, hUpdEq⟩ := bind_success hUpd1
          simp only [pure, Except.pure, Except.ok.injEq] at hUpdEq; subst upd
          have hDeclLoc : findLocalKind? ctx.localKinds ld.fvarId = some kEff :=
            hUpdM ld.fvarId kEff (List.mem_cons_self ..)
          have hDeclPhys : abiKind kEff = physOfImpure t :=
            effectiveLetValueKind_phys hOT hKEff hLD
          rw [List.append_assoc] at hChk ⊢
          obtain ⟨fVal, fAfterVal, hChkVal, hChkAfterVal⟩ := checkInstructions_append_inv hChk
          rw [List.singleton_append, checkInstructions_cons] at hChkAfterVal
          obtain ⟨fSet, _, hChkRest1⟩ := bind_success hChkAfterVal
          obtain ⟨fRest, hChkRest, _⟩ := bind_success hChkRest1
          have hValFlow := strictFlow_compileLetValue (ls := ls) hWF hLower hVal hProg hGProg hLoc hNoCands
            hVars hOT hLD hDeclLoc hDeclPhys hValC hChkVal hApps.left.left
          have hSetFlow : StrictFlow raw fn ls [abiKind kEff] [.localSet ld.fvarId] [] :=
            StrictFlow.singleton_flat (ls := ls) (pre := []) (by simp [physSig?, hLoc ▸ hDeclLoc])
          have hHygList : List.Pairwise (fun left right : FVarId => left.name ≠ right.name)
              (ld.fvarId :: Fir.LeanIR.ImpureHygiene.codeBinders cont) := by
            simpa [Fir.LeanIR.ImpureHygiene.BinderNamesUnique,
              Fir.LeanIR.ImpureHygiene.codeBinders] using hHygC
          have hHygPair := List.pairwise_cons.mp hHygList
          have hFreshCont := joinFresh_of_subcode hFresh (by
            intro x hx
            simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using
              List.mem_cons_of_mem ld.fvarId hx)
          have hVarsCont : ∀ x tx,
              ((ld.fvarId, Spec.Check.produced g.arch ld.value t) ::
                match ld.value with
                | .oproj _ bx | .uproj _ bx | .sproj _ _ bx => (bx, .object) :: g.vars
                | _ => g.vars).lookup x = some tx →
              ∃ kx, findLocalKind? ctx.localKinds x = some kx ∧ abiKind kx = physOfImpure tx := by
            intro x tx hLx
            cases hEqX : (ld.fvarId == x) with
            | true =>
                have hEq : ld.fvarId = x := fvarId_beq_eq hEqX; subst hEq
                rw [list_lookup_cons_self] at hLx
                cases hLx
                exact ⟨kEff, hDeclLoc, hDeclPhys.trans (produced_phys hLD).symm⟩
            | false =>
                rw [list_lookup_cons_ne hEqX] at hLx
                cases hLV : ld.value with
                | oproj _ bx | uproj _ bx | sproj _ _ bx =>
                    rw [hLV] at hLx hLD
                    cases hBx : (bx == x) with
                    | true =>
                        have hEq : bx = x := fvarId_beq_eq hBx; subst hEq
                        rw [list_lookup_cons_self] at hLx; cases hLx
                        unfold Spec.Check.letDecl at hLD
                        replace hLD := Spec.Check.after_require hLD
                        dsimp only at hLD
                        obtain ⟨_, hHeap, _⟩ := bind_success hLD
                        simp only [Spec.Check.Context.heap, Spec.Check.Context.get] at hHeap
                        cases hLB : g.vars.lookup bx with
                        | none => simp [hLB, bind, Except.bind] at hHeap
                        | some tb =>
                            simp only [hLB, bind, Except.bind, Spec.Check.requireThat] at hHeap
                            split at hHeap
                            · next hMH =>
                                obtain ⟨kb, hKB, hKBPhys⟩ := hVars bx tb hLB
                                exact ⟨kb, hKB, hKBPhys.trans (mayHeap_physOfImpure hMH)⟩
                            · cases hHeap
                    | false =>
                        rw [list_lookup_cons_ne hBx] at hLx
                        exact hVars x tx hLx
                | _ =>
                    rw [hLV] at hLx
                    exact hVars x tx hLx
          have hInsContM : ∀ x k, (x, k) ∈ insCont → (∀ u ∈ updCont, u.1.name ≠ x.name) →
              findLocalKind? ctx.localKinds x = some k := by
            intro x k hx hAv
            apply hInsJpM x k (List.mem_cons_of_mem _ hx)
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · have hInB := (collectLocalKindInsertions_names_sublist cont insCont hInsCont).mem
                (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
              exact hHygPair.1 x hInB
            · exact hAv u hu'
          let contVars : List (FVarId × ImpureType) := match ld.value with
            | .oproj _ bx | .uproj _ bx | .sproj _ _ bx => (bx, .object) :: g.vars
            | _ => g.vars
          let contPersistent := if ld.value.isPersistent then ld.fvarId :: g.persistent else g.persistent
          let contTested := match ld.value with
            | .isShared x => (ld.fvarId, x) :: g.tested
            | _ => g.tested
          let gContVars := { g with vars := (ld.fvarId, Spec.Check.produced g.arch ld.value t) :: contVars }
          let gContPersistent := { gContVars with persistent := contPersistent }
          let gCont : Spec.Check.Context := { gContPersistent with tested := contTested }
          have hRestFlow := ih (sizeOf cont) (by simp +arith) cont rfl
            (g := gCont) hProg (by simpa [gCont] using hGProg) (by simpa [gCont] using hArch)
            hLoc hNoCands hRes hVarsCont hTokens hJoins
            hInsCont hUpdCont (fun x k hx => hUpdM x k (List.mem_cons_of_mem _ hx))
            hInsContM hHygPair.2 hFreshCont hContSpec hRestC hChkRest hApps.right
          simpa [List.append_assoc] using (hValFlow.append hSetFlow).append hRestFlow
  | jp jd cont =>
      obtain ⟨entryCode, bodyCode, hEntryC, hBodyC, rfl⟩ := HostedSteps.compileCode_jp_inv_gen hComp
      simp only [Spec.Check.code, Spec.Check.classify] at hSpec
      cases hOT : ImpureType.ofExpr? jd.type with
      | none => simp [hOT, bind, Except.bind] at hSpec
      | some jt =>
          simp only [hOT, bind, Except.bind] at hSpec
          obtain ⟨_, _, hSpec1⟩ := bind_success hSpec
          obtain ⟨gBody, hAddP, hSpec2⟩ := bind_success hSpec1
          -- Unpack insertions, updates, and hygiene
          simp only [collectLocalKindInsertions] at hInsC
          obtain ⟨insP, hInsP, hIns1⟩ := bind_success hInsC
          obtain ⟨insB, hInsB, hIns2⟩ := bind_success hIns1
          obtain ⟨insK, hInsK, hInsEq⟩ := bind_success hIns2
          simp only [pure, Except.pure, Except.ok.injEq] at hInsEq; subst ins
          simp only [collectEffectiveLocalKindUpdates] at hUpdC
          obtain ⟨updB, hUpdB, hUpd1⟩ := bind_success hUpdC
          obtain ⟨updK, hUpdK, hUpdEq⟩ := bind_success hUpd1
          simp only [pure, Except.pure, Except.ok.injEq] at hUpdEq; subst upd
          have hHygAll : Fir.LeanIR.ImpureHygiene.BinderNamesUnique
              (jd.fvarId :: (Fir.LeanIR.ImpureHygiene.paramIds jd.params ++
                (Fir.LeanIR.ImpureHygiene.codeBinders jd.value ++ Fir.LeanIR.ImpureHygiene.codeBinders cont))) := by
            simpa [Fir.LeanIR.ImpureHygiene.codeBinders, List.append_assoc] using hHygC
          have hHygPair := List.pairwise_cons.mp hHygAll
          have hHygRest := (List.pairwise_cons.mp hHygAll).2
          have hHygP_BK := List.pairwise_append.mp hHygRest
          have hHygB_K := List.pairwise_append.mp hHygP_BK.2.1
          -- Each jp param has matching local kind
          have hJpParamOk : ∀ p ∈ jd.params.toList, ∃ kp tp, ImpureType.ofExpr? p.type = some tp ∧
              findLocalKind? ctx.localKinds p.fvarId = some kp ∧ abiKind kp = physOfImpure tp := by
            have hAddL : jd.params.toList.foldlM (fun vs p => do
                return (p.fvarId, ← Spec.Check.classify p.type) :: vs) g.vars = .ok gBody.vars := by
              unfold Spec.Check.Context.addParams at hAddP
              obtain ⟨vs, hVs, hEq⟩ := bind_success hAddP
              simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst gBody
              simpa [Array.foldlM_toList] using hVs
            have hClassify : ∀ (ps : List (LCNF.Param .impure)) (vs vs' : List (FVarId × ImpureType)),
                ps.foldlM (fun acc p => do return (p.fvarId, ← Spec.Check.classify p.type) :: acc) vs = .ok vs' →
                ∀ p ∈ ps, ∃ tp, ImpureType.ofExpr? p.type = some tp := by
              intro ps; induction ps with
              | nil => intro _ _ _ _ hp; cases hp
              | cons q qt ih =>
                  intro vs vs' hF p hp
                  rw [List.foldlM_cons] at hF
                  obtain ⟨mid, hMid, hF'⟩ := bind_success hF
                  cases hTQ : ImpureType.ofExpr? q.type with
                  | none => simp [Spec.Check.classify, hTQ, bind, Except.bind] at hMid
                  | some tq =>
                      rcases List.mem_cons.mp hp with rfl | hp'
                      · exact ⟨tq, hTQ⟩
                      · exact ih mid vs' hF' p hp'
            have hInsMem : ∀ (ps : List (LCNF.Param .impure)) (rows : List (FVarId × AbiKind)),
                collectJoinParamKindInsertions jd ps = .ok rows →
                ∀ p ∈ ps, ∃ kp, checkedJoinParamKind jd p = .ok kp ∧ (p.fvarId, kp) ∈ rows := by
              intro ps; induction ps with
              | nil => intro _ _ _ hp; cases hp
              | cons q qt ih =>
                  intro rows hC p hp
                  simp only [collectJoinParamKindInsertions] at hC
                  obtain ⟨kq, hKQ, hC1⟩ := bind_success hC
                  obtain ⟨rs, hRS, hCEq⟩ := bind_success hC1
                  simp only [pure, Except.pure, Except.ok.injEq] at hCEq; subst rows
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact ⟨kq, hKQ, List.mem_cons_self ..⟩
                  · obtain ⟨kp, hKP, hIn⟩ := ih rs hRS p hp'
                    exact ⟨kp, hKP, List.mem_cons_of_mem _ hIn⟩
            intro p hp
            obtain ⟨tp, hTP⟩ := hClassify jd.params.toList g.vars gBody.vars hAddL p hp
            obtain ⟨kp, hKP, hInP⟩ := hInsMem jd.params.toList insP hInsP p hp
            have hAvUpd : ∀ u ∈ updB ++ updK, u.1.name ≠ p.fvarId.name := by
              intro u hu
              have hInParam : p.fvarId ∈ Fir.LeanIR.ImpureHygiene.paramIds jd.params :=
                List.mem_map.mpr ⟨p, hp, rfl⟩
              have hSubB := (collectEffectiveLocalKindUpdates_names_sublist mod.program jd.value insB updB hInsB hUpdB).trans
                (collectLocalKindInsertions_names_sublist jd.value insB hInsB)
              have hSubK := (collectEffectiveLocalKindUpdates_names_sublist mod.program cont insK updK hInsK hUpdK).trans
                (collectLocalKindInsertions_names_sublist cont insK hInsK)
              have hInBK : u.1 ∈ Fir.LeanIR.ImpureHygiene.codeBinders jd.value ++ Fir.LeanIR.ImpureHygiene.codeBinders cont := by
                rcases List.mem_append.mp hu with hB | hK
                · exact List.mem_append_left _ (hSubB.mem (List.mem_map.mpr ⟨u, hB, rfl⟩))
                · exact List.mem_append_right _ (hSubK.mem (List.mem_map.mpr ⟨u, hK, rfl⟩))
              exact Ne.symm (hHygP_BK.2.2 p.fvarId hInParam u.1 hInBK)
            have hFound := hInsJpM p.fvarId kp (List.mem_append_left _ (List.mem_append_left _ hInP)) hAvUpd
            exact ⟨kp, tp, hTP, hFound, checkedJoinParamKind_phys hTP hKP⟩
          -- Check body spec (either reset = false or reset = true)
          have hBodySpec : ∃ rst gB',
              Spec.Check.code { g with joins := (jd.fvarId, jd.params, rst) :: g.joins } cont = .ok () ∧
              gB'.program = mod.program ∧ gB'.arch = .bits32 ∧
              gB'.result = g.result ∧ gB'.vars = gBody.vars ∧ gB'.joins = g.joins ∧
              (∀ b owner, gB'.tokens.lookup b = some owner →
                ∃ ko, findLocalKind? ctx.localKinds owner = some ko ∧ abiKind ko = .i32) ∧
              Spec.Check.code gB' jd.value = .ok () := by
            cases hCB : Spec.Check.code gBody jd.value with
            | ok u =>
                cases u
                rw [hCB] at hSpec2
                simp only at hSpec2
                unfold Spec.Check.Context.addParams at hAddP
                obtain ⟨vs, _, hEq⟩ := bind_success hAddP
                simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst gBody
                exact ⟨false, { g with vars := vs }, hSpec2, hGProg, hArch, rfl, rfl, rfl, hTokens, hCB⟩
            | error err =>
                rw [hCB] at hSpec2
                by_cases hRP : Spec.Check.resetParams jd.params = true
                · simp only [hRP, ↓reduceIte] at hSpec2
                  cases hPL : jd.params.toList with
                  | nil => simp [hPL, throw, throwThe, MonadExceptOf.throw] at hSpec2
                  | cons x1 r1 =>
                      cases r1 with
                      | nil => simp [hPL, throw, throwThe, MonadExceptOf.throw] at hSpec2
                      | cons x2 r2 =>
                          cases r2 with
                          | cons _ _ => simp [hPL, throw, throwThe, MonadExceptOf.throw] at hSpec2
                          | nil =>
                              simp only [hPL] at hSpec2
                              cases hCR : Spec.Check.code { gBody with tokens := (x2.fvarId, x1.fvarId) :: gBody.tokens } jd.value with
                              | error _ => simp [hCR, throw, throwThe, MonadExceptOf.throw] at hSpec2
                              | ok u =>
                                  cases u
                                  rw [hCR] at hSpec2
                                  simp only at hSpec2
                                  have hX1T : ImpureType.ofExpr? x1.type = some .tobject := by
                                    simp only [Spec.Check.resetParams, hPL, Bool.and_eq_true] at hRP
                                    exact option_impureType_beq_eq hRP.1
                                  have hX1Mem : x1 ∈ jd.params.toList := by rw [hPL]; exact List.mem_cons_self ..
                                  obtain ⟨kx1, tx1, hTX1, hFX1, hKX1Phys⟩ := hJpParamOk x1 hX1Mem
                                  have hEqT1 : tx1 = .tobject := Option.some.inj (hTX1.symm.trans hX1T)
                                  subst hEqT1
                                  unfold Spec.Check.Context.addParams at hAddP
                                  obtain ⟨vs, _, hEq⟩ := bind_success hAddP
                                  simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst gBody
                                  refine ⟨true, { g with vars := vs, tokens := (x2.fvarId, x1.fvarId) :: g.tokens },
                                    hSpec2, hGProg, hArch, rfl, rfl, rfl, ?_, hCR⟩
                                  intro b owner hLB
                                  cases hEqB : (x2.fvarId == b) with
                                  | true =>
                                      have hB : x2.fvarId = b := fvarId_beq_eq hEqB; subst hB
                                      rw [list_lookup_cons_self] at hLB; cases hLB
                                      exact ⟨kx1, hFX1, hKX1Phys⟩
                                  | false =>
                                      rw [list_lookup_cons_ne hEqB] at hLB
                                      exact hTokens b owner hLB
                · simp [hRP, throw, throwThe, MonadExceptOf.throw] at hSpec2
          obtain ⟨rst, gB', hContSpec, hGBProg, hGBArch, hGBRes, hGBVars, hGBJoins, hGBTokens, hBodySpecOk⟩ := hBodySpec
          have hVarsBody : ∀ x tx, gB'.vars.lookup x = some tx →
              ∃ kx, findLocalKind? ctx.localKinds x = some kx ∧ abiKind kx = physOfImpure tx := by
            rw [hGBVars]
            have hAddL : jd.params.toList.foldlM (fun vs p => do
                return (p.fvarId, ← Spec.Check.classify p.type) :: vs) g.vars = .ok gBody.vars := by
              unfold Spec.Check.Context.addParams at hAddP
              obtain ⟨vs, hVs, hEq⟩ := bind_success hAddP
              simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst gBody
              simpa [Array.foldlM_toList] using hVs
            have hFoldVars : ∀ (ps : List (LCNF.Param .impure)) (vs vs' : List (FVarId × ImpureType)),
                (∀ p ∈ ps, ∃ kp tp, ImpureType.ofExpr? p.type = some tp ∧
                  findLocalKind? ctx.localKinds p.fvarId = some kp ∧ abiKind kp = physOfImpure tp) →
                (∀ x tx, vs.lookup x = some tx →
                  ∃ kx, findLocalKind? ctx.localKinds x = some kx ∧ abiKind kx = physOfImpure tx) →
                ps.foldlM (fun acc p => do return (p.fvarId, ← Spec.Check.classify p.type) :: acc) vs = .ok vs' →
                ∀ x tx, vs'.lookup x = some tx →
                  ∃ kx, findLocalKind? ctx.localKinds x = some kx ∧ abiKind kx = physOfImpure tx := by
              intro ps; induction ps with
              | nil =>
                  intro vs vs' _ hV hF
                  simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
                  subst vs'; exact hV
              | cons q qt ih =>
                  intro vs vs' hPs hV hF
                  rw [List.foldlM_cons] at hF
                  obtain ⟨mid, hMid, hF'⟩ := bind_success hF
                  cases hTQ : ImpureType.ofExpr? q.type with
                  | none => simp [Spec.Check.classify, hTQ, bind, Except.bind] at hMid
                  | some tq =>
                      simp only [Spec.Check.classify, hTQ, bind, Except.bind, pure, Except.pure,
                        Except.ok.injEq] at hMid
                      subst mid
                      apply ih ((q.fvarId, tq) :: vs) vs'
                        (fun p hp => hPs p (List.mem_cons_of_mem _ hp)) _ hF'
                      intro x tx hLx
                      cases hEq : (q.fvarId == x) with
                      | true =>
                          have hQ : q.fvarId = x := fvarId_beq_eq hEq; subst hQ
                          rw [list_lookup_cons_self] at hLx; cases hLx
                          obtain ⟨kq, tq', hTQ', hFQ, hKQPhys⟩ := hPs q (List.mem_cons_self ..)
                          have hEqT : tq' = tq := Option.some.inj (hTQ'.symm.trans hTQ); subst hEqT
                          exact ⟨kq, hFQ, hKQPhys⟩
                      | false =>
                          rw [list_lookup_cons_ne hEq] at hLx
                          exact hV x tx hLx
            exact hFoldVars jd.params.toList g.vars gBody.vars hJpParamOk hVars hAddL
          -- Unpack hChk on [.block jd.fvarId entryCode] ++ bodyCode
          rw [List.singleton_append, checkInstructions_cons] at hChk
          obtain ⟨fBlk, hBlkChk, hChk1⟩ := bind_success hChk
          obtain ⟨fBody, hBodyChk, _⟩ := bind_success hChk1
          simp only [checkInstruction] at hBlkChk
          obtain ⟨fEnt, hEntryChk, _⟩ := bind_success hBlkChk
          -- InsJpMatch for body and cont
          have hInsBM : ∀ x k, (x, k) ∈ insB → (∀ u ∈ updB, u.1.name ≠ x.name) →
              findLocalKind? ctx.localKinds x = some k := by
            intro x k hx hAv
            apply hInsJpM x k (List.mem_append_left _ (List.mem_append_right _ hx))
            intro u hu
            rcases List.mem_append.mp hu with hB | hK
            · exact hAv u hB
            · have hInB := (collectLocalKindInsertions_names_sublist jd.value insB hInsB).mem
                (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
              have hInK := ((collectEffectiveLocalKindUpdates_names_sublist mod.program cont insK updK hInsK hUpdK).trans
                (collectLocalKindInsertions_names_sublist cont insK hInsK)).mem
                (List.mem_map.mpr ⟨u, hK, rfl⟩)
              exact Ne.symm (hHygB_K.2.2 x hInB u.1 hInK)
          have hInsKM : ∀ x k, (x, k) ∈ insK → (∀ u ∈ updK, u.1.name ≠ x.name) →
              findLocalKind? ctx.localKinds x = some k := by
            intro x k hx hAv
            apply hInsJpM x k (List.mem_append_right _ hx)
            intro u hu
            rcases List.mem_append.mp hu with hB | hK
            · have hInK := (collectLocalKindInsertions_names_sublist cont insK hInsK).mem
                (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
              have hInB := ((collectEffectiveLocalKindUpdates_names_sublist mod.program jd.value insB updB hInsB hUpdB).trans
                (collectLocalKindInsertions_names_sublist jd.value insB hInsB)).mem
                (List.mem_map.mpr ⟨u, hB, rfl⟩)
              exact hHygB_K.2.2 u.1 hInB x hInK
            · exact hAv u hK
          have hJoinsCont : ∀ j ps rst',
              ((jd.fvarId, (jd.params, rst)) :: g.joins).lookup j = some (ps, rst') →
              ∃ jd', findJoinPoint? ((jd.fvarId, jd) :: ctx.joins) j = some jd' ∧ jd'.params = ps ∧
                (findLabel? (some jd.fvarId :: ls) j).isSome = true ∧
                ∀ p ∈ jd'.params.toList, ∃ kp tp, ImpureType.ofExpr? p.type = some tp ∧
                  findLocalKind? ctx.localKinds p.fvarId = some kp ∧ abiKind kp = physOfImpure tp := by
            intro j ps rst' hL
            cases hEq : (jd.fvarId == j) with
            | true =>
                have hJ : jd.fvarId = j := fvarId_beq_eq hEq; subst hJ
                rw [list_lookup_cons_self] at hL
                simp only [Option.some.injEq, Prod.mk.injEq] at hL
                refine ⟨jd, by simp [findJoinPoint?], hL.1, by simp [findLabel?], hJpParamOk⟩
            | false =>
                rw [list_lookup_cons_ne hEq] at hL
                obtain ⟨jd', hFJ', hP', hLbl', hPs'⟩ := hJoins j ps rst' hL
                have hNe : jd.fvarId.name ≠ j.name := by
                  intro hN
                  have hFreshId := hFresh j ps rst' hL jd.fvarId (by
                    simp [Fir.LeanIR.ImpureHygiene.codeBinders])
                  exact hFreshId hN
                refine ⟨jd', by simp [findJoinPoint?, hNe, hFJ'], hP', ?_, hPs'⟩
                simp [findLabel?, hNe, hLbl']
          have hFreshCurrentCont : ∀ x ∈ Fir.LeanIR.ImpureHygiene.codeBinders cont,
              jd.fvarId.name ≠ x.name := by
            intro x hx hEq
            have hXRest : x ∈ Fir.LeanIR.ImpureHygiene.paramIds jd.params ++
                (Fir.LeanIR.ImpureHygiene.codeBinders jd.value ++
                  Fir.LeanIR.ImpureHygiene.codeBinders cont) :=
              List.mem_append_right _ (List.mem_append_right _ hx)
            exact hHygPair.1 x hXRest hEq
          have hFreshEntry : ∀ j ps' rst',
              ((jd.fvarId, (jd.params, rst)) :: g.joins).lookup j = some (ps', rst') →
              ∀ x ∈ Fir.LeanIR.ImpureHygiene.codeBinders cont, x.name ≠ j.name := by
            intro j ps' rst' hJ x hx
            cases hEq : (jd.fvarId == j) with
            | true =>
                have hId : jd.fvarId = j := fvarId_beq_eq hEq
                have hName : jd.fvarId.name = j.name := congrArg FVarId.name hId
                intro hNameX
                exact hFreshCurrentCont x hx (hName.trans hNameX.symm)
            | false =>
                rw [list_lookup_cons_ne hEq] at hJ
                apply hFresh j ps' rst' hJ x
                have hXRest : x ∈ Fir.LeanIR.ImpureHygiene.paramIds jd.params ++
                    Fir.LeanIR.ImpureHygiene.codeBinders jd.value ++
                      Fir.LeanIR.ImpureHygiene.codeBinders cont :=
                  List.mem_append_right _ hx
                simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using
                  List.mem_cons_of_mem jd.fvarId hXRest
          have hJoinsBody : ∀ j ps' rst', gB'.joins.lookup j = some (ps', rst') →
              ∃ jd', findJoinPoint? ((jd.fvarId, jd) :: ctx.joins) j = some jd' ∧
                jd'.params = ps' ∧ (findLabel? ls j).isSome = true ∧
                ∀ p ∈ jd'.params.toList, ∃ kp tp, ImpureType.ofExpr? p.type = some tp ∧
                  findLocalKind? ctx.localKinds p.fvarId = some kp ∧ abiKind kp = physOfImpure tp := by
            intro j ps' rst' hJ
            have hOld : g.joins.lookup j = some (ps', rst') := by simpa [hGBJoins] using hJ
            obtain ⟨jd', hFJ', hP', hLbl', hPs'⟩ := hJoins j ps' rst' hOld
            have hNe : jd.fvarId.name ≠ j.name := by
              intro hN
              have hFreshId := hFresh j ps' rst' hOld jd.fvarId (by
                simp [Fir.LeanIR.ImpureHygiene.codeBinders])
              exact hFreshId hN
            exact ⟨jd', by simp [findJoinPoint?, hNe, hFJ'], hP', hLbl', hPs'⟩
          have hFreshBody : ∀ j ps' rst', gB'.joins.lookup j = some (ps', rst') →
              ∀ x ∈ Fir.LeanIR.ImpureHygiene.codeBinders jd.value, x.name ≠ j.name := by
            intro j ps' rst' hJ x hx
            have hOld : g.joins.lookup j = some (ps', rst') := by simpa [hGBJoins] using hJ
            apply hFresh j ps' rst' hOld x
            have hXRest : x ∈ Fir.LeanIR.ImpureHygiene.paramIds jd.params ++
                Fir.LeanIR.ImpureHygiene.codeBinders jd.value ++
                  Fir.LeanIR.ImpureHygiene.codeBinders cont :=
              List.mem_append_left _ (List.mem_append_right _ hx)
            simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using
              List.mem_cons_of_mem jd.fvarId hXRest
          have hEntryFlow := ih (sizeOf cont) (by simp +arith) cont rfl
            (ctx := { ctx with joins := (jd.fvarId, jd) :: ctx.joins })
            (g := { g with joins := (jd.fvarId, jd.params, rst) :: g.joins })
            hProg (by simpa using hGProg) hArch hLoc hNoCands hRes hVars hTokens hJoinsCont
            hInsK hUpdK (fun x k hx => hUpdM x k (List.mem_append_right _ hx))
            hInsKM hHygB_K.2.1 hFreshEntry hContSpec hEntryC hEntryChk hApps.block
          have hBodyFlow := ih (sizeOf jd.value) (by cases jd; simp [Fir.LeanIR.CoreBodies.funDecl_value_mk]; omega) jd.value rfl
            (ctx := { ctx with joins := (jd.fvarId, jd) :: ctx.joins })
            hProg hGBProg hGBArch hLoc hNoCands (hGBRes ▸ hRes) hVarsBody hGBTokens hJoinsBody
            hInsB hUpdB (fun x k hx => hUpdM x k (List.mem_append_left _ hx))
            hInsBM hHygB_K.1 hFreshBody hBodySpecOk hBodyC hBodyChk hApps.right
          exact .block hEntryFlow hBodyFlow
  | cases cs =>
      obtain ⟨fb, hFB, hChain⟩ := compileCode_cases_inv' hComp
      simp only [Spec.Check.code] at hSpec
      obtain ⟨_, _, hSpec1⟩ := bind_success hSpec
      obtain ⟨td, hGetD, hSpec2⟩ := bind_success hSpec1
      obtain ⟨_, hReqD, hAltsSpec⟩ := bind_success hSpec2
      have hDiscr : ∃ kd, findLocalKind? ctx.localKinds cs.discr = some kd ∧ abiKind kd = .i32 := by
        simp only [Spec.Check.Context.get] at hGetD
        cases hL : g.vars.lookup cs.discr with
        | none => simp [hL] at hGetD
        | some td' =>
            simp only [hL, Except.ok.injEq] at hGetD; subst td'
            simp only [Spec.Check.requireThat] at hReqD
            split at hReqD
            · next hAll =>
                have hVD : td.isValidCasesDiscr = true :=
                  (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hAll).1).2
                obtain ⟨kd, hKD, hKDPhys⟩ := hVars cs.discr td hL
                refine ⟨kd, hKD, hKDPhys.trans ?_⟩
                cases td with
                | scalar s => cases s <;> first | rfl | exact absurd hVD (by decide)
                | _ => rfl
            · cases hReqD
      have hBranchVars : ∀ (x : FVarId) (idx : Nat) (isRef : Bool) (y : FVarId) (ty : ImpureType),
          (g.branch x idx isRef).vars.lookup y = some ty →
          ∃ ky, findLocalKind? ctx.localKinds y = some ky ∧ abiKind ky = physOfImpure ty := by
        intro x idx isRef y ty hL
        have hStep1 : ∀ y' ty',
            (if g.vars.lookup x == some .tobject && isRef then (x, .object) :: g.vars else g.vars).lookup y' = some ty' →
            ∃ ky, findLocalKind? ctx.localKinds y' = some ky ∧ abiKind ky = physOfImpure ty' := by
          intro y' ty' hL1
          split at hL1
          · next hC =>
              cases hEq : (x == y') with
              | true =>
                  have hXY : x = y' := fvarId_beq_eq hEq; subst hXY
                  rw [list_lookup_cons_self] at hL1; cases hL1
                  have hLook : g.vars.lookup x = some .tobject :=
                    option_impureType_beq_eq (Bool.and_eq_true _ _ |>.mp hC).1
                  exact hVars x .tobject hLook
              | false =>
                  rw [list_lookup_cons_ne hEq] at hL1; exact hVars y' ty' hL1
          · exact hVars y' ty' hL1
        unfold Spec.Check.Context.branch at hL
        dsimp only at hL
        cases hTok : g.tokens.lookup x with
        | none => simp only [hTok] at hL; exact hStep1 y ty hL
        | some owner =>
            cases idx with
            | zero =>
                simp only [hTok] at hL
                cases hEq : (owner == y) with
                | true =>
                    have hOY : owner = y := fvarId_beq_eq hEq; subst hOY
                    rw [list_lookup_cons_self] at hL; cases hL
                    exact hTokens x owner hTok
                | false =>
                    rw [list_lookup_cons_ne hEq] at hL; exact hStep1 y ty hL
            | succ _ => simp only [hTok] at hL; exact hStep1 y ty hL
      -- Extract per-alternative facts from Spec.Check.alternatives, collectLocalKindInsertionsAlts,
      -- collectEffectiveLocalKindUpdatesAlts, and BinderNamesUnique (altsBinders ...)
      have hAltExtract : ∀ (alts : List (LCNF.Alt .impure)) (fallOpt : Option Nat)
          (insA updA : List (FVarId × AbiKind)),
          Spec.Check.alternatives g cs.discr fallOpt alts = .ok () →
          collectLocalKindInsertionsAlts alts = .ok insA →
          collectEffectiveLocalKindUpdatesAlts mod.program alts = .ok updA →
          (∀ x k, (x, k) ∈ updA → findLocalKind? ctx.localKinds x = some k) →
          (∀ x k, (x, k) ∈ insA → (∀ u ∈ updA, u.1.name ≠ x.name) → findLocalKind? ctx.localKinds x = some k) →
          Fir.LeanIR.ImpureHygiene.BinderNamesUnique (Fir.LeanIR.ImpureHygiene.altsBinders alts) →
          ∀ alt ∈ alts,
            (∃ gAlt, gAlt.program = mod.program ∧ gAlt.arch = .bits32 ∧ gAlt.result = g.result ∧
              gAlt.joins = g.joins ∧ gAlt.tokens = g.tokens ∧
              (∀ y ty, gAlt.vars.lookup y = some ty →
                ∃ ky, findLocalKind? ctx.localKinds y = some ky ∧ abiKind ky = physOfImpure ty) ∧
              Spec.Check.code gAlt alt.getCode = .ok ()) ∧
            (∃ ins1 upd1, collectLocalKindInsertions alt.getCode = .ok ins1 ∧
              collectEffectiveLocalKindUpdates mod.program alt.getCode = .ok upd1 ∧
              (∀ x k, (x, k) ∈ upd1 → findLocalKind? ctx.localKinds x = some k) ∧
              (∀ x k, (x, k) ∈ ins1 → (∀ u ∈ upd1, u.1.name ≠ x.name) → findLocalKind? ctx.localKinds x = some k) ∧
              Fir.LeanIR.ImpureHygiene.BinderNamesUnique (Fir.LeanIR.ImpureHygiene.codeBinders alt.getCode)) := by
        intro alts
        induction alts with
        | nil => intro _ _ _ _ _ _ _ _ _ _ hm; cases hm
        | cons a rest ih =>
            intro fallOpt insA updA hAS hIA hUA hUM hIM hHA alt hAltMem
            simp only [collectLocalKindInsertionsAlts] at hIA
            obtain ⟨ins1, hI1, hIA1⟩ := bind_success hIA
            obtain ⟨insR, hIR, hIAEq⟩ := bind_success hIA1
            simp only [pure, Except.pure, Except.ok.injEq] at hIAEq; subst insA
            simp only [collectEffectiveLocalKindUpdatesAlts] at hUA
            obtain ⟨upd1, hU1, hUA1⟩ := bind_success hUA
            obtain ⟨updR, hUR, hUAEq⟩ := bind_success hUA1
            simp only [pure, Except.pure, Except.ok.injEq] at hUAEq; subst updA
            have hHygPair : Fir.LeanIR.ImpureHygiene.BinderNamesUnique
                (Fir.LeanIR.ImpureHygiene.codeBinders a.getCode ++ Fir.LeanIR.ImpureHygiene.altsBinders rest) := by
              cases a with
              | alt _ _ _ imp => nomatch imp
              | ctorAlt _ _ => simpa [Fir.LeanIR.ImpureHygiene.altsBinders, Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt] using hHA
              | default _ => simpa [Fir.LeanIR.ImpureHygiene.altsBinders, Fir.LeanIR.CoreBodies.alt_getCode_default] using hHA
            have hSplitH := List.pairwise_append.mp hHygPair
            have hSub1 := (collectEffectiveLocalKindUpdates_names_sublist mod.program a.getCode ins1 upd1 hI1 hU1).trans
              (collectLocalKindInsertions_names_sublist a.getCode ins1 hI1)
            have hSubR : (updR.map Prod.fst).Sublist (Fir.LeanIR.ImpureHygiene.altsBinders rest) := by
              have hIR' : collectLocalKindInsertions (.cases ⟨cs.typeName, cs.resultType, cs.discr, rest.toArray⟩) = .ok insR := by
                simp only [collectLocalKindInsertions, Fir.LeanIR.CoreBodies.cases_alts_mk, List.toList_toArray]; exact hIR
              have hUR' : collectEffectiveLocalKindUpdates mod.program (.cases ⟨cs.typeName, cs.resultType, cs.discr, rest.toArray⟩) = .ok updR := by
                simp only [collectEffectiveLocalKindUpdates, Fir.LeanIR.CoreBodies.cases_alts_mk, List.toList_toArray]; exact hUR
              have h1 := collectEffectiveLocalKindUpdates_names_sublist mod.program
                (.cases ⟨cs.typeName, cs.resultType, cs.discr, rest.toArray⟩) insR updR hIR' hUR'
              have h2 := collectLocalKindInsertions_names_sublist
                (.cases ⟨cs.typeName, cs.resultType, cs.discr, rest.toArray⟩) insR hIR'
              simpa [Fir.LeanIR.ImpureHygiene.codeBinders, Fir.LeanIR.CoreBodies.cases_alts_mk, List.toList_toArray] using h1.trans h2
            have hIM1 : ∀ x k, (x, k) ∈ ins1 → (∀ u ∈ upd1, u.1.name ≠ x.name) → findLocalKind? ctx.localKinds x = some k := by
              intro x k hx hAv
              apply hIM x k (List.mem_append_left _ hx)
              intro u hu
              rcases List.mem_append.mp hu with h1 | hR
              · exact hAv u h1
              · have hIn1 := (collectLocalKindInsertions_names_sublist a.getCode ins1 hI1).mem
                  (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
                have hInR := hSubR.mem (List.mem_map.mpr ⟨u, hR, rfl⟩)
                exact Ne.symm (hSplitH.2.2 x hIn1 u.1 hInR)
            have hIMR : ∀ x k, (x, k) ∈ insR → (∀ u ∈ updR, u.1.name ≠ x.name) → findLocalKind? ctx.localKinds x = some k := by
              intro x k hx hAv
              apply hIM x k (List.mem_append_right _ hx)
              intro u hu
              rcases List.mem_append.mp hu with h1 | hR
              · have hIn1 := hSub1.mem (List.mem_map.mpr ⟨u, h1, rfl⟩)
                have hSubInsR : (insR.map Prod.fst).Sublist (Fir.LeanIR.ImpureHygiene.altsBinders rest) := by
                  have hIR' : collectLocalKindInsertions (.cases ⟨cs.typeName, cs.resultType, cs.discr, rest.toArray⟩) = .ok insR := by
                    simp only [collectLocalKindInsertions, Fir.LeanIR.CoreBodies.cases_alts_mk, List.toList_toArray]; exact hIR
                  have h2 := collectLocalKindInsertions_names_sublist
                    (.cases ⟨cs.typeName, cs.resultType, cs.discr, rest.toArray⟩) insR hIR'
                  simpa [Fir.LeanIR.ImpureHygiene.codeBinders, Fir.LeanIR.CoreBodies.cases_alts_mk, List.toList_toArray] using h2
                have hInR := hSubInsR.mem (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
                exact hSplitH.2.2 u.1 hIn1 x hInR
              · exact hAv u hR
            cases a with
            | alt _ _ _ imp => nomatch imp
            | ctorAlt info body =>
                simp only [Spec.Check.alternatives] at hAS
                obtain ⟨_, hCodeA, hRestAS⟩ := bind_success hAS
                rcases List.mem_cons.mp hAltMem with rfl | hInRest
                · refine ⟨⟨g.branch cs.discr info.cidx info.isRef, hGProg, hArch, rfl, rfl, rfl,
                      hBranchVars cs.discr info.cidx info.isRef,
                      by rw [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt]; exact hCodeA⟩,
                    ⟨ins1, upd1, hI1, hU1, fun x k hx => hUM x k (List.mem_append_left _ hx), hIM1, hSplitH.1⟩⟩
                · exact ih _ insR updR hRestAS hIR hUR (fun x k hx => hUM x k (List.mem_append_right _ hx))
                    hIMR hSplitH.2.1 alt hInRest
            | default body =>
                cases fallOpt with
                | none =>
                    simp only [Spec.Check.alternatives] at hAS
                    obtain ⟨_, hCodeA, hRestAS⟩ := bind_success hAS
                    rcases List.mem_cons.mp hAltMem with rfl | hInRest
                    · exact ⟨⟨g, hGProg, hArch, rfl, rfl, rfl, hVars,
                          by rw [Fir.LeanIR.CoreBodies.alt_getCode_default]; exact hCodeA⟩,
                        ⟨ins1, upd1, hI1, hU1, fun x k hx => hUM x k (List.mem_append_left _ hx), hIM1, hSplitH.1⟩⟩
                    · exact ih _ insR updR hRestAS hIR hUR (fun x k hx => hUM x k (List.mem_append_right _ hx))
                        hIMR hSplitH.2.1 alt hInRest
                | some n =>
                    simp only [Spec.Check.alternatives] at hAS
                    obtain ⟨_, hCodeA, hRestAS⟩ := bind_success hAS
                    rcases List.mem_cons.mp hAltMem with rfl | hInRest
                    · exact ⟨⟨g.branch cs.discr n false, hGProg, hArch, rfl, rfl, rfl,
                          hBranchVars cs.discr n false,
                          by rw [Fir.LeanIR.CoreBodies.alt_getCode_default]; exact hCodeA⟩,
                        ⟨ins1, upd1, hI1, hU1, fun x k hx => hUM x k (List.mem_append_left _ hx), hIM1, hSplitH.1⟩⟩
                    · exact ih _ insR updR hRestAS hIR hUR (fun x k hx => hUM x k (List.mem_append_right _ hx))
                        hIMR hSplitH.2.1 alt hInRest
      have hEachAlt := hAltExtract cs.alts.toList none ins upd hAltsSpec
        (by simpa [collectLocalKindInsertions] using hInsC)
        (by simpa [collectEffectiveLocalKindUpdates] using hUpdC) hUpdM hInsJpM
        (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hHygC)
      -- Helper: any alternative code satisfies StrictFlow under any shifted label context
      have hAltFlow : ∀ (alt : LCNF.Alt .impure) (hMem : alt ∈ cs.alts.toList)
          (ls' : LabelContext) (ts' : List LabelTarget) (s' : Option OperandStack) (fl : Flow)
          (altCode : List Fir.Wasm.Instruction),
          (∀ l, (findLabel? ls l).isSome = true → (findLabel? ls' l).isSome = true) →
          compileCode ctx alt.getCode = .ok altCode →
          checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s' altCode = .ok fl →
          ApplyRows mod.program raw altCode →
          StrictFlow raw fn ls' [] altCode [] := by
        intro alt hMem ls' ts' s' fl altCode hLblShift hCompA hChkA hAltApps
        obtain ⟨⟨gAlt, hGAltP, hGAltA, hGAltR, hGAltJ, hGAltT, hGAltV, hSpecA⟩,
          ⟨ins1, upd1, hI1, hU1, hUM1, hIM1, hH1⟩⟩ := hEachAlt alt hMem
        have hSizeLt : sizeOf alt.getCode < sizeOf (LCNF.Code.cases cs) := by
          have h1 : sizeOf alt < sizeOf cs.alts.toList := List.sizeOf_lt_of_mem hMem
          have h2 : sizeOf alt.getCode < sizeOf alt := by
            cases alt with
            | alt _ _ _ imp => nomatch imp
            | ctorAlt _ _ => simp [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt]
            | default _ => simp [Fir.LeanIR.CoreBodies.alt_getCode_default]
          have h3 : sizeOf cs.alts.toList < sizeOf (LCNF.Code.cases cs) := by
            rcases cs with ⟨_, _, _, ⟨alts⟩⟩; simp [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega
          omega
        exact ih (sizeOf alt.getCode) hSizeLt alt.getCode rfl
          hProg hGAltP hGAltA hLoc hNoCands (hGAltR ▸ hRes) hGAltV (hGAltT ▸ hTokens)
          (fun j ps rst hj => by
            obtain ⟨jd, hFJ, hPs, hL, hJPs⟩ := hJoins j ps rst (hGAltJ ▸ hj)
            exact ⟨jd, hFJ, hPs, hLblShift j hL, hJPs⟩)
          hI1 hU1 hUM1 hIM1 hH1
          (by
            intro j ps rst hJ x hx
            have hOld : g.joins.lookup j = some (ps, rst) := by simpa [hGAltJ] using hJ
            apply hFresh j ps rst hOld x
            simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using
              mem_altsBinders_of_mem hMem hx)
          hSpecA hCompA hChkA hAltApps
      -- Fold over compileCaseChainWithM
      have hChainFlow : ∀ (alts : List (LCNF.Alt .impure))
          (hSub : ∀ a ∈ alts, a ∈ cs.alts.toList)
          (ls' : LabelContext) (ts' : List LabelTarget) (s' : Option OperandStack) (fl : Flow)
          (chCode : List Fir.Wasm.Instruction),
          (∀ l, (findLabel? ls l).isSome = true → (findLabel? ls' l).isSome = true) →
          compileCaseChainWithM (compileCodeCore ctx)
            (caseDiscriminatorMode ctx cs.discr) cs.discr alts fb = some (.ok chCode) →
          checkInstructions { validationContext raw.checkIndex raw fn with labels := ts' } s' chCode = .ok fl →
          ApplyRows mod.program raw chCode →
          StrictFlow raw fn ls' [] chCode [] := by
        intro alts
        induction alts with
        | nil =>
            intro _ ls' ts' s' fl chCode hShift hCh hChkCh hChApps
            rw [compileCaseChainWithM.eq_def] at hCh
            have hEq : fb = chCode := Except.ok.inj (Option.some.inj hCh)
            subst chCode
            rcases compileCaseFallback_of_core hFB with rfl | ⟨defCode, hDefMem, hDefComp⟩
            · exact .unreachable .nil
            · exact hAltFlow (.default defCode) hDefMem ls' ts' s' fl fb hShift
                (by rw [Fir.LeanIR.CoreBodies.alt_getCode_default]; exact hDefComp) hChkCh hChApps
        | cons alt rest ih =>
            intro hSub ls' ts' s' fl chCode hShift hCh hChkCh hChApps
            rw [compileCaseChainWithM.eq_def] at hCh
            cases alt with
            | alt _ _ _ imp => nomatch imp
            | default _ =>
                exact ih (fun a ha => hSub a (List.mem_cons_of_mem _ ha)) ls' ts' s' fl chCode hShift hCh hChkCh hChApps
            | ctorAlt info body =>
                by_cases hFits : caseConstructorTagFits (caseDiscriminatorMode ctx cs.discr) info = true
                · simp only [hFits, ↓reduceIte] at hCh
                  cases hThn : compileCodeCore ctx body with
                  | none => simp [hThn, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hCh
                  | some rThn =>
                      cases rThn with
                      | error _ => simp [hThn, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hCh; cases hCh
                      | ok thnCode =>
                          cases hEls : compileCaseChainWithM (compileCodeCore ctx)
                              (caseDiscriminatorMode ctx cs.discr) cs.discr rest fb with
                          | none => simp [hThn, hEls, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hCh
                          | some rEls =>
                              cases rEls with
                              | error _ => simp [hThn, hEls, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hCh; cases hCh
                              | ok elsCode =>
                                  simp only [hThn, hEls, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                                    pure, ExceptT.pure] at hCh
                                  have hEq : caseTagTest (caseDiscriminatorMode ctx cs.discr) cs.discr info ++
                                      [caseTagEq (caseDiscriminatorMode ctx cs.discr),
                                        .ifElse thnCode elsCode] = chCode :=
                                    Except.ok.inj (Option.some.inj hCh)
                                  subst chCode
                                  obtain ⟨fTest, _, hChkTest, hChkEqIf⟩ := checkInstructions_append_inv hChkCh
                                  rw [checkInstructions_cons] at hChkEqIf
                                  obtain ⟨_, _, hChkIf1⟩ := bind_success hChkEqIf
                                  obtain ⟨_, hChkIf2, _⟩ := bind_success hChkIf1
                                  rw [checkInstructions_cons] at hChkIf2
                                  obtain ⟨_, hIfChk, _⟩ := bind_success hChkIf2
                                  simp only [checkInstruction] at hIfChk
                                  obtain ⟨argS, _, hIf1⟩ := bind_success hIfChk
                                  obtain ⟨fT, hChkT, hIf2⟩ := bind_success hIf1
                                  obtain ⟨fE, hChkE, _⟩ := bind_success hIf2
                                  have hShift' : ∀ l, (findLabel? ls l).isSome = true →
                                      (findLabel? (none :: ls') l).isSome = true := by
                                    intro l hl; simp [findLabel?, hShift l hl]
                                  have hThnFlow := hAltFlow (.ctorAlt info body)
                                    (hSub _ (List.mem_cons_self ..)) (none :: ls') ts' argS fT thnCode
                                    hShift'
                                    (by rw [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt]
                                        exact finishCompileResult_eq_ok_iff.mpr hThn) hChkT
                                    hChApps.right.tail.thenBody
                                  have hElsFlow := ih (fun a ha => hSub a (List.mem_cons_of_mem _ ha))
                                    (none :: ls') ts' argS fE elsCode hShift' hEls hChkE
                                    hChApps.right.tail.elseBody
                                  obtain ⟨kd, hKD, hKD32⟩ := hDiscr
                                  cases hMode : caseDiscriminatorMode ctx cs.discr with
                                  | scalarUInt8 =>
                                      simp only [caseTagTest, caseTagEq]
                                      have hGet : StrictFlow raw fn ls' [] [.localGet cs.discr] [.i32] := by
                                        rw [← hKD32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hKD])
                                      refine hGet.append ?_
                                      refine (StrictFlow.push_flat (pre := [.i32]) (outs := [.i32]) rfl).append ?_
                                      refine .flat (pre := []) (ins := [.i32, .i32]) (outs := [.i32]) rfl ?_
                                      exact .ifElse (pre := []) hThnFlow hElsFlow .nil
                                  | objectTag =>
                                      rw [hMode] at hChkTest
                                      simp only [caseTagTest, caseTagEq] at hChkTest ⊢
                                      rw [checkInstructions_cons] at hChkTest
                                      obtain ⟨_, _, hT1⟩ := bind_success hChkTest
                                      obtain ⟨_, hT2, _⟩ := bind_success hT1
                                      rw [checkInstructions_cons] at hT2
                                      obtain ⟨_, hGetTagChk, _⟩ := bind_success hT2
                                      have hGetTagSig := checkInstruction_runtime_callSignature? hVal hGetTagChk
                                      have hGet : StrictFlow raw fn ls' [] [.localGet cs.discr] [.i32] := by
                                        rw [← hKD32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hKD])
                                      refine hGet.append ?_
                                      refine .flat (pre := []) (ins := [.i32]) (outs := [.i64])
                                        (inst := .call (.runtime .getTag)) (by
                                        simp [physSig?, hGetTagSig, RuntimeOp.signature,
                                          abiKind, FirTalos.valueType, AbiKind.valueType]) ?_
                                      refine (StrictFlow.push_flat (pre := [.i64]) (outs := [.i64]) rfl).append ?_
                                      refine .flat (pre := []) (ins := [.i64, .i64]) (outs := [.i32]) rfl ?_
                                      exact .ifElse (pre := []) hThnFlow hElsFlow .nil
                · simp [hFits, throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at hCh; cases hCh
      exact hChainFlow cs.alts.toList (fun _ h => h) ls ts stk? flow code (fun _ h => h) hChain hChk hApps
  | oset x i y cont =>
      simp only [collectLocalKindInsertions] at hInsC
      simp only [collectEffectiveLocalKindUpdates] at hUpdC
      simp only [Fir.LeanIR.ImpureHygiene.codeBinders] at hHygC
      obtain ⟨kx, ky, fc, rc, hFX, hArg, hRestC, rfl⟩ := compileCode_oset_inv' hComp
      simp only [Spec.Check.code] at hSpec
      obtain ⟨_, hHeap, hSpec1⟩ := bind_success hSpec
      obtain ⟨_, _, hSpec2⟩ := bind_success hSpec1
      obtain ⟨_, _, hContSpec⟩ := bind_success hSpec2
      have hKx32 : abiKind kx = .i32 := by
        simp only [Spec.Check.Context.heap, Spec.Check.Context.get] at hHeap
        cases hL : g.vars.lookup x with
        | none => simp [hL, bind, Except.bind] at hHeap
        | some tx =>
            simp only [hL, bind, Except.bind, Spec.Check.requireThat] at hHeap
            split at hHeap
            · next hMH =>
                obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                exact hKPhys.trans (mayHeap_physOfImpure hMH)
            · cases hHeap
      rw [List.cons_append, List.cons_append, checkInstructions_cons] at hChk
      obtain ⟨_, _, hChk1⟩ := bind_success hChk
      obtain ⟨_, hChk2, _⟩ := bind_success hChk1
      rw [List.append_assoc] at hChk2
      obtain ⟨_, fAfterFc, _, hChkAfterFc⟩ := checkInstructions_append_inv hChk2
      rw [List.singleton_append, checkInstructions_cons] at hChkAfterFc
      obtain ⟨_, hCallChk, hChk3⟩ := bind_success hChkAfterFc
      obtain ⟨_, hRestChk, _⟩ := bind_success hChk3
      have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
      have hArgFlow := strictFlow_compileArg (raw := raw) (fn := fn) (ls := ls) hLoc hArg [.i32]
      have hRestFlow := ih (sizeOf cont) (by simp +arith) cont rfl
        hProg hGProg hArch hLoc hNoCands hRes hVars hTokens hJoins
        hInsC hUpdC hUpdM hInsJpM hHygC
        (joinFresh_of_subcode hFresh (by intro x hx; simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hx))
        hContSpec hRestC hRestChk hApps.right
      rw [List.cons_append, List.cons_append, List.append_assoc]
      have hGet : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
        rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
      refine hGet.append (hArgFlow.append (.flat (pre := []) (ins := [.i32, abiKind ky]) (outs := [])
        (inst := .call (.runtime (.objectSet i ky))) ?_ hRestFlow))
      simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]
  | uset x i y cont =>
      simp only [collectLocalKindInsertions] at hInsC
      simp only [collectEffectiveLocalKindUpdates] at hUpdC
      simp only [Fir.LeanIR.ImpureHygiene.codeBinders] at hHygC
      obtain ⟨kx, ky, rc, hFX, hFY, hRestC, rfl⟩ := compileCode_uset_inv' hComp
      simp only [Spec.Check.code] at hSpec
      obtain ⟨_, hHeap, hSpec1⟩ := bind_success hSpec
      obtain ⟨ty, hGetY, hSpec2⟩ := bind_success hSpec1
      obtain ⟨_, hReqY, hContSpec⟩ := bind_success hSpec2
      have hKx32 : abiKind kx = .i32 := by
        simp only [Spec.Check.Context.heap, Spec.Check.Context.get] at hHeap
        cases hL : g.vars.lookup x with
        | none => simp [hL, bind, Except.bind] at hHeap
        | some tx =>
            simp only [hL, bind, Except.bind, Spec.Check.requireThat] at hHeap
            split at hHeap
            · next hMH =>
                obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                exact hKPhys.trans (mayHeap_physOfImpure hMH)
            · cases hHeap
      have hKy32 : abiKind ky = .i32 := by
        simp only [Spec.Check.Context.get] at hGetY
        cases hL : g.vars.lookup y with
        | none => simp [hL] at hGetY
        | some ty' =>
            simp only [hL, Except.ok.injEq] at hGetY; subst ty'
            simp only [Spec.Check.requireThat] at hReqY
            split at hReqY
            · next hEqU =>
                have hTyU : ty = .scalar .usize := impureType_beq_eq hEqU
                obtain ⟨ky', hKY', hKPhys⟩ := hVars y ty hL
                have hEq := Option.some.inj (hFY.symm.trans hKY'); subst hEq
                rw [hKPhys, hTyU]; rfl
            · cases hReqY
      obtain ⟨fP, _, hChkP, hRestChk⟩ := checkInstructions_append_inv hChk
      rw [checkInstructions_cons] at hChkP
      obtain ⟨_, _, hP1⟩ := bind_success hChkP
      obtain ⟨_, hP2, _⟩ := bind_success hP1
      rw [checkInstructions_cons] at hP2
      obtain ⟨_, _, hP3⟩ := bind_success hP2
      obtain ⟨_, hP4, _⟩ := bind_success hP3
      rw [checkInstructions_cons] at hP4
      obtain ⟨_, hCallChk, _⟩ := bind_success hP4
      have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
      have hRestFlow := ih (sizeOf cont) (by simp +arith) cont rfl
        hProg hGProg hArch hLoc hNoCands hRes hVars hTokens hJoins
        hInsC hUpdC hUpdM hInsJpM hHygC
        (joinFresh_of_subcode hFresh (by intro x hx; simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hx))
        hContSpec hRestC hRestChk hApps.right
      have hGetX : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
        rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
      have hGetY : StrictFlow raw fn ls [.i32] [.localGet y] [.i32, .i32] := by
        apply StrictFlow.push_flat (m := raw) (fn := fn) (ls := ls)
          (pre := [.i32]) (inst := .localGet y)
        simp [physSig?, hLoc ▸ hFY, hKy32]
      refine hGetX.append (hGetY.append (.flat (pre := []) (ins := [.i32, .i32]) (outs := [])
        (inst := .call (.runtime (.usizeSet i))) ?_ hRestFlow))
      simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]
  | sset x w o y e cont =>
      simp only [collectLocalKindInsertions] at hInsC
      simp only [collectEffectiveLocalKindUpdates] at hUpdC
      simp only [Fir.LeanIR.ImpureHygiene.codeBinders] at hHygC
      obtain ⟨kx, ky, rc, hFX, hFY, hRestC, rfl⟩ := compileCode_sset_inv' hComp
      simp only [Spec.Check.code] at hSpec
      obtain ⟨_, hHeap, hSpec1⟩ := bind_success hSpec
      obtain ⟨_, _, hSpec2⟩ := bind_success hSpec1
      obtain ⟨_, _, hSpec3⟩ := bind_success hSpec2
      obtain ⟨_, _, hContSpec⟩ := bind_success hSpec3
      have hKx32 : abiKind kx = .i32 := by
        simp only [Spec.Check.Context.heap, Spec.Check.Context.get] at hHeap
        cases hL : g.vars.lookup x with
        | none => simp [hL, bind, Except.bind] at hHeap
        | some tx =>
            simp only [hL, bind, Except.bind, Spec.Check.requireThat] at hHeap
            split at hHeap
            · next hMH =>
                obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                exact hKPhys.trans (mayHeap_physOfImpure hMH)
            · cases hHeap
      obtain ⟨fP, _, hChkP, hRestChk⟩ := checkInstructions_append_inv hChk
      rw [checkInstructions_cons] at hChkP
      obtain ⟨_, _, hP1⟩ := bind_success hChkP
      obtain ⟨_, hP2, _⟩ := bind_success hP1
      rw [checkInstructions_cons] at hP2
      obtain ⟨_, _, hP3⟩ := bind_success hP2
      obtain ⟨_, hP4, _⟩ := bind_success hP3
      rw [checkInstructions_cons] at hP4
      obtain ⟨_, hCallChk, _⟩ := bind_success hP4
      have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
      have hRestFlow := ih (sizeOf cont) (by simp +arith) cont rfl
        hProg hGProg hArch hLoc hNoCands hRes hVars hTokens hJoins
        hInsC hUpdC hUpdM hInsJpM hHygC
        (joinFresh_of_subcode hFresh (by intro x hx; simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hx))
        hContSpec hRestC hRestChk hApps.right
      have hGetX : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
        rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
      have hGetY : StrictFlow raw fn ls [.i32] [.localGet y] [.i32, abiKind ky] :=
        StrictFlow.push_flat (pre := [.i32]) (by simp [physSig?, hLoc ▸ hFY])
      refine hGetX.append (hGetY.append (.flat (pre := []) (ins := [.i32, abiKind ky]) (outs := [])
        (inst := .call (.runtime (.scalarSet w o ky))) ?_ hRestFlow))
      simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]
  | setTag x tag cont =>
      simp only [collectLocalKindInsertions] at hInsC
      simp only [collectEffectiveLocalKindUpdates] at hUpdC
      simp only [Fir.LeanIR.ImpureHygiene.codeBinders] at hHygC
      obtain ⟨kx, rc, hFX, hRestC, rfl⟩ := compileCode_setTag_inv' hComp
      simp only [Spec.Check.code] at hSpec
      obtain ⟨_, hHeap, hSpec1⟩ := bind_success hSpec
      obtain ⟨_, _, hContSpec⟩ := bind_success hSpec1
      have hKx32 : abiKind kx = .i32 := by
        simp only [Spec.Check.Context.heap, Spec.Check.Context.get] at hHeap
        cases hL : g.vars.lookup x with
        | none => simp [hL, bind, Except.bind] at hHeap
        | some tx =>
            simp only [hL, bind, Except.bind, Spec.Check.requireThat] at hHeap
            split at hHeap
            · next hMH =>
                obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                exact hKPhys.trans (mayHeap_physOfImpure hMH)
            · cases hHeap
      obtain ⟨fP, _, hChkP, hRestChk⟩ := checkInstructions_append_inv hChk
      rw [checkInstructions_cons] at hChkP
      obtain ⟨_, _, hP1⟩ := bind_success hChkP
      obtain ⟨_, hP2, _⟩ := bind_success hP1
      rw [checkInstructions_cons] at hP2
      obtain ⟨_, hCallChk, _⟩ := bind_success hP2
      have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
      have hRestFlow := ih (sizeOf cont) (by simp +arith) cont rfl
        hProg hGProg hArch hLoc hNoCands hRes hVars hTokens hJoins
        hInsC hUpdC hUpdM hInsJpM hHygC
        (joinFresh_of_subcode hFresh (by intro x hx; simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hx))
        hContSpec hRestC hRestChk hApps.right
      have hGetX : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
        rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
      refine hGetX.append (.flat (pre := []) (ins := [.i32]) (outs := [])
        (inst := .call (.runtime (.setTag tag))) ?_ hRestFlow)
      simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]
  | del x cont =>
      simp only [collectLocalKindInsertions] at hInsC
      simp only [collectEffectiveLocalKindUpdates] at hUpdC
      simp only [Fir.LeanIR.ImpureHygiene.codeBinders] at hHygC
      obtain ⟨kx, rc, hFX, hRestC, rfl⟩ := compileCode_del_inv' hComp
      simp only [Spec.Check.code] at hSpec
      obtain ⟨tx, hGet, hSpec1⟩ := bind_success hSpec
      obtain ⟨_, hReq, hContSpec⟩ := bind_success hSpec1
      have hKx32 : abiKind kx = .i32 := by
        cases hL : g.vars.lookup x with
        | none => simp [Spec.Check.Context.get, hL] at hGet
        | some tx' =>
            simp only [Spec.Check.Context.get, hL, Except.ok.injEq] at hGet
            subst tx
            simp only [Spec.Check.requireThat] at hReq
            split at hReq
            · next hOF =>
                obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx' hL
                have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                exact hKPhys.trans (isObjectField_physOfImpure hOF)
            · cases hReq
      obtain ⟨fP, _, hChkP, hRestChk⟩ := checkInstructions_append_inv hChk
      rw [checkInstructions_cons] at hChkP
      obtain ⟨_, _, hP1⟩ := bind_success hChkP
      obtain ⟨_, hP2, _⟩ := bind_success hP1
      rw [checkInstructions_cons] at hP2
      obtain ⟨_, hCallChk, _⟩ := bind_success hP2
      have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
      have hRestFlow := ih (sizeOf cont) (by simp +arith) cont rfl
        hProg hGProg hArch hLoc hNoCands hRes hVars hTokens hJoins
        hInsC hUpdC hUpdM hInsJpM hHygC
        (joinFresh_of_subcode hFresh (by intro x hx; simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hx))
        hContSpec hRestC hRestChk hApps.right
      have hGetX : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
        rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
      refine hGetX.append (.flat (pre := []) (ins := [.i32]) (outs := [])
        (inst := .call (.runtime .delete)) ?_ hRestFlow)
      simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]
  | inc x n chk pers cont =>
      simp only [collectLocalKindInsertions] at hInsC
      simp only [collectEffectiveLocalKindUpdates] at hUpdC
      simp only [Fir.LeanIR.ImpureHygiene.codeBinders] at hHygC
      simp only [Spec.Check.code] at hSpec
      obtain ⟨_, _, hSpec1⟩ := bind_success hSpec
      obtain ⟨tx, hGTx, hSpec2⟩ := bind_success hSpec1
      obtain ⟨_, hReq, hContSpec⟩ := bind_success hSpec2
      rcases compileCode_inc_inv' hComp with ⟨rfl, hRestC⟩ | ⟨rfl, kx, rc, hFX, hRestC, rfl⟩
      · exact ih (sizeOf cont) (by simp +arith) cont rfl
          hProg hGProg hArch hLoc hNoCands hRes hVars hTokens hJoins
          hInsC hUpdC hUpdM hInsJpM hHygC
          (joinFresh_of_subcode hFresh (by intro x hx; simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hx))
          hContSpec hRestC hChk hApps
      · have hKx32 : abiKind kx = .i32 := by
          simp only [Spec.Check.Context.get] at hGTx
          cases hL : g.vars.lookup x with
          | none => simp [hL] at hGTx
          | some tx' =>
              simp only [hL, Except.ok.injEq] at hGTx; subst tx'
              simp only [Spec.Check.requireThat] at hReq
              split at hReq
              · next hC =>
                  have hOF := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hC).1).2
                  obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                  have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                  exact hKPhys.trans (isObjectField_physOfImpure hOF)
              · cases hReq
        obtain ⟨fP, _, hChkP, hRestChk⟩ := checkInstructions_append_inv hChk
        rw [checkInstructions_cons] at hChkP
        obtain ⟨_, _, hP1⟩ := bind_success hChkP
        obtain ⟨_, hP2, _⟩ := bind_success hP1
        rw [checkInstructions_cons] at hP2
        obtain ⟨_, hCallChk, _⟩ := bind_success hP2
        have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
        have hRestFlow := ih (sizeOf cont) (by simp +arith) cont rfl
          hProg hGProg hArch hLoc hNoCands hRes hVars hTokens hJoins
          hInsC hUpdC hUpdM hInsJpM hHygC
          (joinFresh_of_subcode hFresh (by intro x hx; simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hx))
          hContSpec hRestC hRestChk hApps.tail.tail
        have hGetX : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
          rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
        refine hGetX.append (.flat (pre := []) (ins := [.i32]) (outs := [])
          (inst := .call (.runtime (.inc n chk))) ?_ hRestFlow)
        simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]
  | dec x n chk pers cnt cont =>
      simp only [collectLocalKindInsertions] at hInsC
      simp only [collectEffectiveLocalKindUpdates] at hUpdC
      simp only [Fir.LeanIR.ImpureHygiene.codeBinders] at hHygC
      simp only [Spec.Check.code] at hSpec
      obtain ⟨_, _, hSpec1⟩ := bind_success hSpec
      obtain ⟨tx, hGTx, hSpec2⟩ := bind_success hSpec1
      obtain ⟨_, hReq, hSpec3⟩ := bind_success hSpec2
      have hContSpec : Spec.Check.code g cont = .ok () := by
        cases cnt with
        | none => exact hSpec3
        | some m =>
            obtain ⟨_, _, hCont⟩ := bind_success hSpec3
            exact hCont
      rcases compileCode_dec_inv' hComp with ⟨rfl, hRestC⟩ | ⟨rfl, kx, rc, hFX, hRestC, rfl⟩
      · exact ih (sizeOf cont) (by simp +arith) cont rfl
          hProg hGProg hArch hLoc hNoCands hRes hVars hTokens hJoins
          hInsC hUpdC hUpdM hInsJpM hHygC
          (joinFresh_of_subcode hFresh (by intro x hx; simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hx))
          hContSpec hRestC hChk hApps
      · have hKx32 : abiKind kx = .i32 := by
          simp only [Spec.Check.Context.get] at hGTx
          cases hL : g.vars.lookup x with
          | none => simp [hL] at hGTx
          | some tx' =>
              simp only [hL, Except.ok.injEq] at hGTx; subst tx'
              simp only [Spec.Check.requireThat] at hReq
              split at hReq
              · next hC =>
                  have hOF := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hC).1).2
                  obtain ⟨kx', hKX', hKPhys⟩ := hVars x tx hL
                  have hEq := Option.some.inj (hFX.symm.trans hKX'); subst hEq
                  exact hKPhys.trans (isObjectField_physOfImpure hOF)
              · cases hReq
        obtain ⟨fP, _, hChkP, hRestChk⟩ := checkInstructions_append_inv hChk
        rw [checkInstructions_cons] at hChkP
        obtain ⟨_, _, hP1⟩ := bind_success hChkP
        obtain ⟨_, hP2, _⟩ := bind_success hP1
        rw [checkInstructions_cons] at hP2
        obtain ⟨_, hCallChk, _⟩ := bind_success hP2
        have hSig := checkInstruction_runtime_callSignature? hVal hCallChk
        have hRestFlow := ih (sizeOf cont) (by simp +arith) cont rfl
          hProg hGProg hArch hLoc hNoCands hRes hVars hTokens hJoins
          hInsC hUpdC hUpdM hInsJpM hHygC
          (joinFresh_of_subcode hFresh (by intro x hx; simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hx))
          hContSpec hRestC hRestChk hApps.tail.tail
        have hGetX : StrictFlow raw fn ls [] [.localGet x] [.i32] := by
          rw [← hKx32]; exact StrictFlow.push_flat (pre := []) (by simp [physSig?, hLoc ▸ hFX])
        refine hGetX.append (.flat (pre := []) (ins := [.i32]) (outs := [])
          (inst := .call (.runtime (.dec n chk cnt))) ?_ hRestFlow)
        simp [physSig?, hSig, RuntimeOp.signature, abiKind, FirTalos.valueType, AbiKind.valueType]

end FirTalos.HostedValidate

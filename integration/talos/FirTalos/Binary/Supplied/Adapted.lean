module

public import FirTalos.Binary.Supplied.Atomic
public import FirTalos.Binary.Supplied.Checks
import all Fir.Wasm.Validate

/-! Adapted programs are stack-height typed. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.HostedRuntimeLaws

open private validateFunctionWithIndex from Fir.Wasm.Validate
open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)

local macro "prove_unary_effect" : tactic => `(tactic| (
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; try dsimp only at h
      cases hv : l.values with
      | nil => rw [hv] at h; cases h
      | cons v vs =>
          rw [hv] at h; try dsimp only at h
          cases v
          all_goals (
            try dsimp only at h
            repeat' split at h
            all_goals cases h
            all_goals (simp; try omega))))

local macro "prove_binary_effect" : tactic => `(tactic| (
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; try dsimp only at h
      cases hv : l.values with
      | nil => rw [hv] at h; cases h
      | cons v1 rest =>
          rw [hv] at h; try dsimp only at h
          cases rest with
          | nil => cases v1 <;> cases h
          | cons v2 vs =>
              cases v1 <;> cases v2
              all_goals (
                try dsimp only at h
                repeat' split at h
                all_goals cases h
                all_goals (simp; try omega))))

local macro "prove_store_effect" : tactic => `(tactic| (
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; try dsimp only at h
      cases hv : l.values with
      | nil => rw [hv] at h; cases h
      | cons v1 rest =>
          rw [hv] at h; try dsimp only at h
          cases rest with
          | nil => cases v1 <;> cases h
          | cons v2 vs =>
              cases v1 <;> cases v2
              all_goals (
                try dsimp only at h
                repeat' split at h
                all_goals cases h
                all_goals (simp; try omega))))

private theorem instruction_call_ok {source : Fir.Wasm.Module} {target : AdaptedModule}
    {fn : Fir.Wasm.Function} {ctx : CheckContext} {aLabels : LabelContext}
    {bLabels : List Bool} {stack : OperandStack} {callTarget : CallTarget}
    {flow : Flow} {inst : Wasm.Instruction}
    (hVal : Fir.Wasm.validateModule source = .ok ())
    (hFns : source.functions.toList.mapM (FirTalos.function source) = .ok target.wasmModule.funcs)
    (hImps : target.wasmModule.imports = source.imports.toList.map FirTalos.importDecl)
    (hCtxIdx : ctx.index? = some source.checkIndex)
    (hCheck : checkInstruction ctx (some stack) (.call callTarget) = .ok flow)
    (hInst : FirTalos.instruction source fn aLabels (.call callTarget) = .ok inst) :
    InstOk target.wasmModule fn.results.size bLabels (some stack.length) inst
      (flow.fallthrough.map List.length) := by
  unfold checkInstruction at hCheck
  cases hSig : ctx.callSignature? callTarget with
  | none => rw [hSig] at hCheck; cases hCheck
  | some sig =>
      rw [hSig] at hCheck
      simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
        Functor.map, Except.map] at hCheck
      cases hPop : popKinds ctx.function.name stack sig.params.toList with
      | error e => rw [hPop] at hCheck; cases hCheck
      | ok rem =>
          rw [hPop] at hCheck
          simp only [pure, Except.pure, Except.ok.injEq] at hCheck
          subst flow
          obtain ⟨hParamsLe, hRemLen⟩ := popKinds_len hPop
          simp only [Array.length_toList] at hParamsLe hRemLen
          have hModSig : source.callSignature? callTarget = some sig := by
            unfold CheckContext.callSignature? at hSig
            rw [hCtxIdx] at hSig
            simpa [FirTalos.TailCallRefinement.checkIndex_callSignature?_eq] using hSig
          unfold FirTalos.instruction at hInst
          cases hCallIdx : callIndex? source callTarget with
          | none => rw [hCallIdx] at hInst; cases hInst
          | some id =>
              rw [hCallIdx] at hInst
              simp only [pure, Except.pure, Except.ok.injEq] at hInst
              subst inst
              have hOutLen : (some (rem ++ sig.results.toList)).map List.length =
                  some (stack.length - sig.params.size + sig.results.size) := by
                simp [hRemLen]
              rw [hOutLen]
              rcases FirTalos.TailCallRefinement.callIndex_signature_of_validateModule hVal hCallIdx hModSig with
                ⟨hLt, hImpSig⟩ | ⟨fnIdx, gSym, rfl, hFnAt, hFnSig⟩
              · have hWasmImp : target.wasmModule.imports[id]? =
                    some (FirTalos.importDecl (source.imports[id]'hLt)) := by
                  rw [hImps, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hLt]
                  rfl
                have hPLen : (FirTalos.importDecl (source.imports[id]'hLt)).params.length =
                    sig.params.size := by
                  simp [FirTalos.importDecl, hImpSig]
                have hRLen : (FirTalos.importDecl (source.imports[id]'hLt)).results.length =
                    sig.results.size := by
                  simp [FirTalos.importDecl, hImpSig]
                rw [← hPLen, ← hRLen]
                exact .callImport hWasmImp (by omega)
              · have hImpLen : target.wasmModule.imports.length = source.imports.size := by
                  rw [hImps]; simp
                have hNotImp : target.wasmModule.imports[source.imports.size + fnIdx]? = none :=
                  List.getElem?_eq_none (by omega)
                have hListAt : source.functions.toList[fnIdx]? = some gSym := by
                  rw [Array.getElem?_toList]; exact hFnAt
                obtain ⟨gWasm, hWasmAt, hAdapted⟩ := mapM_getElem?_eq_some hFns hListAt
                obtain ⟨hP, _, hR⟩ := FirTalos.Correctness.function_preserves_signature hAdapted
                have hPLen : gWasm.numParams = sig.params.size := by
                  simp [Wasm.Function.numParams, hP, ← hFnSig, Fir.Wasm.Function.signature]
                have hRLen : gWasm.results.length = sig.results.size := by
                  simp [hR, ← hFnSig, Fir.Wasm.Function.signature]
                have hSub : source.imports.size + fnIdx - target.wasmModule.imports.length = fnIdx := by
                  omega
                rw [← hPLen, ← hRLen]
                exact .callFunc hNotImp (by rw [hSub]; exact hWasmAt) (by omega)

set_option maxHeartbeats 2400000 in
mutual

private theorem instruction_progOk
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {fn : Fir.Wasm.Function} {ctx : CheckContext}
    (hVal : Fir.Wasm.validateModule source = .ok ())
    (hFns : source.functions.toList.mapM (FirTalos.function source) = .ok target.wasmModule.funcs)
    (hImps : target.wasmModule.imports = source.imports.toList.map FirTalos.importDecl)
    (hCtxMod : ctx.module = source)
    (hCtxFn : ctx.function = fn)
    (hCtxIdx : ctx.index? = some source.checkIndex)
    (aLabels : LabelContext) (bLabels : List Bool)
    (stack? : Option OperandStack) (symInst : Fir.Wasm.Instruction)
    (flow : Flow) (inst : Wasm.Instruction)
    (hCheck : checkInstruction ctx stack? symInst = .ok flow)
    (hInst : FirTalos.instruction source fn aLabels symInst = .ok inst)
    (hBr : BranchesOk aLabels bLabels flow.branches) :
    InstOk target.wasmModule fn.results.size bLabels (stack?.map List.length) inst
      (flow.fallthrough.map List.length) := by
  cases stack? with
  | none =>
      have hNone := checkInstruction_fallthrough_none_of_unreachable ctx symInst flow hCheck
      simp only [Option.map_none, hNone]
      exact .unreachableCode
  | some stack =>
      simp only [Option.map_some]
      cases symInst with
      | i32Const kind v =>
          unfold checkInstruction at hCheck
          split at hCheck
          · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_const v)
          · cases hCheck
      | i64Const kind v =>
          unfold checkInstruction at hCheck
          split at hCheck
          · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_constI64 v)
          · cases hCheck
      | f32Const v =>
          simp only [checkInstruction, pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_f32Const v)
      | f64Const v =>
          simp only [checkInstruction, pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_f64Const v)
      | localGet x =>
          unfold checkInstruction at hCheck
          split at hCheck
          · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
            unfold FirTalos.instruction at hInst; dsimp only at hInst
            cases hIdx : findFVar? (fn.params.toList ++ fn.locals.toList) x with
            | none => rw [hIdx] at hInst; cases hInst
            | some idx =>
                rw [hIdx] at hInst; simp only [pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_localGet idx)
          · cases hCheck
      | localGetObject x =>
          unfold checkInstruction at hCheck
          split at hCheck
          · split at hCheck
            · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
              unfold FirTalos.instruction at hInst; dsimp only at hInst
              cases hIdx : findFVar? (fn.params.toList ++ fn.locals.toList) x with
              | none => rw [hIdx] at hInst; cases hInst
              | some idx =>
                  rw [hIdx] at hInst; simp only [pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                  simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_localGet idx)
            · cases hCheck
          · cases hCheck
      | localSet x =>
          unfold checkInstruction at hCheck
          split at hCheck
          · rename_i kind _
            simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
              Functor.map, Except.map] at hCheck
            cases hPop : popKinds ctx.function.name stack [kind] with
            | error _ => rw [hPop] at hCheck; cases hCheck
            | ok rem =>
                rw [hPop] at hCheck; simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
                obtain ⟨hLe, hLen⟩ := popKinds_len hPop
                unfold FirTalos.instruction at hInst; dsimp only at hInst
                cases hIdx : findFVar? (fn.params.toList ++ fn.locals.toList) x with
                | none => rw [hIdx] at hInst; cases hInst
                | some idx =>
                    rw [hIdx] at hInst; simp only [pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                    simpa [hLen] using InstOk.atomic hLe (atomic_pop1_localSet idx)
          · cases hCheck
      | globalGet idx kind =>
          unfold checkInstruction at hCheck
          split at hCheck
          · split at hCheck
            · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
              simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
              simpa using InstOk.atomic (Nat.zero_le _) (atomic_push1_globalGet idx)
            · cases hCheck
          · cases hCheck
      | globalSet idx kind =>
          unfold checkInstruction at hCheck
          split at hCheck
          · split at hCheck
            · simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
                Functor.map, Except.map] at hCheck
              cases hPop : popKinds ctx.function.name stack [kind] with
              | error _ => rw [hPop] at hCheck; cases hCheck
              | ok rem =>
                  rw [hPop] at hCheck; simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
                  obtain ⟨hLe, hLen⟩ := popKinds_len hPop
                  simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                  simpa [hLen] using InstOk.atomic hLe (atomic_pop1_globalSet idx)
            · cases hCheck
          · cases hCheck
      | call callTarget =>
          exact instruction_call_ok hVal hFns hImps hCtxIdx hCheck hInst
      | i32Eq =>
          unfold checkInstruction at hCheck
          simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
            Functor.map, Except.map] at hCheck
          by_cases hLt : stack.length < 2
          · simp only [hLt, ↓reduceIte] at hCheck; cases hCheck
          · simp only [hLt, ↓reduceIte] at hCheck
            cases h0 : (stack.drop (stack.length - 2))[0]? with
            | none => rw [h0] at hCheck; cases hCheck
            | some l0 =>
                rw [h0] at hCheck; dsimp only at hCheck
                cases h1 : (stack.drop (stack.length - 2))[1]? with
                | none => rw [h1] at hCheck; cases hCheck
                | some r0 =>
                    rw [h1] at hCheck; dsimp only at hCheck
                    by_cases hCond :
                        ((l0.valueType == Fir.Wasm.ValueType.i32 &&
                          r0.valueType == Fir.Wasm.ValueType.i32 &&
                          l0.refines r0 && r0.refines l0) = true)
                    · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCheck
                      subst flow
                      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst
                      subst inst
                      have hEff : AtomicStackEffect .eq 2 1 := by prove_binary_effect
                      have hOutLen :
                          (some (stack.take (stack.length - 2) ++ [AbiKind.uint32])).map List.length =
                          some (stack.length - 2 + 1) := by
                        simp only [Option.map_some, Option.some.injEq, List.length_append,
                          List.length_take, List.length_singleton]
                        omega
                      rw [hOutLen]
                      exact InstOk.atomic (by omega) hEff
                    · simp only [hCond] at hCheck; cases hCheck
      | memorySize =>
          unfold checkInstruction at hCheck
          split at hCheck
          · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            simpa using InstOk.atomic (Nat.zero_le _) atomic_push1_memorySize
          · cases hCheck
      | memoryGrow =>
          unfold checkInstruction at hCheck
          split at hCheck
          · simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
              Functor.map, Except.map] at hCheck
            cases hPop : popKinds ctx.function.name stack [.uint32] with
            | error _ => rw [hPop] at hCheck; cases hCheck
            | ok rem =>
                rw [hPop] at hCheck; simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
                obtain ⟨hLe, hLen⟩ := popKinds_len hPop
                simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                have hEff : AtomicStackEffect .memoryGrow 1 1 := by prove_unary_effect
                simpa [hLen] using InstOk.atomic hLe hEff
          · cases hCheck
      | i32Eqz | i32Clz | i32Ctz | i32Popcnt
      | i64Eqz | i64Clz | i64Ctz | i64Popcnt
      | f32Abs | f32Neg | f32Ceil | f32Floor | f32Trunc | f32Nearest | f32Sqrt
      | f64Abs | f64Neg | f64Ceil | f64Floor | f64Trunc | f64Nearest | f64Sqrt
      | f32ConvertI32S | f32ConvertI32U | f32ConvertI64S | f32ConvertI64U
      | f64ConvertI32S | f64ConvertI32U | f64ConvertI64S | f64ConvertI64U
      | f32DemoteF64 | f64PromoteF32 =>
          simp only [checkInstruction] at hCheck
          obtain ⟨hLe, hOut⟩ := checkUnaryPhysical_ok hCheck
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          rw [hOut]
          refine InstOk.atomic hLe ?_
          prove_unary_effect
      | i32WrapI64 _ | i64ExtendI32S _ | i64ExtendI32U _
      | i32Extend8S _ | i32Extend16S _ | i64Extend8S _ | i64Extend16S _ | i64Extend32S _
      | i32TruncF32S _ | i32TruncF32U _ | i32TruncSatF32S _ | i32TruncSatF32U _
      | i32TruncF64S _ | i32TruncF64U _ | i32TruncSatF64S _ | i32TruncSatF64U _
      | i64TruncF32S _ | i64TruncF32U _ | i64TruncSatF32S _ | i64TruncSatF32U _
      | i64TruncF64S _ | i64TruncF64U _ | i64TruncSatF64S _ | i64TruncSatF64U _ =>
          unfold checkInstruction at hCheck
          split at hCheck
          · obtain ⟨hLe, hOut⟩ := checkUnaryPhysical_ok hCheck
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            rw [hOut]
            refine InstOk.atomic hLe ?_
            prove_unary_effect
          · cases hCheck
      | i32ReinterpretF32 _ | i64ReinterpretF64 _ | f32ReinterpretI32 _ | f64ReinterpretI64 _ =>
          unfold checkInstruction at hCheck
          split at hCheck
          · obtain ⟨hLe, hOut⟩ := checkReinterpret_ok hCheck
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            rw [hOut]
            refine InstOk.atomic hLe ?_
            prove_unary_effect
          · cases hCheck
      | f32Load _ | f64Load _ =>
          simp only [checkInstruction] at hCheck
          obtain ⟨hLe, hOut⟩ := checkLoadPhysical_ok hCheck
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          rw [hOut]
          refine InstOk.atomic hLe ?_
          prove_unary_effect
      | i32Load _ _ | i32Load8S _ _ | i32Load8U _ _ | i32Load16S _ _ | i32Load16U _ _
      | i64Load _ _ | i64Load8S _ _ | i64Load8U _ _ | i64Load16S _ _ | i64Load16U _ _
      | i64Load32S _ _ | i64Load32U _ _ =>
          unfold checkInstruction at hCheck
          split at hCheck
          · obtain ⟨hLe, hOut⟩ := checkLoadPhysical_ok hCheck
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            rw [hOut]
            refine InstOk.atomic hLe ?_
            prove_unary_effect
          · cases hCheck
      | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
      | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU
      | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU | i32Rotl | i32Rotr
      | i64Eq | i64Ne | i64LtS | i64LtU | i64GtS | i64GtU | i64LeS | i64LeU | i64GeS | i64GeU
      | i64Add | i64Sub | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU
      | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU | i64Rotl | i64Rotr
      | f32Eq | f32Ne | f32Lt | f32Gt | f32Le | f32Ge
      | f32Add | f32Sub | f32Mul | f32Div | f32Min | f32Max | f32Copysign
      | f64Eq | f64Ne | f64Lt | f64Gt | f64Le | f64Ge
      | f64Add | f64Sub | f64Mul | f64Div | f64Min | f64Max | f64Copysign =>
          simp only [checkInstruction] at hCheck
          obtain ⟨hLe, hOut⟩ := checkBinaryPhysical_ok hCheck
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          rw [hOut]
          refine InstOk.atomic hLe ?_
          prove_binary_effect
      | f32Store _ | f64Store _ =>
          simp only [checkInstruction] at hCheck
          obtain ⟨hLe, hOut⟩ := checkStorePhysical_ok hCheck
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          rw [hOut]
          refine InstOk.atomic hLe ?_
          prove_store_effect
      | i32Store8 _ _ | i32Store16 _ _ | i32Store _ _
      | i64Store8 _ _ | i64Store16 _ _ | i64Store32 _ _ | i64Store _ _ =>
          unfold checkInstruction at hCheck
          split at hCheck
          · obtain ⟨hLe, hOut⟩ := checkStorePhysical_ok hCheck
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            rw [hOut]
            refine InstOk.atomic hLe ?_
            prove_store_effect
          · cases hCheck
      | block label body =>
          unfold checkInstruction at hCheck
          simp only [Bind.bind, Except.bind] at hCheck
          cases hBodyCheck : checkInstructions
              { ctx with labels := { fvarId := label, stack? := some stack } :: ctx.labels }
              (some stack) body with
          | error e => rw [hBodyCheck] at hCheck; cases hCheck
          | ok innerFlow =>
              rw [hBodyCheck] at hCheck; dsimp only at hCheck
              unfold FirTalos.instruction at hInst
              simp only [Bind.bind, Except.bind] at hInst
              cases hBodyInst : FirTalos.instructions source fn (some label :: aLabels) body with
              | error e => rw [hBodyInst] at hInst; cases hInst
              | ok bodyProg =>
                  rw [hBodyInst] at hInst
                  simp only [pure, Except.pure, Except.ok.injEq] at hInst
                  subst inst
                  let caught := innerFlow.branches.any (·.name == label.name)
                  have hNormal : ∃ normal : Bool,
                      (normal = true ↔ innerFlow.fallthrough.isSome = true) ∧
                      flow = {
                        fallthrough := if normal || caught then some stack else none
                        branches := innerFlow.branches.filter (·.name != label.name) } := by
                    cases hFall : innerFlow.fallthrough with
                    | none =>
                        simp only [hFall, pure, Except.pure, Except.ok.injEq] at hCheck
                        exact ⟨false, by simp, hCheck.symm⟩
                    | some actual =>
                        simp only [hFall] at hCheck
                        split at hCheck
                        · simp only [pure, Except.pure, Except.ok.injEq] at hCheck
                          exact ⟨true, by simp, hCheck.symm⟩
                        · simp [throw, throwThe, MonadExceptOf.throw] at hCheck
                  obtain ⟨normal, hNormIff, rfl⟩ := hNormal
                  have hInnerBr : BranchesOk (some label :: aLabels) (caught :: bLabels) innerFlow.branches := by
                    intro lbl hMem
                    by_cases hSame : (label.name == lbl.name) = true
                    · refine ⟨0, by simp [findLabel?, hSame], ?_⟩
                      have hCaught : caught = true := by
                        refine List.any_eq_true.mpr ⟨lbl, hMem, ?_⟩
                        have hEq : label.name = lbl.name := beq_iff_eq.mp hSame
                        simp [hEq]
                      simp [hCaught]
                    · have hNe : (lbl.name != label.name) = true := by
                        simp only [bne_iff_ne]
                        intro hEq
                        apply hSame
                        simp [hEq]
                      obtain ⟨d, hFind, hFlag⟩ := hBr lbl (List.mem_filter.mpr ⟨hMem, hNe⟩)
                      refine ⟨d + 1, by simp [findLabel?, hSame, hFind], by simpa using hFlag⟩
                  have hBodyOk := instructions_progOk
                    (ctx := { ctx with labels := { fvarId := label, stack? := some stack } :: ctx.labels })
                    hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                    (some label :: aLabels) (caught :: bLabels) (some stack) body innerFlow bodyProg
                    hBodyCheck hBodyInst hInnerBr
                  refine .block (canBreak := caught) (by simpa using hBodyOk) (fun hReach => ?_)
                  rcases hReach with hC | hF
                  · simp [hC]
                  · have hF' : innerFlow.fallthrough.isSome = true := by
                      cases hFall : innerFlow.fallthrough <;> simp [hFall] at hF ⊢
                    have hN : normal = true := hNormIff.mpr hF'
                    simp [hN]
      | loop label body =>
          unfold checkInstruction at hCheck
          simp only [Bind.bind, Except.bind] at hCheck
          cases hBodyCheck : checkInstructions
              { ctx with labels := { fvarId := label, stack? := some stack } :: ctx.labels }
              (some stack) body with
          | error e => rw [hBodyCheck] at hCheck; cases hCheck
          | ok innerFlow =>
              rw [hBodyCheck] at hCheck; dsimp only at hCheck
              unfold FirTalos.instruction at hInst
              simp only [Bind.bind, Except.bind] at hInst
              cases hBodyInst : FirTalos.instructions source fn (some label :: aLabels) body with
              | error e => rw [hBodyInst] at hInst; cases hInst
              | ok bodyProg =>
                  rw [hBodyInst] at hInst
                  simp only [pure, Except.pure, Except.ok.injEq] at hInst
                  subst inst
                  have hNormal : ∃ normal : Bool,
                      (normal = true ↔ innerFlow.fallthrough.isSome = true) ∧
                      flow = {
                        fallthrough := if normal then some stack else none
                        branches := innerFlow.branches.filter (·.name != label.name) } := by
                    cases hFall : innerFlow.fallthrough with
                    | none =>
                        simp only [hFall, pure, Except.pure, Except.ok.injEq] at hCheck
                        exact ⟨false, by simp, hCheck.symm⟩
                    | some actual =>
                        simp only [hFall] at hCheck
                        split at hCheck
                        · simp only [pure, Except.pure, Except.ok.injEq] at hCheck
                          exact ⟨true, by simp, hCheck.symm⟩
                        · simp [throw, throwThe, MonadExceptOf.throw] at hCheck
                  obtain ⟨normal, hNormIff, rfl⟩ := hNormal
                  have hInnerBr : BranchesOk (some label :: aLabels) (true :: bLabels) innerFlow.branches := by
                    intro lbl hMem
                    by_cases hSame : (label.name == lbl.name) = true
                    · exact ⟨0, by simp [findLabel?, hSame], rfl⟩
                    · have hNe : (lbl.name != label.name) = true := by
                        simp only [bne_iff_ne]
                        intro hEq; apply hSame; simp [hEq]
                      obtain ⟨d, hFind, hFlag⟩ := hBr lbl (List.mem_filter.mpr ⟨hMem, hNe⟩)
                      exact ⟨d + 1, by simp [findLabel?, hSame, hFind], by simpa using hFlag⟩
                  have hBodyOk := instructions_progOk
                    (ctx := { ctx with labels := { fvarId := label, stack? := some stack } :: ctx.labels })
                    hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                    (some label :: aLabels) (true :: bLabels) (some stack) body innerFlow bodyProg
                    hBodyCheck hBodyInst hInnerBr
                  refine .loop (by simpa using hBodyOk) (fun hF => ?_)
                  have hF' : innerFlow.fallthrough.isSome = true := by
                    cases hFall : innerFlow.fallthrough <;> simp [hFall] at hF ⊢
                  have hN : normal = true := hNormIff.mpr hF'
                  simp [hN]
      | ifElse thenBody elseBody =>
          unfold checkInstruction at hCheck
          simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind,
            Functor.map, Except.map] at hCheck
          cases hPop : popKinds ctx.function.name stack [.uint32] with
          | error e => rw [hPop] at hCheck; cases hCheck
          | ok rem =>
              rw [hPop] at hCheck; dsimp only at hCheck
              obtain ⟨hLe, hRemLen⟩ := popKinds_len hPop
              simp only [List.length_singleton] at hLe hRemLen
              cases hThenCheck : checkInstructions ctx (some rem) thenBody with
              | error e => rw [hThenCheck] at hCheck; cases hCheck
              | ok thenFlow =>
                  rw [hThenCheck] at hCheck; dsimp only at hCheck
                  cases hElseCheck : checkInstructions ctx (some rem) elseBody with
                  | error e => rw [hElseCheck] at hCheck; cases hCheck
                  | ok elseFlow =>
                      rw [hElseCheck] at hCheck; dsimp only at hCheck
                      cases hMerge : mergeFallthrough ctx.function.name
                          thenFlow.fallthrough elseFlow.fallthrough with
                      | error e => rw [hMerge] at hCheck; cases hCheck
                      | ok merged =>
                          rw [hMerge] at hCheck; dsimp only at hCheck
                          have hFlowEq : flow = {
                              fallthrough := merged
                              branches := thenFlow.branches ++ elseFlow.branches } ∧
                              (∀ actual, merged = some actual → actual.length = rem.length) := by
                            cases merged with
                            | none =>
                                simp only [pure, Except.pure, Except.ok.injEq] at hCheck
                                exact ⟨hCheck.symm, fun _ h => by cases h⟩
                            | some actual =>
                                dsimp only at hCheck
                                by_cases hEquiv : stackEquivalent actual rem = true
                                · simp only [hEquiv, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCheck
                                  exact ⟨hCheck.symm, fun a hA => by
                                    cases hA
                                    exact stackEquivalent_len hEquiv⟩
                                · simp only [hEquiv] at hCheck; cases hCheck
                          obtain ⟨rfl, hMergedLen⟩ := hFlowEq
                          unfold FirTalos.instruction at hInst
                          simp only [Bind.bind, Except.bind] at hInst
                          cases hThenInst : FirTalos.instructions source fn (none :: aLabels) thenBody with
                          | error e => rw [hThenInst] at hInst; cases hInst
                          | ok thenProg =>
                              rw [hThenInst] at hInst; dsimp only at hInst
                              cases hElseInst : FirTalos.instructions source fn (none :: aLabels) elseBody with
                              | error e => rw [hElseInst] at hInst; cases hInst
                              | ok elseProg =>
                                  rw [hElseInst] at hInst
                                  simp only [pure, Except.pure, Except.ok.injEq] at hInst
                                  subst inst
                                  have hThenBr : BranchesOk (none :: aLabels) (false :: bLabels) thenFlow.branches := by
                                    intro lbl hMem
                                    obtain ⟨d, hFind, hFlag⟩ := hBr lbl (List.mem_append_left _ hMem)
                                    exact ⟨d + 1, by simp [findLabel?, hFind], by simpa using hFlag⟩
                                  have hElseBr : BranchesOk (none :: aLabels) (false :: bLabels) elseFlow.branches := by
                                    intro lbl hMem
                                    obtain ⟨d, hFind, hFlag⟩ := hBr lbl (List.mem_append_right _ hMem)
                                    exact ⟨d + 1, by simp [findLabel?, hFind], by simpa using hFlag⟩
                                  have hThenOk := instructions_progOk hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                                    (none :: aLabels) (false :: bLabels) (some rem) thenBody thenFlow thenProg
                                    hThenCheck hThenInst hThenBr
                                  have hElseOk := instructions_progOk hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                                    (none :: aLabels) (false :: bLabels) (some rem) elseBody elseFlow elseProg
                                    hElseCheck hElseInst hElseBr
                                  refine .iff hLe (by simpa [hRemLen] using hThenOk)
                                    (by simpa [hRemLen] using hElseOk) (fun hReach => ?_)
                                  have hMergedSome : ∃ actual, merged = some actual := by
                                    unfold mergeFallthrough at hMerge
                                    rcases hReach with hT | hE
                                    · cases hTF : thenFlow.fallthrough with
                                      | none => simp [hTF] at hT
                                      | some ts =>
                                          cases hEF : elseFlow.fallthrough with
                                          | none =>
                                              simp [hTF, hEF, pure, Except.pure] at hMerge
                                              exact ⟨ts, hMerge.symm⟩
                                          | some es =>
                                              simp only [hTF, hEF] at hMerge
                                              split at hMerge
                                              · simp only [pure, Except.pure, Except.ok.injEq] at hMerge
                                                exact ⟨ts, hMerge.symm⟩
                                              · cases hMerge
                                    · cases hEF : elseFlow.fallthrough with
                                      | none => simp [hEF] at hE
                                      | some es =>
                                          cases hTF : thenFlow.fallthrough with
                                          | none =>
                                              simp [hTF, hEF, pure, Except.pure] at hMerge
                                              exact ⟨es, hMerge.symm⟩
                                          | some ts =>
                                              simp only [hTF, hEF] at hMerge
                                              split at hMerge
                                              · simp only [pure, Except.pure, Except.ok.injEq] at hMerge
                                                exact ⟨ts, hMerge.symm⟩
                                              · cases hMerge
                                  obtain ⟨actual, hAct⟩ := hMergedSome
                                  simp [hAct, hMergedLen actual hAct, hRemLen]
      | br label =>
          unfold checkInstruction at hCheck
          cases hLbl : ctx.findLabel? label with
          | none => rw [hLbl] at hCheck; cases hCheck
          | some targetLbl =>
              rw [hLbl] at hCheck; dsimp only at hCheck
              cases hTS : targetLbl.stack? with
              | none => simp only [hTS] at hCheck; cases hCheck
              | some expected =>
                  simp only [hTS] at hCheck
                  split at hCheck
                  · simp only [pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
                    unfold FirTalos.instruction at hInst
                    cases hFind : findLabel? aLabels label with
                    | none => rw [hFind] at hInst; cases hInst
                    | some d =>
                        rw [hFind] at hInst; simp only [pure, Except.pure, Except.ok.injEq] at hInst; subst inst
                        obtain ⟨d', hFind', hFlag⟩ := hBr label (by simp)
                        rw [hFind] at hFind'; cases hFind'
                        exact .br hFlag
                  · cases hCheck
      | ret =>
          unfold checkInstruction at hCheck
          dsimp only at hCheck
          by_cases hMatch : stackMatches stack ctx.function.results.toList = true
          · simp only [hMatch, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
            have hLen := stackMatches_len hMatch
            rw [hCtxFn] at hLen
            exact .ret (by simpa using hLen.symm)
          · simp only [hMatch] at hCheck; cases hCheck
      | unreachable =>
          simp only [checkInstruction, pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hInst; subst inst
          exact .neverFall neverFall_unreachable

private theorem instructions_progOk
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {fn : Fir.Wasm.Function} {ctx : CheckContext}
    (hVal : Fir.Wasm.validateModule source = .ok ())
    (hFns : source.functions.toList.mapM (FirTalos.function source) = .ok target.wasmModule.funcs)
    (hImps : target.wasmModule.imports = source.imports.toList.map FirTalos.importDecl)
    (hCtxMod : ctx.module = source)
    (hCtxFn : ctx.function = fn)
    (hCtxIdx : ctx.index? = some source.checkIndex)
    (aLabels : LabelContext) (bLabels : List Bool)
    (stack? : Option OperandStack) (symBody : List Fir.Wasm.Instruction)
    (flow : Flow) (prog : Wasm.Program)
    (hCheck : checkInstructions ctx stack? symBody = .ok flow)
    (hInsts : FirTalos.instructions source fn aLabels symBody = .ok prog)
    (hBr : BranchesOk aLabels bLabels flow.branches) :
    ProgOk target.wasmModule fn.results.size bLabels (stack?.map List.length) prog
      (flow.fallthrough.map List.length) := by
  cases symBody with
  | nil =>
      simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hCheck; subst flow
      simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hInsts; subst prog
      exact .nil
  | cons symInst rest =>
      rw [checkInstructions_cons] at hCheck
      simp only [Bind.bind, Except.bind] at hCheck
      cases hFirst : checkInstruction ctx stack? symInst with
      | error e => rw [hFirst] at hCheck; cases hCheck
      | ok f1 =>
          rw [hFirst] at hCheck; dsimp only at hCheck
          cases hTail : checkInstructions ctx f1.fallthrough rest with
          | error e => rw [hTail] at hCheck; cases hCheck
          | ok f2 =>
              rw [hTail] at hCheck; simp only [pure, Except.pure, Except.ok.injEq] at hCheck
              subst flow
              unfold FirTalos.instructions at hInsts
              simp only [Bind.bind, Except.bind] at hInsts
              cases hI1 : FirTalos.instruction source fn aLabels symInst with
              | error e => rw [hI1] at hInsts; cases hInsts
              | ok i1 =>
                  rw [hI1] at hInsts; dsimp only at hInsts
                  cases hI2 : FirTalos.instructions source fn aLabels rest with
                  | error e => rw [hI2] at hInsts; cases hInsts
                  | ok p2 =>
                      rw [hI2] at hInsts; simp only [pure, Except.pure, Except.ok.injEq] at hInsts
                      subst prog
                      have hBr1 : BranchesOk aLabels bLabels f1.branches :=
                        fun lbl hM => hBr lbl (List.mem_append_left _ hM)
                      have hBr2 : BranchesOk aLabels bLabels f2.branches :=
                        fun lbl hM => hBr lbl (List.mem_append_right _ hM)
                      exact .cons
                        (instruction_progOk hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                          aLabels bLabels stack? symInst f1 i1 hFirst hI1 hBr1)
                        (instructions_progOk hVal hFns hImps hCtxMod hCtxFn hCtxIdx
                          aLabels bLabels f1.fallthrough rest f2 p2 hTail hI2 hBr2)

end

private theorem validateFunction_extract {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (hFnVal : validateFunction source fn = .ok ()) :
    ∃ flow,
      checkInstructions (validationContext source.checkIndex source fn) (some []) fn.body = .ok flow ∧
      flow.branches = [] ∧
      ∀ actual, flow.fallthrough = some actual → actual.length = fn.results.size := by
  unfold validateFunction validateFunctionWithIndex at hFnVal
  dsimp only at hFnVal
  split at hFnVal
  · cases hFnVal
  · split at hFnVal
    · cases hFnVal
    · simp only [Bind.bind, Except.bind] at hFnVal
      cases hCheck : checkInstructions (validationContext source.checkIndex source fn) (some []) fn.body with
      | error e => rw [hCheck] at hFnVal; cases hFnVal
      | ok flow =>
          rw [hCheck] at hFnVal; dsimp only at hFnVal
          cases hBr : flow.branches with
          | cons _ _ =>
              simp only [hBr, List.head?_cons] at hFnVal
              cases hFnVal
          | nil =>
              simp only [hBr, List.head?_nil] at hFnVal
              refine ⟨flow, rfl, hBr, fun actual hFall => ?_⟩
              simp only [hFall] at hFnVal
              split at hFnVal
              · rename_i hMatch
                have hLen := stackMatches_len hMatch
                simpa using hLen
              · cases hFnVal

/-- Every function in an adapted module (`FirTalos.adapt source spell = .ok target`)
satisfies `FuncsOk target.wasmModule`. -/
theorem adapted_funcsOk {source : Fir.Wasm.Module} {spell : Name → String}
    {target : AdaptedModule} (hAdapt : FirTalos.adapt source spell = .ok target) :
    FuncsOk target.wasmModule := by
  obtain ⟨hVal, hFns, hImps⟩ := adapt_extract hAdapt
  intro wf hMem
  obtain ⟨fn, hSymMem, hFnAdapt⟩ := mapM_mem_exists hFns hMem
  have hFnVal := validateFunction_ok_of_validateModule source fn hVal hSymMem
  obtain ⟨flow, hCheck, hBranches, hRetEqn⟩ := validateFunction_extract hFnVal
  obtain ⟨_, _, hResEq⟩ := FirTalos.Correctness.function_preserves_signature hFnAdapt
  have hResLen : wf.results.length = fn.results.size := by simp [hResEq]
  unfold FirTalos.function at hFnAdapt
  simp only [Bind.bind, Except.bind] at hFnAdapt
  cases hBodyAdapt : FirTalos.instructions source fn [] fn.body with
  | error e => rw [hBodyAdapt] at hFnAdapt; cases hFnAdapt
  | ok bodyProg =>
      rw [hBodyAdapt] at hFnAdapt
      simp only [pure, Except.pure, Except.ok.injEq] at hFnAdapt
      have hBodyEq : wf.body = bodyProg ++ FirTalos.functionTerminal source fn := by
        rw [← hFnAdapt]
      have hProgOk := instructions_progOk hVal hFns hImps rfl rfl rfl [] [] (some [])
        fn.body flow bodyProg hCheck hBodyAdapt (by rw [hBranches]; intro _ h; cases h)
      dsimp only [validationContext] at hProgOk
      rw [hBodyEq, hResLen]
      cases hFall : flow.fallthrough with
      | none =>
          rw [hFall] at hProgOk
          refine ⟨none, hProgOk.append (.of_unreachable _), fun _ h => by cases h⟩
      | some actual =>
          have hTerm : FirTalos.functionTerminal source fn = [] :=
            FirTalos.TailCallRefinement.functionTerminal_eq_nil_of_fallthrough_some
              hFnVal hCheck (by simp [hFall])
          rw [hTerm, List.append_nil]
          rw [hFall] at hProgOk
          refine ⟨some actual.length, by simpa using hProgOk, fun h hEq => ?_⟩
          cases hEq
          exact (hRetEqn actual hFall).symm

end FirTalos.Linking

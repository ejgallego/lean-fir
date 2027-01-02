import FirTalos.Binary.JointNatAddSub.CallSite
import FirTalos.Binary.JointNatAddSub.Combinators

/-! The whole operation of `Nat.sub`, inline path and fallback. -/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatAddSub

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.HelperExports FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.NatDecision
open FirTalos.Resident.Reuse
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps
  prune_shape place)

open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyStepsPlanned applyPersistentPlan
  isTailCallStep requiresMaterializedBodies helperTailCalls callSiteRewritesForStep)
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)
open private natAddCallSiteBody natSubCallSiteBody boxImmediatePayload inlineAddLeftLocal
  inlineAddRightLocal inlineAddPayloadLocal inlineAddResultLocal inlineSubLeftLocal
  inlineSubRightLocal inlineSubResultLocal
  from Fir.Wasm.Emit.ResidentBigNumeric
open Fir.Wasm.Emit.ResidentBigNumeric (natAddCallSiteRewriteFor natSubCallSiteRewriteFor)
open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator
open Fir.Wasm.Emit.ResidentAllocator (reuseSearchBody oomWhenTrue validateCandidateBody bucketAddressBody)
open private array_to_two allLent_of_all_borrow findFVar_ne_of_ne
  from FirTalos.Binary.NatDecisionContract
open private findFVar_bounds findFVar_ge_of_not_mem_prefix
  from FirTalos.Binary.NonAllocatingCoreContract
open private target_of_external_slot from FirTalos.Binary.ExternalImport
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead

/-! ### 3c. Unified `Operation` for `Nat.sub` inline call-site + fallback -/

/-- **Complete `Linking.Operation` for `Nat.sub` over `tableHostIn` and arbitrary `Mode`!**
Covers both observing and bounded runs across:
- both-immediate fast path (`x < y → 1`, `y ≤ x → (uL - uR) + 1`, zero calls),
- heap operands (falls back to `natSubFunction`),
- immediate result, reuse, bump, AND marked OOM! -/
theorem operation_natSub_inline {V : Type} {m n : Wasm.Module} {env env' : HostEnv Host}
    {mod : Spec.Module} {entry : Name} {tables : ClosureTables} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k leftIdx rightIdx resIdx : Nat}
    {imp : Wasm.ImportDecl} {op : ExternalOperation} {sm : FwModule}
    (prog : ProgramFacts mod entry)
    (hTwo : TwoObjects mod ``Nat.sub)
    (store : HelperStore (typedTarget mod tables (tableHostIn mod)) n start g
      dispatch descriptors R view full ends)
    (mode : Mode n env env' g R cut ends)
    (emitted : FirTalos.ExecSteps.Emitted n)
    (inst : NatSubInstalled sm n g)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 2)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op .tobject))
    (hName : op.name = ``Nat.sub)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf ``Nat.sub).publicIO = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hNeLR : leftIdx ≠ rightIdx) :
    Operation m n env' R view cut ends z k
      (natSubCallSiteProgram inst.natSubIdx leftIdx rightIdx resIdx) := by
  obtain ⟨hf', at', returns, traps⟩ := mode.row host
  have hClosed := inst.big.closed
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt32]
  refine ⟨?_, ?_⟩
  · -- `returns`
    intro a a' b s s' t fuel rel more done
    obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at done
      simp only [Wasm.run, imported, at'] at done
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at done; cases done
      | Throw => rw [inv] at done; cases done
      | Return vs a1 =>
        rw [inv] at done; cases done
        obtain ⟨hHostInv, hCapOrCut⟩ := returns rel inv
        obtain ⟨uL, uR, x, y, e, hArgs, hRepL, hRepR, hBlkL, hBlkR, hSilent, hOutcome⟩ :=
          unpack_natPair_return prog (by rw [hName]; rfl : leafTable op.name = some (fn2 (· - ·)))
            (by rw [hName]; decide) (by rw [hName]; rfl) (by rw [hName]; rfl) (hName ▸ hTwo)
            (store.pinned rel) hNotPanic (hName ▸ hPriv) hParams hMir hBase hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [paramsLen] at hArgs
            have := congrArg List.reverse hArgs
            simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
        obtain ⟨t2, hSetL, hGetL, hOtherL, hMore2⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
        have hGetR : t2.get rightIdx = some (.i32 uR) :=
          (hOtherL rightIdx hNeLR.symm).trans hGetR1
        have hSetL' := setWith_values (.i32 uL :: tail) hSetL
        have hPrefixWalk : ∀ {b' : Store Unit} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
            {target : StructuredWasmState Unit},
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running { t2 with values := .i32 ((1 &&& uR) &&& (1 &&& uL)) :: tail }
                ([.iff 0 0
                  [ .localGet leftIdx, .localGet rightIdx, .ltU,
                    .iff 0 0
                      [ .const 1, .localSet resIdx ]
                      [ .localGet leftIdx, .localGet rightIdx, .sub, .const 1, .add, .extendUI32, .wrapI64,
                        .localSet resIdx ] ]
                  [ .localGet leftIdx, .localGet rightIdx, .call inst.natSubIdx, .localSet resIdx ],
                  .localGet resIdx] ++ rest), frames⟩ target →
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running t (natSubCallSiteProgram inst.natSubIdx leftIdx rightIdx resIdx ++ rest),
                frames⟩ target := by
          intro b' rest frames target hRest
          unfold natSubCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl hRest
        by_cases hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0
        · -- Both operands MUST be immediate → `x - y ≤ x ≤ maxImmediatePayload` (ZERO calls!)
          obtain ⟨hFitsL, hWL⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          obtain ⟨hFitsR, hWR⟩ := natRep_imm_of_odd hRepR (natRep_odd_right_of_both hBoth)
          have hFitsDiff : x - y ≤ maxImmediatePayload := Nat.le_trans (Nat.sub_le x y) hFitsL
          have hULNat : uL.toNat = x * 2 + 1 := by
            have := Word32.encodeImmediate_uint32_toNat x hFitsL
            rwa [← hWL, hWordEq] at this
          have hURNat : uR.toNat = y * 2 + 1 := by
            have := Word32.encodeImmediate_uint32_toNat y hFitsR
            rwa [← hWR, hWordEq] at this
          rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
          · let resW := Word32.encodeImmediate (x - y) hFitsDiff
            obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
              hMore2.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
            refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
              store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x - y) hFits').value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat resW.value) :: tail := by
                simp [resultsLen, paramsLen, tail, resW]
              rw [hTakeOut]; exact hMoreRes.withValues _
            · refine hPrefixWalk ?_
              refine walk_before_step (.enterIffThen hBoth) rfl ?_
              simp only [List.drop_zero]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
              by_cases hLtXY : x < y
              · have hLtU : uL < uR := by rw [UInt32.lt_iff_toNat_lt, hULNat, hURNat]; omega
                have hEnc0 : (1 : UInt32) = UInt32.ofNat resW.value := by
                  simp [resW, Word32.encodeImmediate, Nat.sub_eq_zero_of_le (Nat.le_of_lt hLtXY)]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [ite_eq_left hLtU]
                refine walk_before_step (.enterIffThen (by decide : (1 : UInt32) ≠ 0)) rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [hEnc0]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
              · have hNotLtU : ¬ uL < uR := by rw [UInt32.lt_iff_toNat_lt, hULNat, hURNat]; omega
                have hSubEnc : UInt32.ofNat ((UInt64.ofNat ((1 : UInt32) + (uL - uR)).toNat).toNat % 2 ^ 32) =
                    UInt32.ofNat resW.value := by
                  have hAddEq : (1 : UInt32) + (uL - uR) = UInt32.ofNat resW.value := by
                    apply UInt32.toNat_inj.mp
                    rw [UInt32.toNat_add, UInt32.toNat_sub, hULNat, hURNat,
                      Word32.encodeImmediate_uint32_toNat (x - y) hFitsDiff]
                    simp only [UInt32.reduceToNat]
                    unfold maxImmediatePayload at hFitsL hFitsR; omega
                  rw [hAddEq]
                  apply UInt32.toNat_inj.mp
                  have hLt : (UInt32.ofNat resW.value).toNat < 2 ^ 32 := (UInt32.ofNat resW.value).toBitVec.isLt
                  rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega),
                    Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using hLt)]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [ite_eq_right hNotLtU]
                refine walk_before_step .enterIffElse rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [hSubEnc]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
          · omega
        · -- Outer else: fallback to `inst.natSubIdx`!
          have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.byContradiction hBoth
          have hRef := natSub_allocating_refines store.allocating inst rel hMemRel hRepL hRepR
            hBlkL hBlkR (tail := tail)
          cases hRef with
          | immediate hFits hRun =>
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              let resW := Word32.encodeImmediate (x - y) hFits
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x - y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [resultsLen, paramsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hPrefixWalk ?_
                rw [hZero]
                refine walk_before_step .enterIffElse rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                have hCW := walk_call (view := view) (s := { t2 with values := .i32 uR :: .i32 uL :: tail })
                  (rest := [.localSet resIdx]) (frames := .label 0 tail (.localGet resIdx :: rest) :: frames)
                  hClosed emitted hRan
                simp only [Binary.Endless.callDepth] at hCW
                refine walk_trans_after hCW (.inr rfl) ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
            · omega
          | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
            · omega
            · cases hHostW.symm.trans hHost'
              obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat addrW.value)) hResLo hResHi
              refine .inl ⟨b', { tRes with values := .i32 (UInt32.ofNat addrW.value) :: tail },
                store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat addrW.value) :: tail := by
                  simp [resultsLen, paramsLen, tail]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hPrefixWalk ?_
                rw [hZero]
                refine walk_before_step .enterIffElse rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                have hCW := walk_call (view := view) (s := { t2 with values := .i32 uR :: .i32 uL :: tail })
                  (rest := [.localSet resIdx]) (frames := .label 0 tail (.localGet resIdx :: rest) :: frames)
                  hClosed emitted hRan
                simp only [Binary.Endless.callDepth] at hCW
                refine walk_trans_after hCW (.inr rfl) ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat addrW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat addrW.value)) from hGetRes]))
          | oom hLarge hNoRoom _ hViewOom hTrap =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
            · omega
            · rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
              · exact (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom).elim
              · refine .inr fun rest frames => ?_
                obtain ⟨N, hTrap⟩ := hTrap
                have hRan := hTrap N (Nat.le_refl _)
                rw [hWordEq, hWordEq] at hRan
                unfold natSubCallSiteProgram; simp only [List.cons_append, List.nil_append]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                rw [hZero]
                refine exhausts_step .enterIffElse ?_
                simp only [List.drop_zero]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
                exact exhausts_call_trap emitted hRan hCut hViewOom
  · -- `traps`
    intro a a' b s t fuel msg rel more done ended rest frames
    obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at done
      simp only [Wasm.run, imported, at'] at done
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at done; cases done
      | Throw => rw [inv] at done; cases done
      | Trap a1 m1 =>
        rw [inv] at done; cases done
        obtain ⟨hHostTrap, hCut⟩ := traps rel inv ended
        obtain ⟨uL, uR, x, y, hArgs, hRepL, hRepR, hBlkL, hBlkR, hLarge, err, hAlErr⟩ :=
          unpack_natPair_trap prog (by rw [hName]; rfl : leafTable op.name = some (fn2 (· - ·)))
            (by rw [hName]; decide) (by rw [hName]; rfl) (by rw [hName]; rfl) (hName ▸ hTwo)
            (store.pinned rel) hNotPanic hParams hMir hBase hHostTrap (store.exhausted _ ended)
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [paramsLen] at hArgs
            have := congrArg List.reverse hArgs
            simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
        obtain ⟨t2, hSetL, hGetL, hOtherL, _⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
        have hGetR : t2.get rightIdx = some (.i32 uR) :=
          (hOtherL rightIdx hNeLR.symm).trans hGetR1
        have hSetL' := setWith_values (.i32 uL :: tail) hSetL
        -- `x - y > maxImmediatePayload` forces `x > maxImmediatePayload`, so `uL` CANNOT be immediate!
        have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := by
          by_contra hBoth
          obtain ⟨hFitsL, _⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          omega
        have hTrapCall : ∃ N, ∀ f ≥ N,
            Wasm.run f n inst.natSubIdx b ([.i32 uR, .i32 uL] ++ tail) {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" ∧
            view (setFrontierStore b g ResidentAllocator.oomFrontierMark) = view b := by
          have hRef := natSub_allocating_refines store.allocating inst rel hMemRel hRepL hRepR
            hBlkL hBlkR (tail := tail)
          cases hRef with
          | immediate hFits _ => omega
          | allocated _ _ _ _ _ hHostW _ _ => rw [hAlErr] at hHostW; cases hHostW
          | oom _ _ _ hViewOom hTrap =>
            obtain ⟨N, hTrap⟩ := hTrap
            exact ⟨N, fun f hf => by have hR := hTrap f hf; rw [hWordEq, hWordEq] at hR; exact ⟨hR, hViewOom⟩⟩
        obtain ⟨N, hTrapCall⟩ := hTrapCall
        obtain ⟨hRanTrap, hViewOom⟩ := hTrapCall N (Nat.le_refl _)
        unfold natSubCallSiteProgram; simp only [List.cons_append, List.nil_append]
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        rw [hZero]
        refine exhausts_step .enterIffElse ?_
        simp only [List.drop_zero]
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
        exact exhausts_call_trap emitted hRanTrap hCut hViewOom

end FirTalos.Linking.Joint.NatAddSub

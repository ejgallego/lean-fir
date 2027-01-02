import FirTalos.Binary.JointNatAddSub.CallSite
import FirTalos.Binary.JointNatAddSub.Combinators

/-! The whole operation of `Nat.add`, inline path and fallback. -/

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

/-! ### 3b. Unified `Operation` for `Nat.add` inline call-site + fallback -/

/-- **Complete `Linking.Operation` for `Nat.add` over `tableHostIn` and arbitrary `Mode`!**
Covers both observing and bounded runs across:
- both-immediate fit (zero calls, inline `i64` boxing),
- both-immediate overflow (`x + y ≥ 2^31`, falls back to `natAddFunction`),
- heap operands (falls back to `natAddFunction`),
- reuse, bump, AND marked OOM! -/
theorem operation_natAdd_inline {V : Type} {m n : Wasm.Module} {env env' : HostEnv Host}
    {mod : Spec.Module} {entry : Name} {tables : ClosureTables} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k leftIdx rightIdx payloadIdx resIdx : Nat}
    {imp : Wasm.ImportDecl} {op : ExternalOperation} {sm : FwModule}
    (prog : ProgramFacts mod entry)
    (hTwo : TwoObjects mod ``Nat.add)
    (store : HelperStore (typedTarget mod tables (tableHostIn mod)) n start g
      dispatch descriptors R view full ends)
    (mode : Mode n env env' g R cut ends)
    (emitted : FirTalos.ExecSteps.Emitted n)
    (inst : NatAddInstalled sm n g)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 2)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op .tobject))
    (hName : op.name = ``Nat.add)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf ``Nat.add).publicIO = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hPayLo : z.own ≤ payloadIdx) (hPayHi : payloadIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hNeLR : leftIdx ≠ rightIdx) (hNePL : payloadIdx ≠ leftIdx) (hNePR : payloadIdx ≠ rightIdx) :
    Operation m n env' R view cut ends z k
      (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx) := by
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
    have hGlobal : g < b.globals.globals.length :=
      (List.getElem?_eq_some_iff.mp (store.reading.store rel).frontier).1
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
          unpack_natPair_return prog (by rw [hName]; rfl : leafTable op.name = some (fn2 (· + ·)))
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
        -- Common prefix steps: set right, set left, compute `(uL &&& 1) &&& (uR &&& 1)`
        have hPrefixWalk : ∀ {b' : Store Unit} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
            {target : StructuredWasmState Unit},
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running { t2 with values := .i32 ((1 &&& uR) &&& (1 &&& uL)) :: tail }
                ([.iff 0 0
                  [ .localGet leftIdx, .const 1, .shrU,
                    .localGet rightIdx, .const 1, .shrU, .add,
                    .localSet payloadIdx,
                    .localGet payloadIdx, .const 2147483648, .ltU,
                    .iff 0 0
                      [ .localGet payloadIdx, .extendUI32, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64,
                        .localSet resIdx ]
                      [ .localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx ] ]
                  [ .localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx ],
                  .localGet resIdx] ++ rest), frames⟩ target →
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                frames⟩ target := by
          intro b' rest frames target hRest
          unfold natAddCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl hRest
        have hPrefixEx : ∀ {rest : Wasm.Program} {frames : List StructuredWasmFrame},
            Exhausts n view cut b
              ⟨b, .running { t2 with values := .i32 ((1 &&& uR) &&& (1 &&& uL)) :: tail }
                ([.iff 0 0
                  [ .localGet leftIdx, .const 1, .shrU,
                    .localGet rightIdx, .const 1, .shrU, .add,
                    .localSet payloadIdx,
                    .localGet payloadIdx, .const 2147483648, .ltU,
                    .iff 0 0
                      [ .localGet payloadIdx, .extendUI32, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64,
                        .localSet resIdx ]
                      [ .localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx ] ]
                  [ .localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx ],
                  .localGet resIdx] ++ rest), frames⟩ →
            Exhausts n view cut b
              ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                frames⟩ := by
          intro rest frames hRest
          unfold natAddCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          exact exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) hRest
        -- Helper: execute fallback `.call inst.natAddIdx` from `tBase` (which has `leftIdx = uL`, `rightIdx = uR`)
        have hFallback : ∀ {tBase : Wasm.Locals} {moreBase : More z s tBase}
            (hBaseL : tBase.get leftIdx = some (.i32 uL))
            (hBaseR : tBase.get rightIdx = some (.i32 uR))
            (hWrapWalk : ∀ {b' : Store Unit} {wOut : Word32} {tRes : Wasm.Locals}
              (hSetRes : tBase.set? resIdx (.i32 (UInt32.ofNat wOut.value)) = some tRes)
              (hGetRes : tRes.get resIdx = some (.i32 (UInt32.ofNat wOut.value))),
              ∀ rest frames,
                (∀ rest0 frames0,
                  Walk n (Quiet view (Binary.Endless.callDepth frames0) b')
                    (Quiet view (Binary.Endless.callDepth frames0) b)
                    ⟨b, .running { tBase with values := tail }
                      ([.localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx] ++ rest0),
                      frames0⟩
                    ⟨b', .running { tRes with values := tail } rest0, frames0⟩) →
                Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                    frames⟩
                  ⟨b', .running { tRes with values := .i32 (UInt32.ofNat wOut.value) :: tail } rest, frames⟩)
            (hWrapEx : ∀ rest frames,
              (∀ rest0 frames0,
                Exhausts n view cut b
                  ⟨b, .running { tBase with values := tail }
                    ([.localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx] ++ rest0),
                    frames0⟩) →
              Exhausts n view cut b
                ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                  frames⟩),
            (∃ b' t', R a' b' ∧ More z
                { s with values := vs.take imp.results.length ++ s.values.drop imp.params.length } t' ∧
              ∀ rest frames,
                Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                    frames⟩
                  ⟨b', .running t' rest, frames⟩) ∨
            ∀ rest frames, Exhausts n view cut b
              ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                frames⟩ := by
          intro tBase moreBase hBaseL hBaseR hWrapWalk hWrapEx
          have hRef := natAdd_allocating_refines store.allocating inst rel hMemRel hRepL hRepR
            hBlkL hBlkR hGlobal (tail := tail)
          cases hRef with
          | immediate hFits hRun =>
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              let resW := Word32.encodeImmediate (x + y) hFits
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                moreBase.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x + y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [resultsLen, paramsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapWalk hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hBaseL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hBaseR])) rfl ?_
                have hCW := walk_call (view := view) (s := { tBase with values := .i32 uR :: .i32 uL :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by
                  rw [execOne.eq_def]; dsimp only
                  rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes]))
            · omega
          | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
            · omega
            · cases hHostW.symm.trans hHost'
              obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                moreBase.setExtra (v := .i32 (UInt32.ofNat addrW.value)) hResLo hResHi
              refine .inl ⟨b', { tRes with values := .i32 (UInt32.ofNat addrW.value) :: tail },
                store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat addrW.value) :: tail := by
                  simp [resultsLen, paramsLen, tail]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapWalk hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hBaseL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hBaseR])) rfl ?_
                have hCW := walk_call (view := view) (s := { tBase with values := .i32 uR :: .i32 uL :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by
                  rw [execOne.eq_def]; dsimp only
                  rw [setWith_values (.i32 (UInt32.ofNat addrW.value) :: tail) hSetRes]))
          | oom hLarge hNoRoom _ hViewOom hTrap =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
            · omega
            · rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
              · exact (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom).elim
              · refine .inr fun rest frames => hWrapEx rest frames fun rest0 frames0 => ?_
                obtain ⟨N, hTrap⟩ := hTrap
                have hRan := hTrap N (Nat.le_refl _)
                rw [hWordEq, hWordEq] at hRan
                simp only [List.cons_append, List.nil_append]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hBaseL])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hBaseR])) ?_
                exact exhausts_call_trap emitted hRan hCut hViewOom
        -- Now dispatch on `((1 &&& uR) &&& (1 &&& uL)) ≠ 0`!
        by_cases hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0
        · -- Both operands MUST be immediate!
          obtain ⟨hFitsL, hWL⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          obtain ⟨hFitsR, hWR⟩ := natRep_imm_of_odd hRepR (natRep_odd_right_of_both hBoth)
          have hShrL : uL >>> (1 : UInt32) = UInt32.ofNat x := by
            rw [← hWordEq uL, hWL]; exact NaturalRep.immediate_shr1 hFitsL
          have hShrR : uR >>> (1 : UInt32) = UInt32.ofNat y := by
            rw [← hWordEq uR, hWR]; exact NaturalRep.immediate_shr1 hFitsR
          let pay : UInt32 := UInt32.ofNat x + UInt32.ofNat y
          have hPayVal : pay.toNat = x + y := by
            have hX : x < 2 ^ 31 := by unfold maxImmediatePayload at hFitsL; omega
            have hY : y < 2 ^ 31 := by unfold maxImmediatePayload at hFitsR; omega
            simp only [pay, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega : x < UInt32.size),
              UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega : y < UInt32.size)]
            exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨tPay, hSetPay, hGetPay, hOtherPay, hMorePay⟩ :=
            hMore2.setExtra (v := .i32 pay) hPayLo hPayHi
          have hGetLPay : tPay.get leftIdx = some (.i32 uL) :=
            (hOtherPay leftIdx hNePL.symm).trans hGetL
          have hGetRPay : tPay.get rightIdx = some (.i32 uR) :=
            (hOtherPay rightIdx hNePR.symm).trans hGetR
          by_cases hFitsSum : x + y ≤ maxImmediatePayload
          · -- Fast path: `pay < 2147483648` → inline boxing, ZERO calls!
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · let resW := Word32.encodeImmediate (x + y) hFitsSum
              have hPayLt : pay < (2147483648 : UInt32) := by
                rw [UInt32.lt_iff_toNat_lt, hPayVal]; unfold maxImmediatePayload at hFitsSum; simp; omega
              have hBoxEq : UInt32.ofNat ((((UInt64.ofNat pay.toNat <<< (1 : UInt64)) ||| (1 : UInt64))).toNat % 2 ^ 32) =
                  UInt32.ofNat resW.value := by
                apply UInt32.toNat_inj.mp
                have hSmall : x + y < 2 ^ 31 := by unfold maxImmediatePayload at hFitsSum; omega
                have hPayU64 : (UInt64.ofNat pay.toNat).toNat = x + y := by
                  rw [hPayVal, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
                have hShl : (UInt64.ofNat pay.toNat <<< (1 : UInt64)).toNat = (x + y) * 2 := by
                  rw [UInt64.toNat_shiftLeft, hPayU64]
                  simp only [UInt64.reduceToNat, show 1 % 64 = 1 from rfl, Nat.shiftLeft_eq]
                  exact Nat.mod_eq_of_lt (by omega)
                have hOr : ((UInt64.ofNat pay.toNat <<< (1 : UInt64)) ||| (1 : UInt64)).toNat = (x + y) * 2 + 1 := by
                  rw [UInt64.toNat_or, hShl]
                  apply Nat.eq_of_testBit_eq
                  intro k
                  rw [Nat.testBit_or]
                  cases k with
                  | zero => simp [Nat.testBit_zero]
                  | succ k =>
                    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
                      show (1 : UInt64).toNat = 1 from rfl,
                      show ((x + y) * 2) / 2 = x + y by omega,
                      show (1 : Nat) / 2 = 0 from rfl,
                      show ((x + y) * 2 + 1) / 2 = x + y by omega]
                    simp
                rw [hOr, Nat.mod_eq_of_lt (by omega),
                  UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
                  Word32.encodeImmediate_uint32_toNat (x + y) hFitsSum]
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMorePay.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x + y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [resultsLen, paramsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hPrefixWalk ?_
                refine walk_before_step (.enterIffThen hBoth) rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (UInt32.ofNat x) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [show UInt32.ofNat y + UInt32.ofNat x = pay from UInt32.add_comm _ _]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 pay :: tail) hSetPay])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get payloadIdx = some (.i32 pay) from hGetPay])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [ite_eq_left hPayLt]
                refine walk_before_step (.enterIffThen (by decide : (1 : UInt32) ≠ 0)) rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get payloadIdx = some (.i32 pay) from hGetPay])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                dsimp only
                rw [show (1 : UInt64) % 64 = 1 from rfl, hBoxEq]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
            · omega
          · -- Overflow path: `¬ pay < 2147483648` → inner else calls `inst.natAddIdx`!
            have hNotPayLt : ¬ pay < (2147483648 : UInt32) := by
              rw [UInt32.lt_iff_toNat_lt, hPayVal]; unfold maxImmediatePayload at hFitsSum; simp; omega
            refine hFallback (tBase := tPay) (moreBase := hMorePay) hGetLPay hGetRPay ?_ ?_
            · intro b' wOut tRes hSetRes hGetRes rest frames hCallW
              refine hPrefixWalk ?_
              refine walk_before_step (.enterIffThen hBoth) rfl ?_
              simp only [List.drop_zero]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (UInt32.ofNat x) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              rw [show UInt32.ofNat y + UInt32.ofNat x = pay from UInt32.add_comm _ _]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 pay :: tail) hSetPay])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get payloadIdx = some (.i32 pay) from hGetPay])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              rw [ite_eq_right hNotPayLt]
              refine walk_before_step .enterIffElse rfl ?_
              simp only [List.drop_zero]
              have hW := hCallW [] (.label 0 tail [] :: .label 0 tail (.localGet resIdx :: rest) :: frames)
              simp only [List.append_nil, Binary.Endless.callDepth] at hW
              refine walk_trans_after hW (.inr rfl) ?_
              refine walk_before_step .leaveLabel rfl ?_
              refine walk_before_step .leaveLabel rfl ?_
              simp only [List.take_zero, List.nil_append]
              exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat wOut.value)) from hGetRes]))
            · intro rest frames hCallE
              refine hPrefixEx ?_
              refine exhausts_step (.enterIffThen hBoth) ?_
              simp only [List.drop_zero]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (UInt32.ofNat x) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              rw [show UInt32.ofNat y + UInt32.ofNat x = pay from UInt32.add_comm _ _]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 pay :: tail) hSetPay])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get payloadIdx = some (.i32 pay) from hGetPay])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              rw [ite_eq_right hNotPayLt]
              refine exhausts_step .enterIffElse ?_
              simp only [List.drop_zero]
              simpa [List.append_nil] using hCallE [] (.label 0 tail [] :: .label 0 tail (.localGet resIdx :: rest) :: frames)
        · -- Outer else: at least one operand is a heap `BigNat` → calls `inst.natAddIdx`!
          have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.byContradiction hBoth
          refine hFallback (tBase := t2) (moreBase := hMore2) hGetL hGetR ?_ ?_
          · intro b' wOut tRes hSetRes hGetRes rest frames hCallW
            refine hPrefixWalk ?_
            rw [hZero]
            refine walk_before_step .enterIffElse rfl ?_
            simp only [List.drop_zero]
            have hW := hCallW [] (.label 0 tail (.localGet resIdx :: rest) :: frames)
            simp only [List.append_nil, Binary.Endless.callDepth] at hW
            refine walk_trans_after hW (.inr rfl) ?_
            refine walk_before_step .leaveLabel rfl ?_
            simp only [List.take_zero, List.nil_append]
            exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat wOut.value)) from hGetRes]))
          · intro rest frames hCallE
            refine hPrefixEx ?_
            rw [hZero]
            refine exhausts_step .enterIffElse ?_
            simp only [List.drop_zero]
            simpa [List.append_nil] using hCallE [] (.label 0 tail (.localGet resIdx :: rest) :: frames)
  · -- `traps`
    intro a a' b s t fuel msg rel more done ended rest frames
    obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
    have hGlobal : g < b.globals.globals.length :=
      (List.getElem?_eq_some_iff.mp (store.reading.store rel).frontier).1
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
          unpack_natPair_trap prog (by rw [hName]; rfl : leafTable op.name = some (fn2 (· + ·)))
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
        obtain ⟨t2, hSetL, hGetL, hOtherL, hMore2⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
        have hGetR : t2.get rightIdx = some (.i32 uR) :=
          (hOtherL rightIdx hNeLR.symm).trans hGetR1
        have hSetL' := setWith_values (.i32 uL :: tail) hSetL
        -- `natAdd_allocating_refines` MUST produce `.oom` since `hLarge` and `allocateIn = .error err`!
        have hTrapCall : ∃ N, ∀ f ≥ N,
            Wasm.run f n inst.natAddIdx b ([.i32 uR, .i32 uL] ++ tail) {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" ∧
            view (setFrontierStore b g ResidentAllocator.oomFrontierMark) = view b := by
          have hRef := natAdd_allocating_refines store.allocating inst rel hMemRel hRepL hRepR
            hBlkL hBlkR hGlobal (tail := tail)
          cases hRef with
          | immediate hFits _ => omega
          | allocated _ _ _ _ _ hHostW _ _ => rw [hAlErr] at hHostW; cases hHostW
          | oom _ _ _ hViewOom hTrap =>
            obtain ⟨N, hTrap⟩ := hTrap
            exact ⟨N, fun f hf => by have hR := hTrap f hf; rw [hWordEq, hWordEq] at hR; exact ⟨hR, hViewOom⟩⟩
        obtain ⟨N, hTrapCall⟩ := hTrapCall
        obtain ⟨hRanTrap, hViewOom⟩ := hTrapCall N (Nat.le_refl _)
        unfold natAddCallSiteProgram; simp only [List.cons_append, List.nil_append]
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        by_cases hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0
        · obtain ⟨hFitsL, hWL⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          obtain ⟨hFitsR, hWR⟩ := natRep_imm_of_odd hRepR (natRep_odd_right_of_both hBoth)
          have hShrL : uL >>> (1 : UInt32) = UInt32.ofNat x := by
            rw [← hWordEq uL, hWL]; exact NaturalRep.immediate_shr1 hFitsL
          have hShrR : uR >>> (1 : UInt32) = UInt32.ofNat y := by
            rw [← hWordEq uR, hWR]; exact NaturalRep.immediate_shr1 hFitsR
          let pay : UInt32 := UInt32.ofNat x + UInt32.ofNat y
          have hPayVal : pay.toNat = x + y := by
            have hX : x < 2 ^ 31 := by unfold maxImmediatePayload at hFitsL; omega
            have hY : y < 2 ^ 31 := by unfold maxImmediatePayload at hFitsR; omega
            simp only [pay, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega : x < UInt32.size),
              UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega : y < UInt32.size)]
            exact Nat.mod_eq_of_lt (by omega)
          have hNotPayLt : ¬ pay < (2147483648 : UInt32) := by
            rw [UInt32.lt_iff_toNat_lt, hPayVal]; unfold maxImmediatePayload at hLarge; simp; omega
          obtain ⟨tPay, hSetPay, hGetPay, hOtherPay, _⟩ := hMore2.setExtra (v := .i32 pay) hPayLo hPayHi
          have hGetLPay : tPay.get leftIdx = some (.i32 uL) := (hOtherPay leftIdx hNePL.symm).trans hGetL
          have hGetRPay : tPay.get rightIdx = some (.i32 uR) := (hOtherPay rightIdx hNePR.symm).trans hGetR
          refine exhausts_step (.enterIffThen hBoth) ?_
          simp only [List.drop_zero]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (UInt32.ofNat x) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [show UInt32.ofNat y + UInt32.ofNat x = pay from UInt32.add_comm _ _]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 pay :: tail) hSetPay])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get payloadIdx = some (.i32 pay) from hGetPay])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [ite_eq_right hNotPayLt]
          refine exhausts_step .enterIffElse ?_
          simp only [List.drop_zero]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetLPay])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetRPay])) ?_
          exact exhausts_call_trap emitted hRanTrap hCut hViewOom
        · have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.byContradiction hBoth
          rw [hZero]
          refine exhausts_step .enterIffElse ?_
          simp only [List.drop_zero]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          exact exhausts_call_trap emitted hRanTrap hCut hViewOom

end FirTalos.Linking.Joint.NatAddSub

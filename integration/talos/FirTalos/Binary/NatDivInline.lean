import FirTalos.Binary.NatDivFast
import FirTalos.Binary.NatDivUnpack

/-! # Inline remainder with the allocating fallback and marked exhaustion

The fallback uses the same structured walk as JointNatBitwise's inline and.
Both modes require the two remaining worker loops. -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivGeneric

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Resident.Reuse
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Linking.NatMulDiv
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open private natPair_external_host bounded_contradicts_oom setWith_values natRep_imm_of_odd
  natRep_odd_left_of_both natRep_odd_right_of_both from FirTalos.Binary.JointNatBitwise

set_option maxHeartbeats 1300000 in
theorem mod_operation {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l modIdx leftIdx rightIdx lp rp resIdx : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {z : FirTalos.Linking.Shape} {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    {landActual : FwFunction} {landFn : Wasm.Function}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hOrig : hosted.symbolic.imports[l]? = some row)
    (hAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external ``Nat.mod)
    (hTwo : TwoObjects mod ``Nat.mod)
    (inst : Installed art.linked (translated art.linked rows) g false)
    (narrow : Narrow false)
    (hSame : Same (publicFn false) landActual)
    (hAdapt : FirTalos.function art.linked landActual = .ok landFn)
    (hFound : (translated art.linked rows).funcs[modIdx]? = some landFn)
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends)
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (lpLo : z.own ≤ lp) (lpHi : lp < z.own + z.extra)
    (rpLo : z.own ≤ rp) (rpHi : rp < z.own + z.extra)
    (lne : leftIdx ≠ rp) (pne : lp ≠ rp)
    (hNeLR : leftIdx ≠ rightIdx) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l
      (modCallSiteProgram modIdx leftIdx rightIdx lp rp resIdx) := by
  set n := translated art.linked rows
  set start := linkedReportFinish art.linked
  set tables := ClosureTables.ofModule hosted.symbolic
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have emitted : FirTalos.ExecSteps.Emitted n := translated_emitted site.bytes
  obtain ⟨op, hHostAt, hOpName, hNotPanic, hParams, hParamsLen, hResultsLen⟩ :=
    natPair_external_host site hOrig hAt hKey hTwo
  obtain ⟨hf', hAt', hReturns, hTraps⟩ := mode.row hHostAt
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt32]
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more run
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Return vs a1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCapOrCut⟩ := hReturns rel inv
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨uL, uR, x, y, e, hArgs, hRepL, hRepR, hBlkL, hBlkR, separate, hSilent, hOutcome⟩ :=
          unpack_return site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· % ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        by_cases hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0
        · obtain ⟨hFitsL, hWL⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          obtain ⟨hFitsR, hWR⟩ := natRep_imm_of_odd hRepR (natRep_odd_right_of_both hBoth)
          have fits := (Nat.mod_le x y).trans hFitsL
          have vl : uL = encNat x := by rw [← hWordEq uL,hWL,encNat_eq_encodeImmediate hFitsL]
          have vr : uR = encNat y := by rw [← hWordEq uR,hWR,encNat_eq_encodeImmediate hFitsR]
          rw [vl,vr] at hTvals
          rcases hOutcome with ⟨_,hVs,rfl⟩ | ⟨large,_⟩
          · obtain ⟨tr,mr,walk⟩ := fast (n := n) (b := b) (i := modIdx) view
              hFitsL hFitsR more hTvals hLeftLo hLeftHi hRightLo hRightHi hResLo hResHi
              lpLo lpHi rpLo rpHi hNeLR lne pne
            refine .inl ⟨b, {tr with values := .i32 (encNat (x % y)) :: tail},
              store.silent (store.reading.clear rel) hSilent, ?_, walk⟩
            rw [hVs, hResultsLen, hParamsLen, ← encNat_eq_encodeImmediate fits]
            exact mr.withValues _
          · exact False.elim (Nat.not_lt_of_ge fits large)
        · have hRef := call (tail := tail) (id := modIdx) inst store.allocating rel
            hMemRel hRepL hRepR hBlkL hBlkR separate hSame hAdapt
            (by simp [hClosed]) (by simpa [hClosed] using hFound) narrow
          simp only [Traps, pair, index, result, Bool.false_eq_true, ↓reduceIte] at hRef
          obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
          obtain ⟨t2, hSetL, hGetL, hOtherL, hMore2⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
          have hGetR : t2.get rightIdx = some (.i32 uR) := (hOtherL rightIdx hNeLR.symm).trans hGetR1
          have hSetL' := setWith_values (.i32 uL :: tail) hSetL
          have hPrefixWalk : ∀ {b' : Store Unit} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
              {target : StructuredWasmState Unit},
              Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                (Quiet view (Binary.Endless.callDepth frames) b)
                ⟨b, .running { t2 with values := .i32 ((1 &&& uR) &&& (1 &&& uL)) :: tail }
                  ((modCallSiteProgram modIdx leftIdx rightIdx lp rp resIdx).drop 9 ++ rest), frames⟩ target →
              Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                (Quiet view (Binary.Endless.callDepth frames) b)
                ⟨b, .running t (modCallSiteProgram modIdx leftIdx rightIdx lp rp resIdx ++ rest), frames⟩ target := by
            intro b' rest frames target hRest
            unfold modCallSiteProgram; simp only [List.cons_append, List.nil_append]
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
            refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl hRest
          have hWrapElse : ∀ {b' : Store Unit} {wOut : Word32} {tRes : Wasm.Locals},
              t2.set? resIdx (.i32 (UInt32.ofNat wOut.value)) = some tRes →
              tRes.get resIdx = some (.i32 (UInt32.ofNat wOut.value)) →
              ∀ rest frames,
                (∀ rest0 frames0,
                  Walk n (Quiet view (Binary.Endless.callDepth frames0) b')
                    (Quiet view (Binary.Endless.callDepth frames0) b)
                    ⟨b, .running { t2 with values := tail }
                      ([.localGet leftIdx, .localGet rightIdx, .call modIdx, .localSet resIdx] ++ rest0), frames0⟩
                    ⟨b', .running { tRes with values := tail } rest0, frames0⟩) →
                Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running t (modCallSiteProgram modIdx leftIdx rightIdx lp rp resIdx ++ rest), frames⟩
                  ⟨b', .running { tRes with values := .i32 (UInt32.ofNat wOut.value) :: tail } rest, frames⟩ := by
            intro b' wOut tRes _ hGetRes rest frames hCallW
            refine hPrefixWalk ?_
            simp only [modCallSiteProgram, List.drop_succ_cons, List.drop_zero]
            have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.not_not.mp hBoth
            rw [hZero]
            refine walk_before_step .enterIffElse rfl ?_
            simp only [List.drop_zero]
            have hBodyW := hCallW [] (.label 0 tail (.localGet resIdx :: rest) :: frames)
            simp only [List.append_nil] at hBodyW
            have hDepth : Binary.Endless.callDepth (.label 0 tail (.localGet resIdx :: rest) :: frames) =
                Binary.Endless.callDepth frames := rfl
            rw [hDepth] at hBodyW
            refine walk_trans_after hBodyW (.inr rfl) ?_
            refine walk_before_step .leaveLabel rfl ?_
            simp only [List.take_zero, List.nil_append]
            exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat wOut.value)) from hGetRes]))
          cases hRef with
          | immediate hFits hRun =>
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              simp only [List.drop_succ_cons,List.drop_zero] at hRan
              let resW := Word32.encodeImmediate (x % y) hFits
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x % y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [hResultsLen, hParamsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapElse hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                have hCW := walk_call (view := view) (s := { t2 with values := .i32 uR :: .i32 uL :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes]))
            · omega
          | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
            · omega
            · cases hHostW.symm.trans hHost'
              obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              simp only [List.drop_succ_cons,List.drop_zero] at hRan
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat addrW.value)) hResLo hResHi
              refine .inl ⟨b', { tRes with values := .i32 (UInt32.ofNat addrW.value) :: tail },
                store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat addrW.value) :: tail := by
                  simp [hResultsLen, hParamsLen, tail]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapElse hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                have hCW := walk_call (view := view) (s := { t2 with values := .i32 uR :: .i32 uL :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat addrW.value) :: tail) hSetRes]))
          | oom hLarge hNoRoom _ hViewOom hTrap =>
            rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
            · rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
              · omega
              · exact False.elim (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom)
            · obtain ⟨N, hTrap⟩ := hTrap
              have hT := hTrap N (Nat.le_refl _)
              rw [hWordEq, hWordEq] at hT
              refine .inr fun rest frames => ?_
              unfold modCallSiteProgram; simp only [List.cons_append, List.nil_append]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.not_not.mp hBoth
              rw [hZero]
              refine exhausts_step .enterIffElse ?_
              simp only [List.drop_zero]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
              exact exhausts_call_trap (s := { t2 with values := .i32 uR :: .i32 uL :: tail }) emitted hT hCut hViewOom
  · -- `traps`
    intro a a' b s t fuel msg rel more run ended
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Trap a1 m1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCut⟩ := hTraps rel inv ended
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨uL, uR, x, y, hArgs, hRepL, hRepR, hBlkL, hBlkR, separate, hLarge, err, hAlErr⟩ :=
          unpack_trap site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· % ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
            (store.exhausted a' ended)
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hNotBoth : ((1 &&& uR) &&& (1 &&& uL)) = 0 := by
          by_contra hBoth
          obtain ⟨hFitsL, _⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          have : x % y ≤ maxImmediatePayload := (Nat.mod_le x y).trans hFitsL
          omega
        have hRef := call (tail := tail) (id := modIdx) inst store.allocating rel
          hMemRel hRepL hRepR hBlkL hBlkR separate hSame hAdapt
          (by simp [hClosed]) (by simpa [hClosed] using hFound) narrow
        simp only [Traps, pair, index, result, Bool.false_eq_true, ↓reduceIte] at hRef
        cases hRef with
        | immediate hFits _ => omega
        | allocated _ _ _ _ _ hAlOk _ _ => rw [hAlOk] at hAlErr; cases hAlErr
        | oom _ _ _ hViewOom hTrap =>
          obtain ⟨N, hTrap⟩ := hTrap
          have hT := hTrap N (Nat.le_refl _)
          rw [hWordEq, hWordEq] at hT
          obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
          obtain ⟨t2, hSetL, hGetL, hOtherL, _⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
          have hGetR : t2.get rightIdx = some (.i32 uR) := (hOtherL rightIdx hNeLR.symm).trans hGetR1
          have hSetL' := setWith_values (.i32 uL :: tail) hSetL
          intro rest frames
          unfold modCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [hNotBoth]
          refine exhausts_step .enterIffElse ?_
          simp only [List.drop_zero]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          exact exhausts_call_trap (s := { t2 with values := .i32 uR :: .i32 uL :: tail }) emitted hT hCut hViewOom

end FirTalos.Binary.NatDivGeneric

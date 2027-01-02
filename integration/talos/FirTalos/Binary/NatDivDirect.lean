import FirTalos.Binary.NatDivSite
import FirTalos.Binary.NatDivUnpack

/-! # Direct division in the joint table

Transfer the two original worker loop obligations to an operation on a
decoded artifact. As in JointNatBitwise, both modes use the same call proof. -/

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
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open private natPair_external_host bounded_contradicts_oom from FirTalos.Binary.JointNatBitwise

private theorem operation_div {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l id : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {z : FirTalos.Linking.Shape} {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    {actual : FwFunction} {fn : Wasm.Function}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hOrig : hosted.symbolic.imports[l]? = some row)
    (hAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external ``Nat.div)
    (hTwo : TwoObjects mod ``Nat.div)
    (inst : Installed art.linked (translated art.linked rows) g true)
    (narrow : Narrow true)
    (hSame : Same (publicFn true) actual)
    (hAdapt : FirTalos.function art.linked actual = .ok fn)
    (hFound : (translated art.linked rows).funcs[id]? = some fn)
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l [.call id] := by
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
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· / ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hRef := call (tail := tail) (id := id) inst store.allocating rel
          hMemRel hRepL hRepR hBlkL hBlkR separate hSame hAdapt
          (by simp [hClosed]) (by simpa [hClosed] using hFound) narrow
        simp only [Traps, pair, index, result, ↓reduceIte] at hRef
        cases hRef with
        | immediate hFits hRun =>
          rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
          · obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut', hWordEq, hWordEq] at hRan
            let resW := Word32.encodeImmediate (x / y) hFits
            refine .inl ⟨b, { t with values := .i32 (UInt32.ofNat resW.value) :: tail },
              store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x / y) hFits').value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat resW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail, resW]
              rw [hTakeOut]; exact more.withValues _
            · simp only [List.drop_succ_cons, List.drop_zero] at hRan
              rw [← hTvals] at hRan
              exact walk_call hClosed emitted hRan
          · omega
        | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
          rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
          · omega
          · cases hHostW.symm.trans hHost'
            obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut', hWordEq, hWordEq] at hRan
            refine .inl ⟨b', { t with values := .i32 (UInt32.ofNat addrW.value) :: tail },
              store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat addrW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail]
              rw [hTakeOut]; exact more.withValues _
            · simp only [List.drop_succ_cons, List.drop_zero] at hRan
              rw [← hTvals] at hRan
              exact walk_call hClosed emitted hRan
        | oom hLarge hNoRoom _ hViewOom hTrap =>
          rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
          · rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
            · omega
            · exact False.elim (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom)
          · obtain ⟨N, hTrap⟩ := hTrap
            have hT := hTrap N (Nat.le_refl _)

            rw [hWordEq, hWordEq, ← hTvals] at hT
            exact .inr fun rest frames => exhausts_call_trap emitted hT hCut hViewOom
  · intro a a' b s t fuel msg rel more run ended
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
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· / ·)))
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
        have hRef := call (tail := tail) (id := id) inst store.allocating rel
          hMemRel hRepL hRepR hBlkL hBlkR separate hSame hAdapt
          (by simp [hClosed]) (by simpa [hClosed] using hFound) narrow
        simp only [Traps, pair, index, result, ↓reduceIte] at hRef
        cases hRef with
        | immediate hFits _ => omega
        | allocated _ _ _ _ _ hAlOk _ _ => rw [hAlOk] at hAlErr; cases hAlErr
        | oom _ _ _ hViewOom hTrap =>
          obtain ⟨N, hTrap⟩ := hTrap
          have hT := hTrap N (Nat.le_refl _)

          rw [hWordEq, hWordEq, ← hTvals] at hT
          intro rest frames
          exact exhausts_call_trap emitted hT hCut hViewOom

theorem div_operates (narrow : Narrow true) :
    Operates tableHostIn (fun mod t => ∃ n, t = .declaration n ∧ NatDiv.Typed mod n)
      (code true) (fun _ => []) := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.div := by
      have eq' : targetOf art.source row = .declaration ``Nat.div := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration ``Nat.div := eq
    rw [teq] at made
    obtain ⟨hCall, rfl⟩ := made
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    change c (.declaration ``Nat.div) = [.call (.declaration (publicFn true).name)] at hCall
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hCall
    obtain ⟨actual,fn,same,adapt,func,⟨inst⟩⟩ := at_site (q := true) site srcAt key hTwo moved idx
    exact operation_div site orig at_ key hTwo inst narrow same adapt func store mode

end FirTalos.Binary.NatDivGeneric

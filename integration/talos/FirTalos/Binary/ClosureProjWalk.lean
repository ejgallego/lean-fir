module

public import FirTalos.Binary.ClosureAppState
public import FirTalos.ClosureReuseHeap
import all FirTalos.Binary.LinkerClosureRead

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap hiding offset
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open FirTalos.Binary.Endless FirTalos.Resident.Reuse
open Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Renaming (renOp)

open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk
  ClosureApplicationGlobals.object ClosureApplicationGlobals.remaining closureProjectionFunction)
open private closureHeader_facts closureMetadata_facts
  from FirTalos.Binary.LinkerClosureRead

private theorem projected_lane {app : ClosureApplication} {bits actBits : UInt32}
    {fn : Name} {arity fixed index : Nat} {result : AbiKind} {lane : LaneValue}
    (obj : app.object = Word32.ofUInt32 actBits)
    (ok : app.project (Word32.ofUInt32 bits) fn arity fixed index result = .ok lane) :
    bits = actBits ∧ ∃ kind, app.captureKinds[index]? = some kind ∧
      kind.refines result = true ∧ app.captures[index]? = some lane := by
  unfold ClosureApplication.project at ok
  cases valid : (app.object == Word32.ofUInt32 bits && app.function == fn &&
      app.arity == arity && app.captures.size == fixed) with
  | false => simp [valid, Bind.bind, Except.bind] at ok
  | true =>
    simp only [valid, ↓reduceIte, Bind.bind, Except.bind] at ok
    simp only [Bool.and_eq_true] at valid
    have same := valid.1.1.1
    rw [obj] at same
    change (actBits.toNat == bits.toNat) = true at same
    refine ⟨UInt32.toNat_inj.mp (eq_of_beq same).symm, ?_⟩
    split at ok
    · split at ok
      · next kind found =>
        split at ok
        · next refines =>
          split at ok
          · next v atLane =>
            cases ok
            exact ⟨kind, found, refines, atLane⟩
          · cases ok
        · cases ok
      · cases ok
    · cases ok

/-- Every successful non-final projection reads the corresponding capture.
On the final projection, a persistent or still-shared closure survives. -/
theorem closureProj_nonReleasing_return
    {eligible : Header → Prop} {n : Wasm.Module} {T : Table} {start g objGlobal remGlobal : Nat}
    {R : Store Host → Store Unit → Prop}
    {i arity fixed index : Nat} {fn : Lean.Name} {result : AbiKind} {recycle : Bool}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {wf : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args vs tail : List Value}
    (closed : n.imports = [])
    (emitted : closureProjectionFunction (ClosureApplicationGlobals.mk objGlobal remGlobal) true
      index result recycle = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (found : n.funcs[i]? = some wf)
    (store : StoreView start g a b)
    (advance : ∀ rem left, ClosureGlobalsSeparate T g objGlobal remGlobal a b →
      R { clearFailure a with host := { (clearFailure a).host with closureRemaining := left } }
        { b with globals := { globals := nextClosureGlobals objGlobal remGlobal b.globals.globals rem } })
    (last : a.host.closureRemaining = 1 → ∀ h, eligible h → SurvivesProjection h)
    (sep : ClosureGlobalsSeparate T g objGlobal remGlobal a b)
    (active : ClosureSnapshot eligible a.host b.globals.globals[objGlobal]?
          b.globals.globals[remGlobal]? (fun bits => ClosureJustified a [.i32 bits]))
    (ran : (CallGuard.strict.wrap (.closureProj fn arity fixed index result)
      { closureProjFn fn arity fixed index result with
        invoke := closureProjReuse fn arity fixed index result }).invoke a args = .Return vs a') :
    TerminatesWith {} n i b (args.reverse ++ tail)
      (fun b' out => out = vs ++ tail ∧
        R a' b' ∧
        ClosureAppStateFor eligible T g objGlobal remGlobal a' b') := by
  obtain ⟨app, actBits, rem, md, hAppEq, hObjAt, hRemAt, hRemNe, hRemCount, hAppObj,
    hAppFn, hAppArity, hAppKinds, hAppCapsSz, hMdRead, eligibleMd, hLive, hCapsMatch⟩ := active

  have raw := (strict_return ran).2
  change closureProjReuse fn arity fixed index result a args = .Return vs a' at raw
  unfold closureProjReuse at raw
  dsimp only [clearFailure] at raw
  split at raw
  · next bits =>
    rw [hAppEq] at raw
    cases remaining : a.host.closureRemaining with
    | zero =>
      rw [remaining] at hRemCount
      have hRemZero : rem = 0 := UInt32.toNat_inj.mp (by simpa using hRemCount)
      exact (hRemNe hRemZero).elim
    | succ pending =>
      rw [remaining] at raw
      rw [remaining] at hRemCount
      dsimp only at raw
      have hRemNat : rem.toNat = pending + 1 := by omega
      have hRemSub : (rem - 1).toNat = pending := by
        rw [UInt32.toNat_sub_of_le rem 1 (by
          rw [UInt32.le_iff_toNat_le]
          change 1 ≤ rem.toNat
          omega)]
        have hOne : (1 : UInt32).toNat = 1 := by decide
        rw [hOne]
        omega
      split at raw
      · next lane hProj =>
        obtain ⟨rfl, actualKind, hAk, hRef, hLn⟩ := projected_lane hAppObj hProj
        obtain ⟨hHdr, _, _, _, _, _, hFixEq, hCapSz⟩ := closureMetadata_facts hMdRead
        have live := (closureHeader_facts hHdr).2.2.2.1
        have survives : pending = 0 → SurvivesProjection md.header := fun zero =>
          last (by omega) _ eligibleMd
        have returned : vs = [physicalOfLane lane] ∧
            a' = { clearFailure a with host := { (clearFailure a).host with closureRemaining := pending } } := by
          split at raw
          · next zero =>
            have finish := finishApplicationIn_shared (bs := a.host.runtime.heap.released)
              live (survives zero)
            simp only [finish, setHeap, replaceHeap, Wasm.HostResult.Return.injEq] at raw
            exact ⟨raw.1.symm, by simpa [clearFailure, hAppEq] using raw.2.symm⟩
          · simp only [Wasm.HostResult.Return.injEq] at raw
            exact ⟨raw.1.symm, by simpa [clearFailure, hAppEq] using raw.2.symm⟩
        obtain ⟨rfl, rfl⟩ := returned
        have hAkMd : md.captureKinds[index]? = some actualKind := by
          rw [← hAppKinds]; exact hAk
        have hIdxSz : index < md.captureKinds.size :=
          (Array.getElem?_eq_some_iff.mp hAkMd).1
        have hIdxAux2 : index < md.header.aux2.toNat := by omega
        have hCapMem := hCapsMatch index actualKind lane hIdxSz hAkMd hLn
        obtain ⟨t, hResMem, _, hHdrT, hCapT⟩ :=
          liveClosureCapture_mirrors store hLive hHdr hIdxAux2 hCapMem
        have hRuns := closureProj_linked_nonReleasing_runs
          (n := n) (f := f) (g := wf) (idx := i) (tail := tail)
          hResMem emitted adapted
          (by rw [closed]; rfl) (by rw [closed]; exact found)
          sep.objNeRem hObjAt hRemAt hRemNe
          hHdrT (fun zero => survives (by rw [zero] at hRemSub; exact hRemSub.symm)) hRef hCapT
        obtain ⟨N, hRuns⟩ := hRuns
        refine ⟨N, fun fuel hle => ?_⟩
        obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
        subst st
        have hObjLt : objGlobal < b.globals.globals.length :=
          (List.getElem?_eq_some_iff.mp hObjAt).1
        have hRemLt : remGlobal < b.globals.globals.length :=
          (List.getElem?_eq_some_iff.mp hRemAt).1
        have hLenEq :
            (nextClosureGlobals objGlobal remGlobal b.globals.globals rem).length =
            b.globals.globals.length := by
          unfold nextClosureGlobals
          split <;> simp
        have hSep' : ClosureGlobalsSeparate T g objGlobal remGlobal (clearFailure a)
            { b with globals := { globals := nextClosureGlobals objGlobal remGlobal b.globals.globals rem } } := {
          objInBounds := by
            have hLt : objGlobal < (nextClosureGlobals objGlobal remGlobal b.globals.globals rem).length := by
              rw [hLenEq]; exact hObjLt
            exact ⟨_, List.getElem?_eq_getElem hLt⟩
          remInBounds := by
            have hLt : remGlobal < (nextClosureGlobals objGlobal remGlobal b.globals.globals rem).length := by
              rw [hLenEq]; exact hRemLt
            exact ⟨_, List.getElem?_eq_getElem hLt⟩
          objNeFront := sep.objNeFront
          remNeFront := sep.remNeFront
          objNeRem := sep.objNeRem
          objSeparate := sep.objSeparate
          remSeparate := sep.remSeparate
        }
        have hSepPost : ClosureGlobalsSeparate T g objGlobal remGlobal
            { clearFailure a with host := { (clearFailure a).host with closureRemaining := pending } }
            { b with globals := { globals := nextClosureGlobals objGlobal remGlobal b.globals.globals rem } } := by
          refine ⟨hSep'.objInBounds, hSep'.remInBounds, hSep'.objNeFront, hSep'.remNeFront,
            hSep'.objNeRem, ?_, ?_⟩
          · intro i alive hLt
            exact hSep'.objSeparate i alive (by simpa [clearFailure] using hLt)
          · intro i alive hLt
            exact hSep'.remSeparate i alive (by simpa [clearFailure] using hLt)
        have hState' : ClosureAppStateFor eligible T g objGlobal remGlobal
            { clearFailure a with host := { (clearFailure a).host with closureRemaining := pending } }
            { b with globals := { globals := nextClosureGlobals objGlobal remGlobal b.globals.globals rem } } := by
          refine ⟨hSepPost, ?_⟩
          by_cases hDone : rem - 1 = 0
          · left
            refine ⟨?_, ?_⟩
            · show (nextClosureGlobals objGlobal remGlobal b.globals.globals rem)[objGlobal]? = some (.i32 0)
              unfold nextClosureGlobals
              simp only [hDone, ↓reduceIte]
              rw [List.getElem?_set_ne sep.objNeRem.symm, List.getElem?_set_self (by simpa using hObjLt)]
            · change pending = 0
              rw [← hRemSub, hDone]
              rfl
          · right
            refine ⟨app, bits, rem - 1, md, hAppEq, ?_, ?_, hDone, hRemSub, hAppObj, hAppFn,
              hAppArity, hAppKinds, hAppCapsSz, hMdRead, eligibleMd, hLive, hCapsMatch⟩
            · show (nextClosureGlobals objGlobal remGlobal b.globals.globals rem)[objGlobal]? =
                some (.i32 bits)
              unfold nextClosureGlobals
              simp only [hDone, ↓reduceIte]
              rw [List.getElem?_set_ne sep.objNeRem.symm]
              exact hObjAt
            · show (nextClosureGlobals objGlobal remGlobal b.globals.globals rem)[remGlobal]? =
                some (.i32 (rem - 1))
              unfold nextClosureGlobals
              simp only [hDone, ↓reduceIte]
              exact List.getElem?_set_self hRemLt
        refine ⟨out, _, hRun, by simpa using hOut, ?_, ?_⟩
        · exact advance rem pending sep
        · exact hState'
      · cases raw
  all_goals cases raw

private theorem closureProj_return_len {fn : Lean.Name} {arity fixed index : Nat}
    {result : AbiKind} {a a' : Store Host} {args vs : List Value}
    (invoked : (CallGuard.strict.wrap (.closureProj fn arity fixed index result)
      { closureProjFn fn arity fixed index result with
        invoke := closureProjReuse fn arity fixed index result }).invoke a args = .Return vs a') :
    vs.length = 1 := by
  obtain ⟨_, raw⟩ := strict_return invoked
  exact (closureProjReuse_return raw).arity

/-- A strict projection needs a view of memory and the ability to advance
the snapshot and its globals in the caller's store relation. -/
theorem closureProj_nonReleasing_walk
    {eligible : Header → Prop} {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g objGlobal remGlobal : Nat}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {z : Shape}
    {k i arity fixed index fuel : Nat} {fn : Lean.Name} {result : AbiKind}
    {imp : ImportDecl} {recycle : Bool}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {wf : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {s s' t : Locals}
    (closed : n.imports = []) (emitted : Emitted n)
    (function : closureProjectionFunction (ClosureApplicationGlobals.mk objGlobal remGlobal) true
      index result recycle = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (found : n.funcs[i]? = some wf)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.closureProj fn arity fixed index result)
      { closureProjFn fn arity fixed index result with
        invoke := closureProjReuse fn arity fixed index result }))
    (store : StoreView start g a b)
    (advance : ∀ rem left, ClosureGlobalsSeparate T g objGlobal remGlobal a b →
      R { clearFailure a with host := { (clearFailure a).host with closureRemaining := left } }
        { b with globals := { globals := nextClosureGlobals objGlobal remGlobal b.globals.globals rem } })
    (last : a.host.closureRemaining = 1 → ∀ h, eligible h → SurvivesProjection h)
    (state : ClosureAppStateFor eligible T g objGlobal remGlobal a b)
    (more : More z s t)
    (done : execOne fuel m a s (.call k) env = .Fallthrough a' s') :
    ∃ b' t',
      R a' b' ∧
      ClosureAppStateFor eligible T g objGlobal remGlobal a' b' ∧
      More z s' t' ∧
      ∀ rest frames,
        Walk n (Quiet view (callDepth frames) b') (Quiet view (callDepth frames) b)
          ⟨b, .running t ([.call i] ++ rest), frames⟩
          ⟨b', .running t' rest, frames⟩ := by
  cases fuel with
  | zero => rw [execOne.eq_def] at done; cases done
  | succ fuel =>
    rw [execOne_call_eq] at done
    split at done
    case h_1 vs' st ran =>
      cases done
      simp only [Wasm.run, imported, host] at ran
      split at ran
      · next vs st' invoked =>
        cases ran
        have hJust := (strict_return invoked).1
        have raw := (strict_return invoked).2
        have sep := state.sep
        have active : ClosureSnapshot eligible a.host b.globals.globals[objGlobal]?
          b.globals.globals[remGlobal]? (fun bits => ClosureJustified a [.i32 bits]) := by
          rcases state.state with idle | active
          · obtain ⟨_, hostIdle⟩ := idle
            obtain ⟨app, _, _, hArgs, _, _, _⟩ := hJust.projection
            obtain ⟨out, msg, hTrap⟩ := closureProjReuse_idle
              (store := a) (a := app.object) (fn := fn) (arity := arity)
              (fixed := fixed) (i := index) (kind := result) hostIdle
            change closureProjReuse fn arity fixed index result a
              (List.take imp.params.length s.values).reverse = .Return vs a' at raw
            rw [hArgs, hTrap] at raw
            cases raw
          · exact active
        have hVsLen := closureProj_return_len invoked
        have hTakeVs : vs.take imp.results.length = vs := by
          rw [resultsLen]; exact List.take_of_length_le (Nat.le_of_eq hVsLen)
        obtain ⟨N, hTerm⟩ := closureProj_nonReleasing_return
          (tail := s.values.drop imp.params.length)
          closed function adapted found store advance last sep active invoked
        obtain ⟨out, b', hRun, hOut, rel', state'⟩ := hTerm N (Nat.le_refl _)
        have hSplit : (s.values.take imp.params.length).reverse.reverse ++
            s.values.drop imp.params.length = s.values := by
          rw [List.reverse_reverse, List.take_append_drop]
        rw [hSplit, ← more.values] at hRun
        rw [hOut, ← hTakeVs] at hRun
        refine ⟨b', { t with values := vs.take imp.results.length ++ s.values.drop imp.params.length },
          rel', state', more.withValues _, fun rest frames => ?_⟩
        obtain ⟨count, path⟩ := run_steps (rest := []) (frames := []) emitted hRun
        generalize e :
          (⟨b', .running { t with values := vs.take imp.results.length ++ s.values.drop imp.params.length } [], []⟩
            : StructuredWasmState Unit) = y at path
        have storeEq : y.store = b' := by rw [← e]
        cases path with
        | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
        | cons first tail =>
          cases first with
          | atomic atom => exact atom.elim
          | importedCall imp' => rw [closed] at imp'; simp at imp'
          | enterCall none' found' =>
            have hWalk := lift_path tail (by rw [← e]) rest frames
              (old := Quiet view (callDepth frames) b)
              (new := Quiet view (callDepth frames) b')
              (fun z h => .inl h) (fs := []) rfl
            rw [storeEq] at hWalk
            exact .before (.enterCall none' found') (.inl (by simp [callDepth])) hWalk
      all_goals cases ran
    all_goals cases done

end FirTalos.Linking

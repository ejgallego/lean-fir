module

public import FirTalos.Binary.ClosureAppState
public import FirTalos.ClosureReuseHeap
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.Binary.ClosureAppState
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

open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk
  ClosureApplicationGlobals.object closureMatchFunction takeClosureApplicationName
  takeClosureApplicationFunction)
open private closureMetadata_facts
  from FirTalos.Binary.LinkerClosureRead

open private readClosureCaptures_getElem
  from FirTalos.Binary.ClosureAppState

private theorem closureGlobalsIdle_clearFailure
    {T : Table} {g objGlobal remGlobal : Nat} {a : Store Host} {b : Store Unit}
    (idle : ClosureGlobalsIdle T g objGlobal remGlobal a b) :
    ClosureGlobalsIdle T g objGlobal remGlobal (clearFailure a) b :=
  ⟨idle.objZero, idle.remInBounds, idle.objNeFront, idle.remNeFront, idle.objNeRem,
    idle.objSeparate, idle.remSeparate⟩

private theorem projectedCaptures_le_size (kinds : Array AbiKind) :
    projectedCaptures kinds ≤ kinds.size := by
  unfold projectedCaptures
  rw [← Array.foldl_toList]
  have bound : ∀ (xs : List AbiKind) (count : Nat),
      xs.foldl (fun n kind => if kind == .erased then n else n + 1) count ≤ count + xs.length := by
    intro xs
    induction xs with
    | nil => intro count; simp
    | cons kind rest ih =>
        intro count
        by_cases hErased : kind == .erased
        · simp only [List.foldl_cons, List.length_cons, hErased, ↓reduceIte]
          have hRest := ih count
          omega
        · simp only [List.foldl_cons, List.length_cons, hErased, Bool.false_eq_true, ↓reduceIte]
          have hRest := ih (count + 1)
          omega
  simpa using bound kinds.toList 0

private theorem projectedCaptures_eq_projectedCaptureCount (kinds : Array AbiKind) :
    projectedCaptures kinds = projectedCaptureCount kinds := rfl

private theorem hostedStoreRel_setClosureApplicationState
    {n : Wasm.Module} {T : Table} {start g world0 objGlobal remGlobal : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit} {app? : Option ClosureApplication}
    {left : Nat} {globals : List Value}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (sep : ClosureGlobalsSeparate T g objGlobal remGlobal a b)
    (_globalsLen : globals.length = b.globals.globals.length)
    (globalsOther : ∀ x, x ≠ objGlobal → x ≠ remGlobal →
      globals[x]? = b.globals.globals[x]?) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv
      { clearFailure a with host := { (clearFailure a).host with
        closureApplication? := app?, closureRemaining := left } }
      { b with globals := { globals := globals } } := by
  have step := hostedStoreRel_setClosureGlobals rel
    (globalsOther g (Ne.symm sep.objNeFront) (Ne.symm sep.remNeFront))
    (fun i alive hLt => globalsOther (T.global i)
      (sep.objSeparate i alive hLt)
      (sep.remSeparate i alive hLt))
  exact { step with
    store := ⟨step.store.memory, step.store.lists, step.store.frontier⟩
    noFailure := rfl }

/-- Pointwise `.Return` transport for `.closureMatches` with an arbitrary store
relation that can update the application snapshot and the two application globals. -/
theorem closureMatches_state_return
    {n : Wasm.Module} {T : Table} {start g objGlobal remGlobal : Nat}
    {R : Store Host → Store Unit → Prop}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {i takeIdx arity fixed : Nat} {fn : Lean.Name} {recycle : Bool}
    {sm : Fir.Wasm.Module} {f tfSym : Fir.Wasm.Function} {wf tfWasm : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args vs tail : List Value}
    (nodup : dispatch.toList.Nodup)
    (closed : n.imports = [])
    (function : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (hTakeIdx : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some takeIdx)
    (emittedTake : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction} (rewrite : Rewriter φ)
    (adaptedTake : FirTalos.function sm { tfSym with body := tfSym.body.map φ } = .ok tfWasm)
    (found : n.funcs[i]? = some wf)
    (foundTake : n.funcs[takeIdx]? = some tfWasm)
    (store : StoreView start g a b)
    (dispatchEq : a.host.closureDispatch = dispatch)
    (descriptorsEq : a.host.closureDescriptors = descriptors)
    (base : R (clearFailure a) b)
    (update : ∀ app left globals, globals.length = b.globals.globals.length →
      (∀ x, x ≠ objGlobal → x ≠ remGlobal → globals[x]? = b.globals.globals[x]?) →
      R { clearFailure a with host := { (clearFailure a).host with
          closureApplication? := app, closureRemaining := left } }
        { b with globals := { globals := globals } })
    (idle : ClosureGlobalsIdle T g objGlobal remGlobal a b)
    (ran : (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      { closureMatchesFn fn arity fixed with invoke := closureMatchesReuse fn arity fixed }).invoke a args = .Return vs a')
    (persistentOnMatch : ∀ bits md,
      args = [.i32 bits] → vs = [.i32 1] →
      readClosureMetadata a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    TerminatesWith {} n i b (args.reverse ++ tail)
      (fun b' out => out = vs ++ tail ∧
        R a' b' ∧
        ClosureAppPersistentState T g objGlobal remGlobal a' b') := by
  have live := closureJustified_of_strict_return ran
  have hHostIdle : a.host.closureRemaining = 0 := by
    obtain ⟨_, _, _, _, hIdle, _, _, _⟩ := (strict_return ran).1.closure
    exact hIdle
  obtain ⟨_, raw⟩ := strict_return ran
  change closureMatchesReuse fn arity fixed a args = .Return vs a' at raw
  unfold closureMatchesReuse at raw
  dsimp only [clearFailure] at raw
  cases args with
  | nil => simp [trap] at raw
  | cons v rest =>
    cases rest with
    | cons _ _ => simp [trap] at raw
    | nil =>
      cases v with
      | i32 bits =>
        dsimp only at raw
        unfold Fir.Wasm.Concrete.closureMatches at raw
        cases hMd : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
            a.host.closureDescriptors (Word32.ofUInt32 bits) with
        | error _ => simp [hMd, Bind.bind, Except.bind, trap] at raw
        | ok md =>
          simp only [hMd, Bind.bind, Except.bind, pure, Except.pure] at raw
          obtain ⟨t, hResMem, _, hMdT⟩ := liveClosure_mirrors store live hMd
          rw [dispatchEq, descriptorsEq] at hMdT
          by_cases hMatch : (md.function == fn && md.arity == arity && md.fixed == fixed) = true
          · simp only [hMatch, ↓reduceIte, show ((1 : UInt32) == 0) = false from rfl,
              Bool.false_eq_true] at raw
            split at raw
            · cases raw
            have flag : vs = [.i32 1] := by
              split at raw <;> cases raw
              rfl
            have hPers := persistentOnMatch bits md rfl flag hMd
            rw [beginApplicationIn_shared hMd (by simp [hPers])] at raw
            cases hTake : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
                a.host.closureDescriptors (Word32.ofUInt32 bits) with
            | error _ => simp [hTake, Except.map, trap] at raw
            | ok pair =>
              obtain ⟨heap', app⟩ := pair
              simp only [hTake, Except.map, Wasm.HostResult.Return.injEq] at raw
              obtain ⟨rfl, rfl⟩ := raw
              have hTakeFacts :
                  heap' = a.host.runtime.heap ∧
                  app.object = Word32.ofUInt32 bits ∧
                  app.function = md.function ∧
                  app.arity = md.arity ∧
                  app.captureKinds = md.captureKinds ∧
                  app.captures.size = md.fixed ∧
                  ∀ idx ak lane,
                    idx < md.captureKinds.size →
                    md.captureKinds[idx]? = some ak →
                    app.captures[idx]? = some lane →
                    a.host.runtime.heap.memory.readClosureCapture
                      (closureCaptureAddress (Word32.ofUInt32 bits).value idx) ak = .ok lane := by
                unfold takeClosureApplication at hTake
                simp only [hMd, Bind.bind, Except.bind] at hTake
                cases hCaps : readClosureCaptures a.host.runtime.heap (Word32.ofUInt32 bits) 0 md.captureKinds.toList with
                | error _ => simp [hCaps] at hTake
                | ok caps =>
                  simp only [hCaps, hPers, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                    Prod.mk.injEq] at hTake
                  obtain ⟨rfl, rfl⟩ := hTake
                  obtain ⟨hLen, hRd⟩ := readClosureCaptures_getElem _ _ 0 _ _ hCaps
                  obtain ⟨_, _, _, _, _, _, hFixed, hCapSz⟩ := closureMetadata_facts hMd
                  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun idx ak lane _ hAk hLn => ?_⟩
                  · simp [hLen, hCapSz, hFixed]
                  · have hAkL : md.captureKinds.toList[idx]? = some ak := by simpa using hAk
                    have hLnL : caps[idx]? = some lane := by simpa using hLn
                    simpa using hRd idx ak lane hAkL hLnL
              obtain ⟨hHeapEq, hAppObj, hAppFn, hAppAr, hAppKinds, hAppSz, hAppRd⟩ := hTakeFacts
              have hRuns := closureMatches_linked_persistent_match_runs_rewritten
                (n := n) (f := f) (tfSym := tfSym) (g := wf) (tfWasm := tfWasm)
                (idx := i) (takeIdx := takeIdx) (tail := tail)
                nodup hResMem function adapted hTakeIdx emittedTake rewrite adaptedTake
                (by rw [closed]; rfl) (by rw [closed]; exact found)
                (by rw [closed]; rfl) (by rw [closed]; exact foundTake)
                hMdT hMatch hPers idle.objZero idle.remInBounds idle.objNeRem
              obtain ⟨N, hRuns⟩ := hRuns
              refine ⟨N, fun fuel hle => ?_⟩
              obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
              have hObjLt : objGlobal < b.globals.globals.length :=
                (List.getElem?_eq_some_iff.mp idle.objZero).1
              have hRemLt : remGlobal < b.globals.globals.length :=
                (List.getElem?_eq_some_iff.mp idle.remInBounds.choose_spec).1
              refine ⟨out, st, hRun, by simpa using hOut, ?_, ?_⟩
              · subst hSt
                rw [hHeapEq]
                split
                · apply update (some app) (projectedCaptures md.captureKinds)
                    ((b.globals.globals.set objGlobal (.i32 0)).set remGlobal (.i32 0))
                  · simp
                  · intro x hObj hRem
                    rw [List.getElem?_set_ne hRem.symm, List.getElem?_set_ne hObj.symm]
                · apply update (some app) (projectedCaptures md.captureKinds)
                    ((b.globals.globals.set objGlobal (.i32 bits)).set remGlobal
                      (.i32 (UInt32.ofNat (projectedCaptureCount md.captureKinds))))
                  · simp
                  · intro x hObj hRem
                    rw [List.getElem?_set_ne hRem.symm, List.getElem?_set_ne hObj.symm]
              · subst hSt
                rw [hHeapEq]
                have hCapSz : md.captureKinds.size = md.header.aux2.toNat := by
                  obtain ⟨_, _, _, _, _, _, _, h⟩ := closureMetadata_facts hMd
                  exact h
                have hCountLt : projectedCaptureCount md.captureKinds < UInt32.size := by
                  calc
                    projectedCaptureCount md.captureKinds = projectedCaptures md.captureKinds :=
                      (projectedCaptures_eq_projectedCaptureCount _).symm
                    _ ≤ md.captureKinds.size := projectedCaptures_le_size _
                    _ = md.header.aux2.toNat := hCapSz
                    _ < UInt32.size := md.header.aux2.toNat_lt
                have hCountNat :
                    (UInt32.ofNat (projectedCaptureCount md.captureKinds)).toNat =
                      projectedCaptures md.captureKinds := by
                  rw [UInt32.toNat_ofNat_of_lt' hCountLt]
                  exact (projectedCaptures_eq_projectedCaptureCount _).symm
                by_cases hZero : (UInt32.ofNat (projectedCaptureCount md.captureKinds) == 0) = true
                · simp only [hZero, ↓reduceIte]
                  have hCountZero : projectedCaptures md.captureKinds = 0 := by
                    have hWordEq : UInt32.ofNat (projectedCaptureCount md.captureKinds) = 0 :=
                      beq_iff_eq.mp hZero
                    have hWordNat := congrArg UInt32.toNat hWordEq
                    rw [UInt32.toNat_ofNat_of_lt' hCountLt] at hWordNat
                    calc
                      projectedCaptures md.captureKinds = projectedCaptureCount md.captureKinds :=
                        projectedCaptures_eq_projectedCaptureCount _
                      _ = 0 := by simpa using hWordNat
                  refine ⟨{
                    objInBounds := ⟨.i32 0, by
                      rw [List.getElem?_set_ne idle.objNeRem.symm, List.getElem?_set_self hObjLt]⟩
                    remInBounds := ⟨.i32 0, List.getElem?_set_self (by simpa using hRemLt)⟩
                    objNeFront := idle.objNeFront
                    remNeFront := idle.remNeFront
                    objNeRem := idle.objNeRem
                    objSeparate := idle.objSeparate
                    remSeparate := idle.remSeparate
                  }, .inl ⟨?_, ?_⟩⟩
                  show ((b.globals.globals.set objGlobal (.i32 0)).set remGlobal (.i32 0))[objGlobal]? =
                    some (.i32 0)
                  rw [List.getElem?_set_ne idle.objNeRem.symm, List.getElem?_set_self hObjLt]
                  change projectedCaptures md.captureKinds = 0
                  exact hCountZero
                · have hNe0 : UInt32.ofNat (projectedCaptureCount md.captureKinds) ≠ 0 := by
                    intro hEq; exact hZero (beq_iff_eq.mpr hEq)
                  simp only [hZero, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨{
                    objInBounds := ⟨.i32 bits, by
                      rw [List.getElem?_set_ne idle.objNeRem.symm, List.getElem?_set_self hObjLt]⟩
                    remInBounds := ⟨.i32 (UInt32.ofNat (projectedCaptureCount md.captureKinds)),
                      List.getElem?_set_self (by simpa using hRemLt)⟩
                    objNeFront := idle.objNeFront
                    remNeFront := idle.remNeFront
                    objNeRem := idle.objNeRem
                    objSeparate := idle.objSeparate
                    remSeparate := idle.remSeparate
                  }, .inr ⟨app, bits, UInt32.ofNat (projectedCaptureCount md.captureKinds), md,
                    rfl, ?_, List.getElem?_set_self (by simpa using hRemLt), hNe0, ?_,
                    hAppObj, hAppFn, hAppAr, hAppKinds, hAppSz, hMd, hPers, live, hAppRd⟩⟩
                  show ((b.globals.globals.set objGlobal (.i32 bits)).set remGlobal
                    (.i32 (UInt32.ofNat (projectedCaptureCount md.captureKinds))))[objGlobal]? =
                    some (.i32 bits)
                  rw [List.getElem?_set_ne idle.objNeRem.symm, List.getElem?_set_self hObjLt]
                  · simpa using hCountNat
          · have hMatchF : (md.function == fn && md.arity == arity && md.fixed == fixed) = false :=
              Bool.eq_false_iff.mpr hMatch
            simp only [hMatchF, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
              Wasm.HostResult.Return.injEq] at raw
            obtain ⟨rfl, rfl⟩ := raw
            have hMT : Fir.Wasm.Concrete.closureMatches t dispatch descriptors
                (Word32.ofUInt32 bits) fn arity fixed = .ok 0 := by
              unfold Fir.Wasm.Concrete.closureMatches
              simp only [hMdT, Bind.bind, Except.bind, pure, Except.pure, hMatchF]
              rfl
            have hRuns := closureMatches_linked_mismatch_runs (n := n) (f := f) (g := wf)
              (idx := i) (tail := tail) nodup hResMem function adapted
              (by rw [closed]; rfl) (by rw [closed]; exact found) hMT
            obtain ⟨N, hRuns⟩ := hRuns
            refine ⟨N, fun fuel hle => ?_⟩
            obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
            subst st
            exact ⟨out, b, hRun, by simpa using hOut, base,
              (closureGlobalsIdle_clearFailure idle).toPersistentState (by
                simpa [clearFailure] using hHostIdle)⟩
      | _ => simp [trap] at raw

/- A `HostedStoreRel` specialization of the arbitrary-relation return theorem. -/
theorem closureMatches_hostedStoreRel_state_return
    {n : Wasm.Module} {T : Table} {start g world0 objGlobal remGlobal : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {i takeIdx arity fixed : Nat} {fn : Lean.Name} {recycle : Bool}
    {sm : Fir.Wasm.Module} {f tfSym : Fir.Wasm.Function} {wf tfWasm : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args vs tail : List Value}
    (nodup : dispatch.toList.Nodup)
    (closed : n.imports = [])
    (function : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (hTakeIdx : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some takeIdx)
    (emittedTake : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction} (rewrite : Rewriter φ)
    (adaptedTake : FirTalos.function sm { tfSym with body := tfSym.body.map φ } = .ok tfWasm)
    (found : n.funcs[i]? = some wf)
    (foundTake : n.funcs[takeIdx]? = some tfWasm)
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (idle : ClosureGlobalsIdle T g objGlobal remGlobal a b)
    (ran : (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      { closureMatchesFn fn arity fixed with invoke := closureMatchesReuse fn arity fixed }).invoke a args = .Return vs a')
    (persistentOnMatch : ∀ bits md,
      args = [.i32 bits] → vs = [.i32 1] →
      readClosureMetadata a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    TerminatesWith {} n i b (args.reverse ++ tail)
      (fun b' out => out = vs ++ tail ∧
        HostedStoreRel n T start g world0 dispatch descriptors lowInv a' b' ∧
        ClosureAppPersistentState T g objGlobal remGlobal a' b') := by
  exact closureMatches_state_return nodup closed function adapted hTakeIdx emittedTake
    rewrite adaptedTake found foundTake rel.store rel.dispatchEq rel.descriptorsEq
    (hostedStoreRel_clear rel)
    (fun app left globals hLen hOther =>
      hostedStoreRel_setClosureApplicationState rel idle.toSeparate hLen hOther)
    idle ran persistentOnMatch

theorem closureMatches_state_walk
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {eligible : Header → Prop} {R : Store Host → Store Unit → Prop}
    {T : Table} {start g objGlobal remGlobal : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {view : Store Unit → V} {z : Shape}
    {k i takeIdx arity fixed fuel : Nat} {fn : Lean.Name} {imp : ImportDecl}
    {recycle : Bool}
    {sm : Fir.Wasm.Module} {f tfSym : Fir.Wasm.Function} {wf tfWasm : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {s s' t : Locals}
    (nodup : dispatch.toList.Nodup)
    (closed : n.imports = []) (emitted : Emitted n)
    (function : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (hTakeIdx : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some takeIdx)
    (emittedTake : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction} (rewrite : Rewriter φ)
    (adaptedTake : FirTalos.function sm { tfSym with body := tfSym.body.map φ } = .ok tfWasm)
    (found : n.funcs[i]? = some wf)
    (foundTake : n.funcs[takeIdx]? = some tfWasm)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      { (closureMatchesFn fn arity fixed) with invoke := closureMatchesReuse fn arity fixed }))
    (store : StoreView start g a b)
    (dispatchEq : a.host.closureDispatch = dispatch)
    (descriptorsEq : a.host.closureDescriptors = descriptors)
    (base : R (clearFailure a) b)
    (update : ∀ app left globals, globals.length = b.globals.globals.length →
      (∀ x, x ≠ objGlobal → x ≠ remGlobal → globals[x]? = b.globals.globals[x]?) →
      R { clearFailure a with host := { (clearFailure a).host with
          closureApplication? := app, closureRemaining := left } }
        { b with globals := { globals := globals } })
    (more : More z s t)
    (done : execOne fuel m a s (.call k) env = .Fallthrough a' s')
    (state : ClosureAppStateFor eligible T g objGlobal remGlobal a b)
    (persistentOnMatch : ∀ bits md,
      (s.values.take imp.params.length).reverse = [.i32 bits] →
      s'.values = .i32 1 :: s.values.drop imp.params.length →
      readClosureMetadata a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    ∃ b' t',
      R a' b' ∧
      ClosureAppPersistentState T g objGlobal remGlobal a' b' ∧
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
        have hHostIdle : a.host.closureRemaining = 0 := by
          obtain ⟨_, _, _, _, hIdle, _, _, _⟩ := (strict_return invoked).1.closure
          exact hIdle
        have idle : ClosureGlobalsIdle T g objGlobal remGlobal a b := by
          rcases state.state with hIdle | active
          · exact state.sep.toIdle hIdle.1
          · obtain ⟨_, _, rem, _, _, _, _, hRemNe, hCount, _⟩ := active
            have hRemNat : rem.toNat = 0 := by rw [hHostIdle] at hCount; exact hCount
            have hRemZero : rem = 0 := UInt32.toNat_inj.mp (by simpa using hRemNat)
            exact (hRemNe hRemZero).elim
        have raw := (strict_return invoked).2
        change closureMatchesReuse fn arity fixed a _ = .Return vs _ at raw
        have hVsLen : vs.length = 1 := (closureMatchesReuse_return raw).arity
        have hTakeVs : vs.take imp.results.length = vs := by
          rw [resultsLen]; exact List.take_of_length_le (Nat.le_of_eq hVsLen)
        obtain ⟨N, hTerm⟩ := closureMatches_state_return
          (tail := s.values.drop imp.params.length)
          nodup closed function adapted hTakeIdx emittedTake rewrite adaptedTake found foundTake
          store dispatchEq descriptorsEq base update idle invoked (fun bits md hArgs hVs1 hMd =>
            persistentOnMatch bits md hArgs (by simp [resultsLen, hVs1]) hMd)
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

/- A `HostedStoreRel` specialization of the arbitrary-relation walk theorem. -/
theorem closureMatches_hostedStoreRel_state_walk
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 objGlobal remGlobal : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {view : Store Unit → V} {z : Shape}
    {k i takeIdx arity fixed fuel : Nat} {fn : Lean.Name} {imp : ImportDecl}
    {recycle : Bool}
    {sm : Fir.Wasm.Module} {f tfSym : Fir.Wasm.Function} {wf tfWasm : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {s s' t : Locals}
    (nodup : dispatch.toList.Nodup)
    (closed : n.imports = []) (emitted : Emitted n)
    (function : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (hTakeIdx : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some takeIdx)
    (emittedTake : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) recycle = .ok tfSym)
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction} (rewrite : Rewriter φ)
    (adaptedTake : FirTalos.function sm { tfSym with body := tfSym.body.map φ } = .ok tfWasm)
    (found : n.funcs[i]? = some wf)
    (foundTake : n.funcs[takeIdx]? = some tfWasm)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      { (closureMatchesFn fn arity fixed) with invoke := closureMatchesReuse fn arity fixed }))
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (more : More z s t)
    (done : execOne fuel m a s (.call k) env = .Fallthrough a' s')
    (state : ClosureAppPersistentState T g objGlobal remGlobal a b)
    (persistentOnMatch : ∀ bits md,
      (s.values.take imp.params.length).reverse = [.i32 bits] →
      s'.values = .i32 1 :: s.values.drop imp.params.length →
      readClosureMetadata a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    ∃ b' t',
      HostedStoreRel n T start g world0 dispatch descriptors lowInv a' b' ∧
      ClosureAppPersistentState T g objGlobal remGlobal a' b' ∧
      More z s' t' ∧
      ∀ rest frames,
        Walk n (Quiet view (callDepth frames) b') (Quiet view (callDepth frames) b)
          ⟨b, .running t ([.call i] ++ rest), frames⟩
          ⟨b', .running t' rest, frames⟩ := by
  exact closureMatches_state_walk
    (R := HostedStoreRel n T start g world0 dispatch descriptors lowInv)
    nodup closed emitted function adapted hTakeIdx emittedTake rewrite adaptedTake
    found foundTake imported resultsLen host rel.store rel.dispatchEq rel.descriptorsEq
    (hostedStoreRel_clear rel)
    (fun app left globals hLen hOther =>
      hostedStoreRel_setClosureApplicationState rel state.sep hLen hOther)
    more done state persistentOnMatch

end FirTalos.Linking

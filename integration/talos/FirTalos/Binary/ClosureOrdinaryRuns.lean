module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.DecideLocals
public import FirTalos.Binary.HostedClosureMatches
public import FirTalos.Binary.ClosureOrdinaryBody
public import FirTalos.Binary.ClosureSharedBody
public import FirTalos.Binary.ClosureRecycleCall
public import FirTalos.Binary.LinkerClosureRead
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.Binary.HostedClosureMatches
import all FirTalos.Binary.LinkerClosureRead
import all FirTalos.Binary.ClosureOrdinaryBody

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.Wasm.Concrete.SpecHeap hiding offset
open FirTalos.Concrete FirTalos.Correctness FirTalos.Binary.Endless
open FirTalos.ResidentUnbox
open FirTalos.Binary.HelperStays (Rewriter)
open Fir.Wasm.Emit.ResidentRuntime
open private equalsConst loadFlags requireFlag liveClosureBody checkedClosureWord
  beginClosureApplication closureDescriptorApplicationBody
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (clearClosureApplication)
open Fir.Wasm.Emit.ResidentRuntime (retainClosureCaptures)
open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk
  closureHeapBody takeClosureApplicationName takeClosureApplicationFunction closureMatchFunction)
open Fir.Wasm.Emit.ResidentRuntime (offset)
open private wp_closureDescriptorBody_ordinary from FirTalos.Binary.ClosureOrdinaryBody
open private instructions_append_eq rewriter_noncall_fixed from FirTalos.Binary.HostedClosureMatches
open private closureHeader_facts closureMetadata_facts wp_closureHeapBody
  closureMatchFunction_fields closureMatchLinked_adapted closureMatch_eq_bool
  closureMatchLinkedProgram wp_closureMatchCompare
  from FirTalos.Binary.LinkerClosureRead
open FirTalos.Linking (closureHeapProgram)

/-- Rewritten take helper execution for any nonpersistent closure with a
nonzero reference count, including shared capture retains. -/
theorem takeClosureApplication_ordinary_runs_rewritten
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {objGlobal remGlobal takeIdx : Nat}
    {tfSym : Fir.Wasm.Function} {tfWasm : Wasm.Function}
    {s : MemoryState} {b : Store Unit} {bits : UInt32} {md : ClosureMetadata}
    {tail : List Value}
    {front : Nat} {mem : Mem}
    (memRel : ResidentMemoryRel s b.mem)
    (emittedTake : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) true = .ok tfSym)
    (rewrite : Rewriter φ)
    (adaptedTake : FirTalos.function sm
      { tfSym with body := tfSym.body.map φ } = .ok tfWasm)
    (notImport : n.imports[takeIdx]? = none)
    (found : n.funcs[takeIdx - n.imports.length]? = some tfWasm)
    (hMd : readClosureMetadata s dispatch descriptors (Word32.ofUInt32 bits) = .ok md)
    (hPers : md.header.persistent = false)
    (hRef : md.header.refCount ≠ 0)
    (hObjZ : b.globals.globals[objGlobal]? = some (.i32 0))
    (hRemB : ∃ v, b.globals.globals[remGlobal]? = some v)
    (hNe : objGlobal ≠ remGlobal)
    (hObjFront : objGlobal ≠ front)
    (hRemFront : remGlobal ≠ front)
    (hRecycleFixed : φ (.call (.declaration ResidentAllocator.recycleName)) =
      .call (.declaration ResidentAllocator.recycleName))
    (hRecycle : md.header.refCount = 1 →
      UInt32.ofNat (projectedCaptureCount md.captureKinds) = 0 →
      ClosureRecycleCall sm n front b bits mem)
    (hMem : md.header.refCount = 1 →
      UInt32.ofNat (projectedCaptureCount md.captureKinds) ≠ 0 →
      mem = b.mem.write32 (bits + UInt32.ofNat headerRefCountOffset) 0)
    (hShared : md.header.refCount ≠ 1 → ∀ gs : List Wasm.Value,
      ClosureRetainPlan sm n φ bits mem md.captureKinds.toList 0
        (closureSharedCountStore { b with globals := { globals := gs } }
          bits md.header.refCount)) :
    let projCount := UInt32.ofNat (projectedCaptureCount md.captureKinds)
    let b' : Store Unit :=
      if projCount == 0 then
        { b with globals := {
            globals := (b.globals.globals.set objGlobal (.i32 0)).set remGlobal (.i32 0) }, mem := mem }
      else
        { b with globals := {
            globals := (b.globals.globals.set objGlobal (.i32 bits)).set remGlobal (.i32 projCount) }, mem := mem }
    TerminatesWith {} n takeIdx b (.i32 bits :: tail)
      (fun final values => final = b' ∧ values = tail) := by
  unfold takeClosureApplicationFunction at emittedTake
  simp only [Bind.bind, Except.bind] at emittedTake
  cases hDesc : closureDescriptorApplicationBody descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) 0 true with
  | error _ => rw [hDesc] at emittedTake; cases emittedTake
  | ok descSym =>
      rw [hDesc] at emittedTake
      simp only [pure, Except.pure, Except.ok.injEq] at emittedTake
      subst tfSym
      let tfDef : Fir.Wasm.Function :=
        { name := takeClosureApplicationName
          params := #[(objectParam, AbiKind.tobject)]
          results := #[]
          locals := #[(closureRefCountLocal, AbiKind.uint32)]
          body := closureHeapBody descSym ++ [.ret] }
      let tfDefRewritten : Fir.Wasm.Function :=
        { tfDef with body := tfDef.body.map φ }
      have hAdaptedTakeRewritten : FirTalos.function sm tfDefRewritten = .ok tfWasm := by
        simpa [tfDefRewritten, tfDef] using adaptedTake
      obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
        FirTalos.Correctness.function_preserves_signature hAdaptedTakeRewritten
      have params : tfWasm.params.length = 1 := by rw [paramsEq]; rfl
      have locals_ : tfWasm.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
      have results : tfWasm.results.length = 0 := by rw [resultsEq]; rfl
      have hBodyAdapted : ∃ body, FirTalos.instructions sm tfDefRewritten []
          ((closureHeapBody descSym ++ [Fir.Wasm.Instruction.ret]).map φ) = .ok body ∧
          tfWasm.body = body ++ FirTalos.functionTerminal sm tfDefRewritten := by
        cases hI : FirTalos.instructions sm tfDefRewritten []
            ((closureHeapBody descSym ++ [Fir.Wasm.Instruction.ret]).map φ) with
        | error _ =>
            unfold FirTalos.function at hAdaptedTakeRewritten
            dsimp only [tfDefRewritten, tfDef] at hAdaptedTakeRewritten
            rw [hI] at hAdaptedTakeRewritten
            simp [Bind.bind, Except.bind] at hAdaptedTakeRewritten
        | ok body =>
            exact ⟨body, rfl,
              ResidentPrimitives.adaptedFunction_body_of_exact hAdaptedTakeRewritten hI⟩
      obtain ⟨body, hInst, hTfBody⟩ := hBodyAdapted
      have hInst' : FirTalos.instructions sm tfDefRewritten []
          ((closureHeapBody descSym).map φ ++ [Fir.Wasm.Instruction.ret]) = .ok body := by
        simpa [List.map_append, rewriter_noncall_fixed rewrite,
          FirTalos.Binary.HelperStays.CallsOne] using hInst
      obtain ⟨heapProg, retProg, hHeapInst, hRetInst, rfl⟩ := instructions_append_eq hInst'
      have hRetEq : retProg = [.ret] := by
        simp only [FirTalos.instructions, FirTalos.instruction, pure, Except.pure,
          Bind.bind, Except.bind, Except.ok.injEq] at hRetInst
        exact hRetInst.symm
      subst hRetEq
      have hObjFVar : FirTalos.findFVar? (tfDef.params.toList ++ tfDef.locals.toList)
          objectParam = some 0 := by
        simp only [tfDef]; decide_locals
      have hObjFVarRewritten : FirTalos.findFVar?
          (tfDefRewritten.params.toList ++ tfDefRewritten.locals.toList)
          objectParam = some 0 := by
        exact hObjFVar
      simp only [closureHeapBody, liveClosureBody, requireFlag, loadFlags, equalsConst,
        offset, headerKindOffset, headerFlagsOffset,
        List.map_cons, List.map_nil, rewrite.ifElse,
        rewriter_noncall_fixed rewrite, FirTalos.Binary.HelperStays.CallsOne,
        List.cons_append, List.nil_append, FirTalos.instructions, FirTalos.instruction,
        hObjFVarRewritten, Bind.bind, Except.bind, pure, Except.pure] at hHeapInst
      cases hDescProg : FirTalos.instructions sm tfDefRewritten [none, none, none, none] (descSym.map φ) with
      | error _ => rw [hDescProg] at hHeapInst; cases hHeapInst
      | ok descProg =>
          rw [hDescProg] at hHeapInst
          simp only [Except.ok.injEq] at hHeapInst
          subst heapProg
          obtain ⟨hHdr, _, hDescAt, _, _, _, _, hCapSz⟩ := closureMetadata_facts hMd
          obtain ⟨hCls, _, _, hLive, hKind, _, _, _⟩ := closureHeader_facts hHdr
          have hChecks := heapWord_checks hCls
          have hw := liveHeaderWords_of_readLiveHeader memRel hLive
          have hm := liveHeaderMem_of_readLiveHeader memRel hLive
          have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
            simp [Word32.ofUInt32]
          rw [hWordEq] at hw hm
          apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
          rw [hTfBody]
          simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
            List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.append_assoc]
          refine wp_closureHeapBody hw hChecks.2.1 hChecks.2.2 hKind ?_
          let projCount := UInt32.ofNat (projectedCaptureCount md.captureKinds)
          let b' : Store Unit :=
            if projCount == 0 then
              { b with globals := {
                  globals := (b.globals.globals.set objGlobal (.i32 0)).set remGlobal (.i32 0) }, mem := mem }
            else
              { b with globals := {
                  globals := (b.globals.globals.set objGlobal (.i32 bits)).set remGlobal (.i32 projCount) }, mem := mem }
          have hBodyWp := wp_closureDescriptorBody_ordinary rewrite
            (n := n) (index := 0) (lbls := [none, none, none, none])
            rfl rfl hDesc hDescProg (Nat.zero_le _) hDescAt hw hm hPers hRef hCapSz.symm
            hObjZ hRemB hNe hObjFront hRemFront hRecycleFixed hRecycle hMem hShared (rest := [])
            (Q := fun c => ∃ st' ps ls, c = .Fallthrough st' ⟨ps, ls, []⟩ ∧
              Wasm.wp n ([.ret] ++ FirTalos.functionTerminal sm tfDefRewritten)
                (FunctionBodyPost tfWasm (.i32 bits :: tail)
                  (fun final values => final = b' ∧ values = tail))
                st' ⟨ps, ls, []⟩ {})
            (fun pc hPC => by
              simp only [Wasm.wp_nil]
              refine ⟨_, _, _, rfl, ?_⟩
              subst hPC
              simp [b', projCount, List.cons_append, Wasm.wp_ret_cons, FunctionBodyPost,
                Wasm.Function.numParams, params, results])
          rw [List.append_nil] at hBodyWp
          exact hBodyWp


/-- A linked closure matcher executes its take helper on any matched
nonpersistent closure with a nonzero reference count. -/
theorem closureMatches_linked_ordinary_match_runs_rewritten
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {fn : Lean.Name} {arity fixed idx takeIdx objGlobal remGlobal front : Nat}
    {f tfSym : Fir.Wasm.Function} {g tfWasm : Wasm.Function}
    {s : MemoryState} {b : Store Unit} {bits : UInt32} {md : ClosureMetadata} {mem : Mem}
    {tail : List Value}
    (nodup : dispatch.toList.Nodup)
    (memRel : ResidentMemoryRel s b.mem)
    (emitted : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (hTakeIdx : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some takeIdx)
    (emittedTake : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) true = .ok tfSym)
    (rewrite : Rewriter φ)
    (adaptedTake : FirTalos.function sm
      { tfSym with body := tfSym.body.map φ } = .ok tfWasm)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some g)
    (notImportTake : n.imports[takeIdx]? = none)
    (foundTake : n.funcs[takeIdx - n.imports.length]? = some tfWasm)
    (hMd : readClosureMetadata s dispatch descriptors (Word32.ofUInt32 bits) = .ok md)
    (hMatch : (md.function == fn && md.arity == arity && md.fixed == fixed) = true)
    (hPers : md.header.persistent = false)
    (hRef : md.header.refCount ≠ 0)
    (hObjZ : b.globals.globals[objGlobal]? = some (.i32 0))
    (hRemB : ∃ v, b.globals.globals[remGlobal]? = some v)
    (hNe : objGlobal ≠ remGlobal)
    (hObjFront : objGlobal ≠ front)
    (hRemFront : remGlobal ≠ front)
    (hRecycleFixed : φ (.call (.declaration ResidentAllocator.recycleName)) =
      .call (.declaration ResidentAllocator.recycleName))
    (hRecycle : md.header.refCount = 1 →
      UInt32.ofNat (projectedCaptureCount md.captureKinds) = 0 →
      ClosureRecycleCall sm n front b bits mem)
    (hMem : md.header.refCount = 1 →
      UInt32.ofNat (projectedCaptureCount md.captureKinds) ≠ 0 →
      mem = b.mem.write32 (bits + UInt32.ofNat headerRefCountOffset) 0)
    (hShared : md.header.refCount ≠ 1 → ∀ gs : List Wasm.Value,
      ClosureRetainPlan sm n φ bits mem md.captureKinds.toList 0
        (closureSharedCountStore { b with globals := { globals := gs } }
          bits md.header.refCount)) :
    let projCount := UInt32.ofNat (projectedCaptureCount md.captureKinds)
    let b' : Store Unit :=
      if projCount == 0 then
        { b with globals := {
            globals := (b.globals.globals.set objGlobal (.i32 0)).set remGlobal (.i32 0) }, mem := mem }
      else
        { b with globals := {
            globals := (b.globals.globals.set objGlobal (.i32 bits)).set remGlobal (.i32 projCount) }, mem := mem }
    TerminatesWith {} n idx b (.i32 bits :: tail)
      (fun final values => final = b' ∧ values = .i32 1 :: tail) := by
  obtain ⟨tid, takeIdx', hFind, hT, hA, hF, hTakeIdx', hBody⟩ :=
    closureMatchLinked_adapted emitted adapted
  rw [hTakeIdx] at hTakeIdx'; cases hTakeIdx'
  obtain ⟨_, _, _, _, _, hP, hR, hL, _⟩ := closureMatchFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have params : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have locals_ : g.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq, hL]; rfl
  have results : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  obtain ⟨hHdr, hLook, _, _, _, hAr, hFx, _⟩ := closureMetadata_facts hMd
  obtain ⟨hCls, _, _, hLive, hKind, _, _, _⟩ := closureHeader_facts hHdr
  have hChecks := heapWord_checks hCls
  have hw := liveHeaderWords_of_readLiveHeader memRel hLive
  have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
    simp [Word32.ofUInt32]
  rw [hWordEq] at hw
  have hResEq : ((if md.header.aux2 = UInt32.ofNat fixed then (1 : UInt32) else 0) &&&
      ((if md.header.aux1 = UInt32.ofNat arity then (1 : UInt32) else 0) &&&
        (if md.header.aux0 = UInt32.ofNat tid then (1 : UInt32) else 0))) = 1 := by
    rw [closureMatch_eq_bool nodup hFind hLook hT hA hF hAr hFx, hMatch]
    rfl
  have hTakeRuns := takeClosureApplication_ordinary_runs_rewritten
    (tail := []) memRel emittedTake rewrite adaptedTake notImportTake foundTake
    hMd hPers hRef hObjZ hRemB hNe hObjFront hRemFront hRecycleFixed hRecycle hMem hShared
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, closureMatchLinkedProgram, closureHeapProgram, List.append_assoc]
  refine wp_closureHeapBody hw hChecks.2.1 hChecks.2.2 hKind ?_
  refine wp_closureMatchCompare hw ?_
  refine ⟨_, _, _, rfl, ?_⟩
  rw [hResEq]
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.lt_irrefl, ite_false,
    show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    ite_true, Nat.sub_self, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
    show (0 < 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    ite_true, List.getElem?_cons_zero]
  refine Wasm.wp_call_at hTakeRuns (fun st' vs' ⟨hSt', hVs'⟩ => ?_)
  subst hSt'; subst hVs'
  simp [Wasm.wp_nil, FunctionBodyPost, Wasm.Function.numParams, params, results]


end FirTalos.Linking

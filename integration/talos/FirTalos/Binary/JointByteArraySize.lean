import FirTalos.Binary.JointStringSize

/-!
# Unconditional Allocating `ByteArray.size` Entry for the Joint Table (`tableHostIn`)

Constructs a complete `HelperEntry tablePrimitives tableHostIn` for `ByteArray.size`
(`ResidentByteArray.sizeFunctionFor .trusted`) with **zero** argument conditions in `covers`:

- Takes one borrowed `ByteArray` (`p0.borrow = true`) and returns `.tobject`
  (`ImpureType.ofExpr? d.type = some .tobject`), so `tablePrimitives` and `tableHostIn`
  serve **every** live `ByteArray` that fits in 32-bit linear memory (`0 ≤ size < 2^32`).
- When `size ≤ maxImmediatePayload` (`< 2^31`): `ResidentNumeric.makeNaturalName`
  takes the immediate branch, leaves the store unchanged, and returns `2 * size + 1`.
- When `maxImmediatePayload < size` (`2^31 ≤ size < 2^32`): `makeNaturalName` calls
  `ResidentNumeric.allocateOneLimbName` → `ResidentAllocator.allocateName 40`,
  reusing an exact 40-byte released block or bumping the frontier in lockstep with
  `tableHostIn`'s `place` / `allocateIn (allocateNatural · size)`, or trapping
  cleanly in `setFrontierStore b g oomFrontierMark` on OOM.
- `retypeRaw` saves and restores scratch word 0 (`memory[0..3]`) verbatim on every
  returning path (`0 < b'.mem.pages`), and OOM traps propagate directly before `retypeRaw`.

Follows the Joint Table Team Rule: exports `HelperEntry tablePrimitives tableHostIn`
(`entry`) without adding any standalone per-family `MeetsContract` theorem.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ByteArraySize

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.Joint.StringRead
open FirTalos.Linking.Joint.StringSize
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.LinkerStringRead FirTalos.Binary.StringReadContract
open FirTalos.Binary.StringReadContractAll FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw (run_trap_of_wp_closed)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Resident.Reuse (pagesFor)
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok linkModule_runs
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps applyStepsPlanned applyPersistentPlan isTailCallStep
  requiresMaterializedBodies helperTailCalls from Fir.Wasm.Emit.ResidentLinker
open private sourceParam sizeLocal rawLocal savedScratchLocal taggedResultLocal u32
  from Fir.Wasm.Emit.ResidentByteArray
open private decodePhysicalLanes_singleton decodePhysicalLane_word32
  from FirTalos.Binary.LinkerStringRead
open private terminatesWith_mono numericAvailable_installs_naturalDeps numericNaturalDeps_invariants
  splitList allocateIn_cursor_of_spec externalFn_trap_exhausted_decomp leafHostIn_decomp
  replaceRuntime_applyExternal_eq replaceRuntime_applyExternal_still
  hostedServices_observe_typedTarget_none u32_nat_high_zero
  from FirTalos.Binary.JointStringSize

/-! ## Section 1: Declarations, signatures, and `Served tablePrimitives tableHostIn` -/

def ByteArraySizeOwn (n : Name) : Prop := n = ``ByteArray.size

/-- Signature-only typing predicate for `ByteArray.size` returning `.tobject`
(zero conditions on call arguments). -/
def ByteArraySizeTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``ByteArray.size ∧
  ∃ d attr p0,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0] ∧ p0.borrow = true ∧
    ImpureType.ofExpr? d.type = some .tobject

/-- Unconditional `tablePrimitives` totality for `ByteArray.size` with `.tobject` return
type (covering both immediate `< 2^31` and heap-allocated `≥ 2^31`). -/
theorem byteArraySize_total {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (w : Nat)
    (t : ByteArraySizeTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) :
    ∃ v h', tablePrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨hName, d, attr, p0, found, ext, _, ps, hB0, hRet⟩ := t
  obtain ⟨_, d', found', ext', params, result, io, mode, _, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have hPriv : q.publicIO = false := by
    rw [← io]; exact prog.priv q.name d found attr ext
  have hMode : q.resultMode = .owned := by
    have hM := (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found
    rw [← mode, hM, hName]; rfl
  have hRes : q.result = .tobject := Option.some.inj (result.symm.trans hRet)
  have hPs : q.params = #[p0] := params.trans ps
  have hSz : q.args.size = 1 := by
    have h := (Spec.RC.bindParams_typed bound).1
    rw [hPs] at h
    simpa using h.symm
  obtain ⟨v0, hArgs⟩ : ∃ v0, q.args = #[v0] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hSz
    | cons a l1 =>
      cases l1 with
      | nil => exact ⟨a, Array.toList_inj.mp (by simpa using hL)⟩
      | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSz
  unfold Spec.Request.typed at typed
  rw [hName, hPriv, hArgs] at typed
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes] at typed
  have hAdm0 : Spec.ArgType.admits h v0 .bytes = true := by
    have hAll := typed.1.2
    change ([Spec.ArgType.bytes].zip [v0]).all (fun (t, v) => t.admits h v) = true at hAll
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true] at hAll
    exact hAll
  obtain ⟨l, c, ba, rfl, hCell, hObj⟩ :
      ∃ l c ba, v0 = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .byteArray ba := by
    cases v0 with
    | object ov =>
      cases ov with
      | heap l =>
        simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm0
        cases hC : h[l]? with
        | none => rw [hC] at hAdm0; cases hAdm0
        | some c =>
          rw [hC] at hAdm0; dsimp only at hAdm0
          cases hO : c.object with
          | byteArray ba => exact ⟨l, c, ba, rfl, hC, hO⟩
          | _ => rw [hO] at hAdm0; cases hAdm0
      | tagged _ _ => cases hAdm0
    | scalar _ | erased => cases hAdm0
  have hLiveL : Spec.LiveAt h l :=
    live l (.root (v := .object (.heap l)) (by rw [hArgs]; simp) rfl)
  obtain ⟨c', hCell', hCLive⟩ := hLiveL
  rw [hCell] at hCell'; cases hCell'
  cases c with
  | mk obj rc pers frz liveFlag =>
    simp only at hObj hCLive
    subst hObj; subst hCLive
    have hLent : allLent q.params q.args = true := by
      simp [allLent, hPs, hArgs, hB0]
    have hCont : contents h q.args = some [.leaf (.byteArray ba)] := by
      simp [contents, hArgs, content, hCell, isLeaf]
    have hNotArr : isArrayRead q.name = false := by rw [hName]; rfl
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.byteArray ba)]) = some (Leaf.give ba.size) := by
      rw [hName]
      change fn1 ByteArray.size [.leaf (.byteArray ba)] = some (Leaf.give ba.size)
      simp [fn1, fn1?, Leaf.read]
    have hObjMatch : (build h (Leaf.give ba.size)).2.matchesType .tobject = true := by
      unfold Leaf.give instLeafNat; dsimp only; split <;> rfl
    refine ⟨(build h (Leaf.give ba.size)).2, (build h (Leaf.give ba.size)).1, ?_⟩
    simp only [tablePrimitives, Contract.Primitives.select, hNotArr, Bool.false_eq_true, ↓reduceIte]
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    unfold leafMeaning
    simp [hLent, hMode, hCont, hTab, Leaf.allowed, hRes, hObjMatch,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]

/-- Complete unconditional `Served` proof over `tableHostIn` for `ByteArray.size`. -/
theorem byteArraySize_served : Served tablePrimitives tableHostIn ByteArraySizeTyped :=
  .released fun w prog t wf typed live _ => byteArraySize_total prog w t wf typed live

/-! ## Section 2: Linker installation (`byteArraySizeInstalled`) and `numericNaturalDeps` shipping -/

/-- Complete `HelperInstalled` for `ByteArray.size` over `closedApplicationAvailablePolicy`. -/
def byteArraySizeInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ ByteArraySizeOwn n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ ByteArraySizeOwn n ∧
        p = [.call (.declaration byteArraySizeTrusted.name)] ∧ fs = [byteArraySizeTrusted]) :=
  .of_steps NoCheckedByteArrayStep (fun _ _ _ => True) noCheckedByteArrayStep_invariant (fun _ => .any)
    (fun ok install front => ⟨noCheckedByteArrayStep_start ok install front, trivial⟩)
    (by
      rintro source _ ⟨n, rfl, hOwn⟩ s nc light ss m out ready run
      rw [ByteArraySizeOwn] at hOwn; subst hOwn
      have hNoChecked : s ≠ .byteArraysAvailable := ready s (by simp)
      rcases byteArraySize_step_installs nc hNoChecked light run with hId | ⟨hRoot, hSl⟩
      · refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hId i f at_
        exact ⟨g, there, (slot cells).2⟩
      · refine ⟨_, .inr ⟨[byteArraySizeTrusted], ⟨``ByteArray.size, rfl, rfl, rfl, rfl⟩,
          by simpa using hRoot, by simp [Calls, CallsOne]⟩, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hSl i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (by rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl⟩ _ there; exact there _ rfl)

private theorem steps_numericNaturalDeps_rooted (steps : List ResidentLinker.Step)
    (light : ∀ s ∈ steps, isTailCallStep s = false) :
    ∀ {m out : FwModule}, applySteps false steps m = .ok out →
      ∀ pre post, steps = pre ++ .numericAvailable :: post →
      ∀ d ∈ numericNaturalDeps, Rooted out.functions d := by
  induction steps with
  | nil => intro m out ok pre _ hEq; cases pre <;> simp at hEq
  | cons s xs ih =>
    intro m out ok pre post hEq d hd
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have lightRest : ∀ t ∈ xs, isTailCallStep t = false := fun t ht => light t (List.mem_cons_of_mem s ht)
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hR := numericAvailable_installs_naturalDeps first d hd
      have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨lightRest t mem, fun _ h => h.elim⟩) a out rest
      exact hR.next track.stay track.names
    | cons p0 pre' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact ih lightRest rest pre' post rfl d hd

private theorem planned_numericNaturalDeps_rooted (k : Nat) (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) {m out : FwModule},
      (∀ s ∈ pending, isTailCallStep s = false) →
      applyStepsPlanned k steps pending m = .ok out →
      (∀ pre post, pending.toList ++ steps = pre ++ .numericAvailable :: post →
        ∀ d ∈ numericNaturalDeps, Rooted out.functions d) ∧
      ((∀ d ∈ numericNaturalDeps, Rooted m.functions d) →
        ∀ d ∈ numericNaturalDeps, Rooted out.functions d) := by
  have batchRoot : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) → applyPersistentPlan xs a = .ok b →
      (∀ d ∈ numericNaturalDeps, Rooted a.functions d) →
      ∀ d ∈ numericNaturalDeps, Rooted b.functions d := by
    intro xs a b light ok hR d hd
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact hR d hd
    · exact plan_keeps_rooted r light (hR d hd)
  have batchInstall : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule} {pre post},
      (∀ s ∈ xs, isTailCallStep s = false) →
      xs.toList = pre ++ .numericAvailable :: post →
      applyPersistentPlan xs a = .ok b →
      ∀ d ∈ numericNaturalDeps, Rooted b.functions d := by
    intro xs a b pre post light hEq ok d hd
    rcases persistentPlan xs a b ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil] at hEq; cases pre <;> cases hEq
    · exact plan_rooted_of_probe_local r light
        (steps_numericNaturalDeps_rooted xs.toList (fun s hs => light s (by simpa using hs)) r.steps pre post hEq d hd)
  induction steps with
  | nil =>
    intro pending m out light ok
    rw [applyStepsPlanned] at ok
    exact ⟨fun pre post hEq => batchInstall light (by simpa using hEq) ok, fun hR => batchRoot light ok hR⟩
  | cons s xs ih =>
    intro pending m out light ok
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨ihI, ihK⟩ := ih #[] (by simp) run
      have hTailKeep : (∀ d ∈ numericNaturalDeps, Rooted a.functions d) →
          ∀ d ∈ numericNaturalDeps, Rooted (helperTailCalls k a).functions d := fun hR d hd =>
        (tails_stage (G := fun _ _ _ => False) (D := fun _ => False) k a).roots d (hR d hd)
      refine ⟨?_, fun hR => ihK (hTailKeep (batchRoot light first hR))⟩
      intro pre post hEq
      rcases splitList hEq with ⟨pre1, post1, hPend, _⟩ | ⟨pre2, rfl, hTailEq⟩
      · exact ihK (hTailKeep (batchInstall light hPend first))
      · cases pre2 with
        | nil => simp only [List.nil_append, List.cons.injEq] at hTailEq; obtain ⟨rfl, _⟩ := hTailEq; simp [isTailCallStep] at hTail
        | cons s0 pre2' =>
          simp only [List.cons_append, List.cons.injEq] at hTailEq
          obtain ⟨rfl, hXs⟩ := hTailEq
          exact ihI pre2' post (by simpa using hXs)
    · split at ok
      · next plain mat =>
        have hCache : s = .cacheSets := by
          cases s <;> simp [isTailCallStep, requiresMaterializedBodies] at plain mat ⊢
        subst hCache
        obtain ⟨a, first, rest⟩ := bind_ok ok
        obtain ⟨b, second, run⟩ := bind_ok rest
        obtain ⟨ihI, ihK⟩ := ih #[] (by simp) run
        have hCacheKeep : (∀ d ∈ numericNaturalDeps, Rooted a.functions d) →
            ∀ d ∈ numericNaturalDeps, Rooted b.functions d := by
          intro hR d hd
          have hSteps : applySteps false [.cacheSets] a = .ok b := by rw [applySteps, second]; rfl
          have track := steps_track (W := fun _ => False) [.cacheSets]
            (fun t ht => ⟨by rw [List.mem_singleton.mp ht]; rfl, fun _ x => x.elim⟩) a b hSteps
          exact (hR d hd).next track.stay track.names
        refine ⟨?_, fun hR => ihK (hCacheKeep (batchRoot light first hR))⟩
        intro pre post hEq
        rcases splitList hEq with ⟨pre1, post1, hPend, _⟩ | ⟨pre2, rfl, hTailEq⟩
        · exact ihK (hCacheKeep (batchInstall light hPend first))
        · cases pre2 with
          | nil => simp only [List.nil_append, List.cons.injEq] at hTailEq; cases hTailEq.1
          | cons s0 pre2' =>
            simp only [List.cons_append, List.cons.injEq] at hTailEq
            obtain ⟨rfl, hXs⟩ := hTailEq
            exact ihI pre2' post (by simpa using hXs)
      · next plain _ =>
        have hPush : (pending.push s).toList ++ xs = pending.toList ++ s :: xs := by
          simp [List.append_assoc]
        have lightPush : ∀ t ∈ pending.push s, isTailCallStep t = false := by
          intro t ht
          rcases Array.mem_push.mp ht with ht | rfl
          · exact light t ht
          · simpa using plain
        obtain ⟨ihI, ihK⟩ := ih (pending.push s) lightPush ok
        exact ⟨fun pre post hEq => ihI pre post (hPush.trans hEq), ihK⟩

/-- Every compiled artifact ships `numericNaturalDeps` (`makeNatural` and `allocateOneLimb`)
intact (`Kept`) in `art.linked.functions`. -/
theorem compiled_numericNaturalDeps_kept {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact}
    (compiled : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions numericNaturalDeps := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link compiled
  unfold ResidentPanicReport.link at link
  obtain ⟨⟨p, d'⟩, _, link⟩ := bind_ok link
  dsimp only at link
  obtain ⟨lMod, hLink, link⟩ := bind_ok link
  obtain ⟨rMod, hRes, link⟩ := bind_ok link
  cases link
  have hLink' : ResidentLinker.linkModule { ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName) with
      publicExports := (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
        (entries.map Fir.Wasm.Symbol.binaryName)).publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok lMod := by
    revert hLink
    cases ResidentLinker.linkModule _ p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  obtain ⟨s, x, _, hSteps, hEnding⟩ := linkModule_runs rfl hLink'
  have hSplitNum : (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      (ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
      .numericAvailable ::
      [.bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
       .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
       .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable, .stringLiterals,
       .fallbacksAvailable, .directSelfTailCallsAvailable] := by
    simp [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.closedApplicationFamilySteps,
      Array.toList_append]
  have hRootNum := (planned_numericNaturalDeps_rooted s.functions.size _ #[] (by simp) hSteps).1
    _ _ (by simpa using hSplitNum)
  obtain ⟨ρ, moves, _⟩ := FirTalos.Linker.last_places hEnding
  intro u hu there
  have hInv := numericNaturalDeps_invariants u hu
  obtain ⟨g, memG, sameG⟩ := (hRootNum u hu).here
  have back : ∃ h ∈ lMod.functions, h.name = u.name := by
    obtain ⟨g1, mem1, eq1⟩ := there
    obtain ⟨h1, memH1, eqH1⟩ := reserveRange_names hRes mem1
    rcases installBounds_names memH1 with bad | ⟨k1, memK1, eqK1⟩
    · exact absurd ((eq1.symm.trans eqH1.symm).trans bad) hInv.free.2.1
    · exact ⟨k1, memK1, eqK1.trans (eqH1.trans eq1)⟩
  obtain ⟨h1, memH1, eqH1⟩ := back
  have atL := moves g memG ⟨h1, memH1, eqH1.trans sameG.name.symm⟩
  have atOut := reserveRange_keeps hRes
    (installBounds_keeps _ _ atL (by show Linker.Free g.name; rw [sameG.name]; exact hInv.free))
    (by show g.name ≠ ResidentAllocator.rewindName; rw [sameG.name]; exact hInv.free.1)
  exact ⟨_, atOut, sameG.name, sameG.params, sameG.results, sameG.locals,
    by dsimp only; rw [sameG.body, hInv.still ρ]⟩

/-! ## Section 3: OOM runner for `byteArraySizeTrusted` -/

/-- When `makeNatural` OOM-traps, `byteArraySizeTrusted` traps directly before `retypeRaw`. -/
theorem byteArraySize_trusted_oom_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx mkIdx : Nat} {s : MemoryState} {b bTrap : Store Unit}
    {addr : Word32} {hdr : Header} {msg : String} {tail : List Wasm.Value}
    (hClosed : nMod.imports = [])
    (memRel : ResidentMemoryRel s b.mem)
    (same : Same byteArraySizeTrusted actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hMkIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mkIdx)
    (hRead : s.readLiveHeader addr = .ok hdr)
    (hMkOom : ∃ N, ∀ fuel ≥ N, Wasm.run fuel nMod mkIdx b [.i32 0, .i32 hdr.aux1] {} = .Trap bTrap msg)
    (found : nMod.funcs[fnIdx]? = some adapted) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail) {} = .Trap bTrap msg := by
  have hBodySpec : FirTalos.instructions sm byteArraySizeTrusted [] byteArraySizeTrusted.body =
      .ok [.localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 1,
           .localGet 1, .const 0, .call mkIdx,
           .localSet 2, .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .const 0, .load32 0, .localSet 4,
           .const 0, .localGet 3, .store32 0,
           .localGet 4, .ret] := by
    have hSrc : FirTalos.findFVar? (byteArraySizeTrusted.params.toList ++ byteArraySizeTrusted.locals.toList) sourceParam = some 0 := by decide
    have hSz : FirTalos.findFVar? (byteArraySizeTrusted.params.toList ++ byteArraySizeTrusted.locals.toList) sizeLocal = some 1 := by decide
    have hRaw : FirTalos.findFVar? (byteArraySizeTrusted.params.toList ++ byteArraySizeTrusted.locals.toList) rawLocal = some 2 := by decide
    have hSav : FirTalos.findFVar? (byteArraySizeTrusted.params.toList ++ byteArraySizeTrusted.locals.toList) savedScratchLocal = some 3 := by decide
    have hTag : FirTalos.findFVar? (byteArraySizeTrusted.params.toList ++ byteArraySizeTrusted.locals.toList) taggedResultLocal = some 4 := by decide
    have hBodyRaw : byteArraySizeTrusted.body =
        [.localGet sourceParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet sizeLocal,
         .localGet sizeLocal, .i32Const .uint32 0, .call (.declaration ResidentNumeric.makeNaturalName),
         .localSet rawLocal, .i32Const .uint32 0, .i32Load .uint32 0, .localSet savedScratchLocal,
         .i32Const .uint32 0, .localGet rawLocal, .i32Store .uint32 0,
         .i32Const .uint32 0, .i32Load .tagged 0, .localSet taggedResultLocal,
         .i32Const .uint32 0, .localGet savedScratchLocal, .i32Store .uint32 0,
         .localGet taggedResultLocal, .ret] := rfl
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hSrc, hSz, hRaw, hSav, hTag,
      hMkIdx, u32, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  have hHdr := fullHeaderMem_of_readLiveHeader memRel hRead
  have hBnd := hHdr.bound
  have hAux1Off : (UInt32.ofNat headerAux1Offset).toNat = 20 := rfl
  obtain ⟨Nmk, hNmk⟩ := hMkOom
  refine run_trap_of_wp_closed hClosed found ?_
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right (by rw [hAux1Off]; unfold headerBytes wasmPageBytes at hBnd; omega), hHdr.aux1]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((1 : Nat) < 1) by decide, show (1 : Nat) < 5 by decide, ↓reduceIte,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, Wasm.wp_const_cons]
  unfold Wasm.wp
  refine ⟨Nmk + 1, fun fuel hFuel => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [Wasm.exec_call_cons, hNmk f (by omega)]

/-! ## Section 4: Complete `Operates tableHostIn` for `ByteArray.size` -/

private theorem byteArray_from_typedCall_arg {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {lv : LaneValue} {v : Spec.Value .bits32}
    {ba : ByteArray}
    (rel : HeapRel tables h s am)
    (alive : LiveValue h v)
    (valRel : SpecValueRel am (ConcreteValue.ofLaneValue lv) v)
    (hContent : content h v = some (.leaf (.byteArray ba))) :
    ∃ (addr : Word32) (loc : Spec.Location) (cell : Spec.HeapCell .bits32) (hdr : Header),
      lv = .word32 addr ∧ v = .object (.heap loc) ∧ am loc = some addr ∧
      h[loc]? = some cell ∧ cell.live = true ∧ cell.object = .byteArray ba ∧
      s.readLiveHeader addr = .ok hdr ∧
      SpecRcRel hdr cell ∧ ObjectRel tables s am addr hdr cell := by
  cases v with
  | erased | scalar _ => simp [content] at hContent
  | object ref =>
    cases ref with
    | tagged _ _ => simp [content] at hContent
    | heap loc =>
      generalize hCv : ConcreteValue.ofLaneValue lv = cv at valRel
      cases valRel with
      | heap _ addr map _ =>
        have hLv : lv = .word32 addr := by
          cases lv with
          | word32 w => cases hCv; rfl
          | word64 _ | float32Bits _ | float64Bits _ => simp [ConcreteValue.ofLaneValue] at hCv
        obtain ⟨cell, cellAt, isLive⟩ := alive loc rfl
        simp only [content, cellAt, Option.bind_eq_bind, Option.bind_some, isLive, Bool.true_and] at hContent
        have hObj : cell.object = .byteArray ba := by
          cases hO : cell.object <;> simp [hO, isLeaf] at hContent
          exact congrArg Spec.HeapObject.byteArray hContent
        obtain ⟨addr', map', _, hdr, readHdr, _, rcRel, objRel⟩ := rel.live loc cell cellAt isLive
        cases map.symm.trans map'
        exact ⟨addr, loc, cell, hdr, hLv, rfl, map, cellAt, isLive, hObj, readHdr, rcRel, objRel⟩

/-- Complete `Operates` proof for `ByteArray.size` over `tableHostIn`
(covering immediate `< 2^31`, reuse/bump allocation `2^31 ≤ size < 2^32`,
and bounded/observing OOM in one proof). -/
theorem byteArraySizeOperates :
    Operates tableHostIn (fun m t => ∃ n, t = .declaration n ∧ ByteArraySizeTyped m n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ ByteArraySizeOwn n ∧
        p = [.call (.declaration byteArraySizeTrusted.name)] ∧ fs = [byteArraySizeTrusted])
      (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved _ nMod T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  have key : row.key = .external nm := by
    have eq : targetOf art.source row = .declaration nm := eq
    unfold targetOf at eq
    split at eq
    · next k => cases eq; exact k
    · cases eq
  have teq : t = .declaration nm := eq
  rw [teq] at made
  obtain ⟨_, e, hOwn, call, rfl⟩ := made
  cases e
  rw [ByteArraySizeOwn] at hOwn; subst hOwn
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨kFn, adapted, atIndex, memK, eqK, hAdapt, hFunc⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨_, there, move⟩ := moved byteArraySizeTrusted (by simp) ⟨kFn, memK, eqK⟩
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move byteArraySizeTrusted_invariants.still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨_, decl, attr, p0, found, ext, notPanic, ps, hB0, hRet⟩ := typed
  have hOrd := ordinaryExternalImport_of_tobject (l := l) site.program site.compiled site.imports
    found ext notPanic hRet
  have hResSz := hOrd.1 row orig key
  obtain ⟨rKind, hResEq⟩ : ∃ rKind, row.signature.results = #[rKind] := by
    cases hR : row.signature.results.toList with
    | nil =>
      have : row.signature.results.size = 0 := by simpa using congrArg List.length hR
      omega
    | cons rk tl =>
      cases tl with
      | nil => exact ⟨rk, Array.toList_inj.mp (by simpa using hR)⟩
      | cons _ _ =>
        have : row.signature.results.size ≥ 2 := by
          have := congrArg List.length hR; simp at this; omega
        omega
  obtain ⟨types, hTypes, _, hHostAt⟩ := resolveHostsIn_external_at site.resolved orig key hResEq
  let extOp : ExternalOperation := {
    name := ``ByteArray.size
    signature := row.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hIsOrd : extOp.isPanicCore = false := hOrd.2 row types orig key hTypes
  have hClosed : nMod.imports = [] := by simp [nMod, translated, site.bytes.closed]
  have hEmitted : FirTalos.ExecSteps.Emitted nMod := translated_emitted site.bytes
  have hMem32 : nMod.memIs64 = false := by
    simp [nMod, translated, Wasm.Module.memIs64, site.frontier.memory]
  have hImpResLen : imp.results.length = 1 := by
    obtain ⟨srcImp', srcAt', _, _, hRes⟩ := FirTalos.Linking.import_of_adapted_at at_
    cases orig.symm.trans srcAt'
    simpa [hResEq] using hRes
  obtain ⟨impl, hEnvAt, hModeRet, hModeTrap⟩ := mode.row hHostAt
  obtain ⟨allocIdx, allocFn, hAllocCall, _, hAllocAdapt, hAllocFound⟩ :=
    decoded_func_of_mem site.bytes site.frontier.allocator
  have hAllocNotImp : nMod.imports[allocIdx]? = none := by rw [hClosed]; rfl
  have hAllocFound' : nMod.funcs[allocIdx - nMod.imports.length]? = some allocFn := by
    rw [hClosed, List.length_nil, Nat.sub_zero]; exact hAllocFound
  have hKept := compiled_numericNaturalDeps_kept site.compiled
  obtain ⟨mkIdx, hMkIdx⟩ :=
    callIndex_of_same_contains (callee := ResidentNumeric.makeNaturalName) same hAdapt (by decide)
  obtain ⟨acMk, adMk, sameMk, hAdaptMk, hFuncMk⟩ :=
    kept_func_at (f := ResidentNumeric.makeNaturalFunction) site.bytes hKept
      (by simp [numericNaturalDeps]) hMkIdx
  obtain ⟨oneIdx, hOneIdx⟩ :=
    callIndex_of_same_contains (callee := ResidentNumeric.allocateOneLimbName) sameMk hAdaptMk (by decide)
  obtain ⟨acOne, adOne, sameOne, hAdaptOne, hFuncOne⟩ :=
    kept_func_at (f := ResidentNumeric.allocateOneLimbFunction) site.bytes hKept
      (by simp [numericNaturalDeps]) hOneIdx
  have hMkExact : FirTalos.function art.linked ResidentNumeric.makeNaturalFunction = .ok adMk :=
    makeNatural_adapt_of_same sameMk hAdaptMk
  have hOneExact : FirTalos.function art.linked ResidentNumeric.allocateOneLimbFunction = .ok adOne :=
    allocateOneLimb_adapt_of_same sameOne hAdaptOne
  have hNotArr : isArrayRead ``ByteArray.size = false := rfl
  -- Helper: extract ByteArray + live header from `TypedCall`
  have extractByteArray : ∀ {a : Store Host} {b : Store Unit} {args : List Wasm.Value}
      {lanes : List LaneValue},
      R a b →
      decodePhysicalLanes 0 extOp.signature.params.toList args = .ok lanes →
      TypedCall mod tables ``ByteArray.size (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap →
      ∃ (ba : ByteArray) (addr : Word32) (hdr : Header) (tM : MemoryState),
        args = [.i32 (UInt32.ofNat addr.value)] ∧
        ResidentMemoryRel tM b.mem ∧
        tM.readLiveHeader addr = .ok hdr ∧
        hdr.aux1.toNat = ba.size ∧
        ba.size < UInt32.size ∧
        contentsAt a.host.runtime.heap decl.params (lanes.toArray.map ConcreteValue.ofLaneValue) =
          some [.leaf (.byteArray ba)] := by
    intro a b args lanes rel hDec hTC
    obtain ⟨qSpec, hSpec, am, hQName, hWf, hTypedQ, hLiveQ, hMemRel, hVals⟩ := hTC
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, hIoQ, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases Option.some.inj (found.symm.trans hFindWf)
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveQ mem) hBind hVals
    have hSzQ : qSpec.args.size = 1 := by
      have h := (Spec.RC.bindParams_typed hBind).1
      rw [hParamsWf, ps] at h
      simpa using h.symm
    obtain ⟨v0, hQArr⟩ : ∃ v0, qSpec.args = #[v0] := by
      cases hL : qSpec.args.toList with
      | nil => simp [Array.size_eq_length_toList, hL] at hSzQ
      | cons x l1 =>
        cases l1 with
        | nil => exact ⟨x, Array.toList_inj.mp (by simpa using hL)⟩
        | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSzQ
    have hPrivQ : qSpec.publicIO = false := by
      rw [← hIoQ, ← hQName]; exact site.program.priv ``ByteArray.size decl found attr ext
    have hAdm0 : Spec.ArgType.admits hSpec v0 .bytes = true := by
      unfold Spec.Request.typed at hTypedQ
      rw [← hQName, hPrivQ, hQArr] at hTypedQ
      simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes] at hTypedQ
      have hAll := hTypedQ.1.2
      change ([Spec.ArgType.bytes].zip [v0]).all (fun (t, v) => t.admits hSpec v) = true at hAll
      simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true] at hAll
      exact hAll
    obtain ⟨loc0, c0, ba, rfl, hCell0, hObj0⟩ :
        ∃ loc0 c0 ba, v0 = .object (.heap loc0) ∧ hSpec[loc0]? = some c0 ∧ c0.object = .byteArray ba := by
      cases v0 with
      | object ov =>
        cases ov with
        | heap loc0 =>
          simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm0
          cases hC : hSpec[loc0]? with
          | none => rw [hC] at hAdm0; cases hAdm0
          | some c0 =>
            rw [hC] at hAdm0; dsimp only at hAdm0
            cases hO : c0.object with
            | byteArray ba => exact ⟨loc0, c0, ba, rfl, hC, hO⟩
            | _ => rw [hO] at hAdm0; cases hAdm0
        | tagged _ _ => cases hAdm0
      | scalar _ | erased => cases hAdm0
    have hLanesLen : lanes.length = 1 := by
      have h := hVals.1; rw [hQArr] at h; simpa using h
    obtain ⟨l0, rfl⟩ : ∃ l0, lanes = [l0] := by
      match lanes with
      | [l0] => exact ⟨l0, rfl⟩
      | [] | _ :: _ :: _ => simp at hLanesLen
    obtain ⟨k0, a0, _, hArgsEq, hDec0⟩ := decodePhysicalLanes_singleton hDec
    subst hArgsEq
    have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) (.object (.heap loc0)) := by
      have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
    have hAlive0 : LiveValue hSpec (.object (.heap loc0)) :=
      LiveArgs.value hLiveQ (by rw [hQArr]; simp)
    have hLive0 : c0.live = true := by
      obtain ⟨c', hAt', hL'⟩ := hAlive0 loc0 rfl
      rw [hCell0] at hAt'; cases hAt'; exact hL'
    have hCont0 : content hSpec (.object (.heap loc0)) = some (.leaf (.byteArray ba)) := by
      simp [content, hCell0, hObj0, hLive0, isLeaf]
    have hContAt : contentsAt a.host.runtime.heap decl.params
        ([l0].toArray.map ConcreteValue.ofLaneValue) = some [.leaf (.byteArray ba)] := by
      have h1 := hSameArgs.1
      rw [hParamsWf] at h1
      rw [h1]
      simp [contents, hQArr, hCont0]
    obtain ⟨tM, hMemT, hMirr⟩ := (store.reading.store rel).memory
    have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
    obtain ⟨addr, loc, cell, hdr, rfl, _, _, _, _, objC, readT, _, objRel⟩ :=
      byteArray_from_typedCall_arg hHeapT hAlive0 hVal0 hCont0
    have hA0 : a0 = .i32 (UInt32.ofNat addr.value) := decodePhysicalLane_word32 hDec0
    subst hA0
    simp only [ObjectRel, objC] at objRel
    have hAux1 : hdr.aux1.toNat = ba.size := objRel.2.2.1
    have hLenLt : ba.size < UInt32.size := by
      rw [← hAux1]; exact hdr.aux1.toNat_lt
    exact ⟨ba, addr, hdr, tM, rfl, hMemT, readT, hAux1, hLenLt, hContAt⟩
  refine operation_helper hClosed hEmitted hFunc at_ hEnvAt ?_ ?_
  · -- Returns branch
    intro a a' b args vs tail rel ran
    obtain ⟨wrapped, resource⟩ := hModeRet rel ran
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hIsOrd wrapped
    have hTC : TypedCall mod tables ``ByteArray.size
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
      by_contra hNot
      dsimp only [extOp] at hTgt
      rw [typedTarget, ite_eq_right hNot] at hTgt
      cases hTgt
    have hHostOk : tableHostIn mod ``ByteArray.size
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
        .ok res mem' w' ev := by
      dsimp only [extOp] at hTgt
      rw [typedTarget, ite_eq_left hTC] at hTgt
      exact hTgt
    obtain ⟨ba, addr, hdr, tM, rfl, hMemT, readT, hAux1, hLenLt, hContAt⟩ :=
      extractByteArray rel hDec hTC
    have hLeafOk : leafHostIn mod scalarTable ``ByteArray.size
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
        .ok res mem' w' ev := by
      simpa [tableHostIn, hNotArr] using hHostOk
    obtain ⟨d1, cArgs, cRes, hFind1, _, _, hCA1, hTbl1, _, _, hAns1⟩ :=
      leafHostIn_decomp (by intro r hEq; rw [hEq] at hLeafOk; cases hLeafOk)
    cases Option.some.inj (found.symm.trans hFind1)
    rw [hContAt] at hCA1; cases hCA1
    have hCResEq : cRes = Leaf.give ba.size := by
      change fn1 ByteArray.size [.leaf (.byteArray ba)] = some cRes at hTbl1
      simp only [fn1, fn1?, Leaf.read, Bind.bind, Option.bind, pure, Option.some.injEq] at hTbl1
      exact hTbl1.symm
    rw [hCResEq] at hAns1
    rw [hAns1] at hLeafOk
    have hPages := zero_lt_pages_of_readLiveHeader hMemT readT
    by_cases hSmall : ba.size ≤ maxImmediatePayload
    · -- Immediate `< 2^31`
      have hSmallT : ba.size ≤ WordSize.bits32.maxTaggedPayload := hSmall
      have hGiveImm : Leaf.give ba.size = .tagged ba.size hSmallT := by
        unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_left hSmallT
      rw [hGiveImm] at hLeafOk
      simp only [answerIn, answer, TargetReply.ok.injEq] at hLeafOk
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hLeafOk
      have hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b (.i32 0 :: .i32 hdr.aux1 :: st)
          (fun final values => final = b ∧
            values = .i32 (UInt32.ofNat (2 * hdr.aux1.toNat + 1)) :: st) :=
        fun st => makeNaturalImmediate_of_same sameMk hAdaptMk
          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncMk) (by rw [hAux1]; exact hSmall)
      have hRuns := byteArraySize_trusted_runs_any (tail := tail) hMemT hPages same hAdapt
        hMkIdx readT hMkRuns (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
      have hPostRel : R a' b := by
        rw [hA', replaceRuntime_applyExternal_still]
        refine store.silent rel ?_
        exact hostedServices_observe_typedTarget_none hIsOrd hTgt
      refine .inl (terminatesWith_mono hRuns ?_)
      rintro final values ⟨rfl, rfl⟩
      refine ⟨?_, hPostRel⟩
      simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
        List.nil_append, ConcreteValue.toLaneValue, physicalOfLane, Word32.encodeImmediate,
        hAux1, Nat.mul_comm 2 ba.size]
    · -- Allocating 1-limb Natural (`2^31 ≤ ba.size < 2^32`)
      have hLarge : maxImmediatePayload < ba.size := Nat.lt_of_not_le hSmall
      have hGiveLeaf : Leaf.give ba.size = .leaf (.natural ba.size) := by
        unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_right hSmall
      rw [hGiveLeaf] at hLeafOk
      unfold answerIn Primitives.place at hLeafOk
      have hAllocLeafEq : (allocateLeaf · (.natural ba.size)) = (allocateNatural · ba.size) := rfl
      rw [hAllocLeafEq] at hLeafOk
      cases hHostAlloc : allocateIn (allocateNatural · ba.size)
          a.host.runtime.heap.released a.host.runtime.heap with
      | error _ =>
        rw [hHostAlloc] at hLeafOk
        dsimp only at hLeafOk; split at hLeafOk <;> cases hLeafOk
      | ok triple =>
        obtain ⟨sHost, restHost, addrHost⟩ := triple
        rw [hHostAlloc] at hLeafOk
        simp only [TargetReply.ok.injEq] at hLeafOk
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hLeafOk
        have hLt64 : ba.size < UInt64.size := by
          have : UInt32.size = 4294967296 := rfl
          have : UInt64.size = 18446744073709551616 := rfl; omega
        have hLimbs1 : (naturalLimbs ba.size).length = 1 :=
          (naturalLimbs_length_eq_one_iff ba.size).mpr hLt64
        have hBytes40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs ba.size).length) =
            headerBytes + naturalLimbBytes := by
          rw [hLimbs1]; rfl
        have hCountLt : (naturalLimbs ba.size).length < 536870908 := by omega
        rcases natural_allocBlock_dispatch store.allocating rel hAllocAdapt
            hAllocNotImp hAllocFound' hMem32 hLarge hCountLt with
          ⟨s', rest, addrOut, b1, hAllocIn, hAddrFit, hAddrIn, hPagesGe, _, _, _, _, hAllocRun, hRel1⟩ |
          ⟨hTakeNone, hOomCond, hAllocOom, _, hViewEq⟩
        · -- Target allocated in lockstep (reuse or bump)
          rw [hAllocIn] at hHostAlloc
          cases hHostAlloc
          have hAux1Eq : hdr.aux1 = UInt32.ofNat ba.size := by
            apply UInt32.toNat_inj.mp; rw [hAux1, UInt32.toNat_ofNat_of_lt' hLenLt]
          have hHiLo := u32_nat_high_zero hLenLt
          have hAddrNat : (UInt32.ofNat addrHost.value).toNat = addrHost.value :=
            UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addrHost.isLt)
          have hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b (.i32 0 :: .i32 hdr.aux1 :: st)
              (fun final values =>
                final = { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addrHost.value) ba.size } ∧
                values = .i32 (UInt32.ofNat addrHost.value) :: st) := by
            intro st
            have hRun := makeNatural_oneLimb_runs (tail := st) hClosed hOneIdx hAllocCall
              hMkExact hFuncMk hOneExact hFuncOne hLarge hLt64
              (by simpa only [hBytes40] using hAllocRun)
              (by rw [hAddrNat]; rw [hBytes40] at hAddrFit; omega)
              (by rw [hAddrNat]; rw [hBytes40] at hAddrIn; exact hAddrIn)
            simpa only [hHiLo.1, hHiLo.2, hAux1Eq, List.cons_append, List.nil_append] using hRun
          have hPagesOut : 0 < ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addrHost.value) ba.size } : Store Unit).mem.pages := by
            rw [writeNaturalBytes_pages]; omega
          have hRuns := byteArraySize_trusted_runs_any (tail := tail) hMemT hPagesOut same hAdapt
            hMkIdx readT hMkRuns (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
          have hPostRel : R a' { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addrHost.value) ba.size } := by
            rw [hA', replaceRuntime_applyExternal_eq]
            refine store.silent hRel1 ?_
            exact hostedServices_observe_typedTarget_none hIsOrd hTgt
          refine .inl (terminatesWith_mono hRuns ?_)
          rintro final values ⟨rfl, rfl⟩
          refine ⟨?_, hPostRel⟩
          simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
            List.nil_append, ConcreteValue.toLaneValue, physicalOfLane]
        · -- Target OOMed while host succeeded
          rcases resource with ⟨postCursor, cap⟩ | cutOom
          · exfalso
            have hSpecNat := bigNatural_objectWriteSpec hLarge (by omega) (by rw [hBytes40]; decide)
            have hCurEq : sHost.heapCursor = a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes) := by
              have h := allocateIn_cursor_of_spec hSpecNat (store.allocating.frontier rel)
                (by rw [hBytes40]; decide) hTakeNone hHostAlloc
              simpa only [hBytes40] using h
            have hPostCur : a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes) < UInt32.size := by
              rw [← hCurEq]
              simpa [hA', replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using postCursor
            rw [hBytes40] at hOomCond
            rcases hOomCond with hTooWide | ⟨_, hTooPages⟩
            · omega
            · have hPB : pagesFor (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes)) ≤ 65536 := by
                unfold pagesFor wasmPageBytes
                have : UInt32.size = 4294967296 := rfl; omega
              omega
          · right
            have hAux1Eq : hdr.aux1 = UInt32.ofNat ba.size := by
              apply UInt32.toNat_inj.mp; rw [hAux1, UInt32.toNat_ofNat_of_lt' hLenLt]
            have hHiLo := u32_nat_high_zero hLenLt
            have hMkOom : ∃ N, ∀ fuel ≥ N,
                Wasm.run fuel nMod mkIdx b [.i32 0, .i32 hdr.aux1] {} =
                  .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
              have hO := makeNatural_oneLimb_oom_runs (tail := []) hClosed hOneIdx hAllocCall
                hMkExact hFuncMk hOneExact hFuncOne hLarge hLt64
                (by simpa only [hBytes40] using hAllocOom)
              simpa only [hHiLo.1, hHiLo.2, hAux1Eq, List.cons_append, List.nil_append] using hO
            obtain ⟨N, hN⟩ := byteArraySize_trusted_oom_runs (tail := tail) hClosed hMemT same hAdapt
              hMkIdx readT hMkOom hFunc
            exact ⟨N, setFrontierStore b g ResidentAllocator.oomFrontierMark, "unreachable",
              hN N (Nat.le_refl _), cutOom, hViewEq⟩
  · -- Traps branch
    intro a a' b args tail msg rel trapped ended
    obtain ⟨wrapped, cutOom⟩ := hModeTrap rel trapped ended
    obtain ⟨lanes, eEx, hDec, hTgt⟩ :=
      externalFn_trap_exhausted_decomp (store.pinned rel) hIsOrd wrapped (store.exhausted a' ended)
    have hTC : TypedCall mod tables ``ByteArray.size
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
      by_contra hNot
      dsimp only [extOp] at hTgt
      rw [typedTarget, ite_eq_right hNot] at hTgt
      cases hTgt
    have hLeafEx : leafHostIn mod scalarTable ``ByteArray.size
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
        .exhausted eEx := by
      dsimp only [extOp] at hTgt
      rw [typedTarget, ite_eq_left hTC] at hTgt
      simpa [tableHostIn, hNotArr] using hTgt
    obtain ⟨ba, addr, hdr, tM, rfl, hMemT, readT, hAux1, hLenLt, hContAt⟩ :=
      extractByteArray rel hDec hTC
    obtain ⟨d1, cArgs, cRes, hFind1, _, _, hCA1, hTbl1, _, _, hAns1⟩ :=
      leafHostIn_decomp (by intro r hEq; rw [hEq] at hLeafEx; cases hLeafEx)
    cases Option.some.inj (found.symm.trans hFind1)
    rw [hContAt] at hCA1; cases hCA1
    have hCResEq : cRes = Leaf.give ba.size := by
      change fn1 ByteArray.size [.leaf (.byteArray ba)] = some cRes at hTbl1
      simp only [fn1, fn1?, Leaf.read, Bind.bind, Option.bind, pure, Option.some.injEq] at hTbl1
      exact hTbl1.symm
    rw [hCResEq] at hAns1
    rw [hAns1] at hLeafEx
    have hLarge : maxImmediatePayload < ba.size := by
      by_contra hNotLarge
      have hSm : ba.size ≤ WordSize.bits32.maxTaggedPayload := Nat.le_of_not_lt hNotLarge
      have hGiveImm : Leaf.give ba.size = .tagged ba.size hSm := by
        unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_left hSm
      rw [hGiveImm] at hLeafEx; cases hLeafEx
    have hGiveLeaf : Leaf.give ba.size = .leaf (.natural ba.size) := by
      unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_right (Nat.not_le.mpr hLarge)
    rw [hGiveLeaf] at hLeafEx
    unfold answerIn Primitives.place at hLeafEx
    have hAllocLeafEq : (allocateLeaf · (.natural ba.size)) = (allocateNatural · ba.size) := rfl
    rw [hAllocLeafEq] at hLeafEx
    have hHostErr : ∃ err, allocateIn (allocateNatural · ba.size)
        a.host.runtime.heap.released a.host.runtime.heap = .error err := by
      cases hA : allocateIn (allocateNatural · ba.size)
          a.host.runtime.heap.released a.host.runtime.heap with
      | ok _ => rw [hA] at hLeafEx; cases hLeafEx
      | error err => exact ⟨err, rfl⟩
    have hLt64 : ba.size < UInt64.size := by
      have : UInt32.size = 4294967296 := rfl
      have : UInt64.size = 18446744073709551616 := rfl; omega
    have hLimbs1 : (naturalLimbs ba.size).length = 1 :=
      (naturalLimbs_length_eq_one_iff ba.size).mpr hLt64
    have hBytes40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs ba.size).length) =
        headerBytes + naturalLimbBytes := by
      rw [hLimbs1]; rfl
    have hCountLt : (naturalLimbs ba.size).length < 536870908 := by omega
    rcases natural_allocBlock_dispatch store.allocating rel hAllocAdapt
        hAllocNotImp hAllocFound' hMem32 hLarge hCountLt with
      ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, hAllocOom, _, hViewEq⟩
    · obtain ⟨err, hErr⟩ := hHostErr
      rw [hAllocIn] at hErr; cases hErr
    · have hAux1Eq : hdr.aux1 = UInt32.ofNat ba.size := by
        apply UInt32.toNat_inj.mp; rw [hAux1, UInt32.toNat_ofNat_of_lt' hLenLt]
      have hHiLo := u32_nat_high_zero hLenLt
      have hMkOom : ∃ N, ∀ fuel ≥ N,
          Wasm.run fuel nMod mkIdx b [.i32 0, .i32 hdr.aux1] {} =
            .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
        have hO := makeNatural_oneLimb_oom_runs (tail := []) hClosed hOneIdx hAllocCall
          hMkExact hFuncMk hOneExact hFuncOne hLarge hLt64
          (by simpa only [hBytes40] using hAllocOom)
        simpa only [hHiLo.1, hHiLo.2, hAux1Eq, List.cons_append, List.nil_append] using hO
      obtain ⟨N, hN⟩ := byteArraySize_trusted_oom_runs (tail := tail) hClosed hMemT same hAdapt
        hMkIdx readT hMkOom hFunc
      exact ⟨N, setFrontierStore b g ResidentAllocator.oomFrontierMark, "unreachable",
        hN N (Nat.le_refl _), cutOom, hViewEq⟩

/-! ## Section 5: Complete `HelperEntry tablePrimitives tableHostIn` -/

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn`** for `ByteArray.size`
(zero argument conditions in `covers`, covering `< 2^31` immediate, `2^31 ≤ size < 2^32`
1-limb reuse/bump allocation, and bounded/observing OOM). -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ ByteArraySizeTyped m n
  owns t := ∃ n, t = .declaration n ∧ ByteArraySizeOwn n
  owned := fun ⟨n, eq, t⟩ => ⟨n, eq, t.1⟩
  make _ t p fs := ∃ n, t = .declaration n ∧ ByteArraySizeOwn n ∧
    p = [.call (.declaration byteArraySizeTrusted.name)] ∧ fs = [byteArraySizeTrusted]
  scratch _ := []
  reserved := by rintro _ _ h; cases h
  names := by rintro _ _ ⟨_, eq, h, _⟩ ⟨s, hs⟩; cases eq; rw [h] at hs; cases hs
  ordinary := by
    rintro m n d attr ⟨_, eq, _, d', attr', _, found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases (by injection ext'.symm.trans ext : attr' = attr)
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨_, _, _, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact byteArraySizeTrusted_invariants.free
  falls := by
    rintro _ _ _ _ ⟨_, _, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro _ _ _ _ _ _ _ w prog ⟨_, eq, t⟩; cases eq; exact byteArraySize_served.total w prog t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ prog ⟨_, eq, t⟩; cases eq; exact byteArraySize_served.related prog t }
  installed := byteArraySizeInstalled
  operates := byteArraySizeOperates

end FirTalos.Linking.Joint.ByteArraySize

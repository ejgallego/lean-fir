import FirTalos.Binary.LinkerCall
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointNumberCodeHas
import FirTalos.Binary.JointStringPosRaw
import FirTalos.Binary.JointArrayRead
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.LinkerNatAddSubAlloc

/-! Shipping the helpers of `Nat.add` and `Nat.sub` through the linker. -/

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

/-! ## Section 2: Linker Side (`natAddCode`, `natSubCode`) & Transitive Helper Shipping -/

/-- `Number.NumberCode` specialized to `Nat.add` alone. -/
theorem natAddCode :
    Number.NumberCode (· = ``Nat.add)
      (fun _ => (natAddCallSiteRewriteFor `Nat.add (ResidentBigNumeric.externalName `Nat.add)).body)
      (fun n f => n = ``Nat.add ∧ f = ResidentBigNumeric.natAddFunction) where
  numeric := by rintro _ rfl; decide +kernel
  final := by rintro _ rfl; exact Number.final_natAdd
  has := by
    rintro _ rfl
    refine ⟨ResidentBigNumeric.natAddFunction, ⟨rfl, rfl⟩, ?_, NumberArith.natAdd_free_and_rooted.2⟩
    simp [natAddCallSiteRewriteFor, natAddCallSiteBody, boxImmediatePayload,
      ResidentBigNumeric.immediateNaturalPayload, ResidentBigNumeric.natAddFunction, Calls, CallsOne]

/-- `Number.NumberCode` specialized to `Nat.sub` alone. -/
theorem natSubCode :
    Number.NumberCode (· = ``Nat.sub)
      (fun _ => (natSubCallSiteRewriteFor `Nat.sub (ResidentBigNumeric.externalName `Nat.sub)).body)
      (fun n f => n = ``Nat.sub ∧ f = ResidentBigNumeric.natSubFunction) where
  numeric := by rintro _ rfl; decide +kernel
  final := by rintro _ rfl; exact Number.final_natSub
  has := by
    rintro _ rfl
    refine ⟨ResidentBigNumeric.natSubFunction, ⟨rfl, rfl⟩, ?_, NumberArith.natSub_free_and_rooted.2⟩
    simp [natSubCallSiteRewriteFor, natSubCallSiteBody, ResidentBigNumeric.natSubFunction, Calls, CallsOne]

/-- Scratch locals for `Nat.add`. -/
def natAddScratch : CallTarget → List FVarId
  | .declaration `Nat.add =>
    [inlineAddLeftLocal, inlineAddRightLocal, inlineAddPayloadLocal, inlineAddResultLocal]
  | _ => []

/-- Scratch locals for `Nat.sub`. -/
def natSubScratch : CallTarget → List FVarId
  | .declaration `Nat.sub =>
    [inlineSubLeftLocal, inlineSubRightLocal, inlineSubResultLocal]
  | _ => []

theorem natAddReserved {t : CallTarget} {v : FVarId} (mem : v ∈ natAddScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  unfold natAddScratch at mem
  split at mem
  · exact NumberArith.natArithReserved (t := .declaration `Nat.add) (by simpa [NumberArith.natArithScratch] using mem) art entries
  · cases mem

theorem natSubReserved {t : CallTarget} {v : FVarId} (mem : v ∈ natSubScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  unfold natSubScratch at mem
  split at mem
  · exact NumberArith.natArithReserved (t := .declaration `Nat.sub) (by simpa [NumberArith.natArithScratch] using mem) art entries
  · cases mem

/-! ### 2a. Generic helper-group shipping through `compileBinaryArtifact` -/

private theorem reuseSearchBody_still : Still reuseSearchBody := by
  intro ρ
  simp [reuseSearchBody, validateCandidateBody, bucketAddressBody, trapWhenTrue, requireAligned,
    Linker.regl, Linker.reglOne]

private theorem allocate_place (ρ : Nat → Nat) (g : Nat) :
    Linker.regl ρ (ResidentAllocator.allocateFunction g).body =
      (ResidentAllocator.allocateFunction (ρ g)).body := by
  unfold ResidentAllocator.allocateFunction
  dsimp only
  simp only [trapWhenTrue, requireAligned, pagesForEnd, oomWhenTrue,
    List.cons_append, List.nil_append, List.append_assoc]
  simp only [Linker.regl, Linker.reglOne, Linker.regl_append]
  rw [reuseSearchBody_still ρ]

private theorem oomTrap_place (ρ : Nat → Nat) (g : Nat) :
    Linker.regl ρ (ResidentAllocator.oomTrapFunction g).body =
      (ResidentAllocator.oomTrapFunction (ρ g)).body := by
  simp [ResidentAllocator.oomTrapFunction, Linker.regl, Linker.reglOne]

private theorem allocateFunction_body_inj {g₁ g₂ : Nat}
    (h : (ResidentAllocator.allocateFunction g₁).body = (ResidentAllocator.allocateFunction g₂).body) :
    g₁ = g₂ := by
  have h1 := congrArg (fun bs => bs[8]?) h
  simp [ResidentAllocator.allocateFunction, trapWhenTrue, requireAligned] at h1
  exact h1

private theorem has_stay_settled {a b : Array FwFunction} {fs : List FwFunction}
    (hHas : Has a fs) (hSet : ∀ f ∈ fs, Settled f) (hStay : Stay a b) : Has b fs := by
  intro f hf
  obtain ⟨g, hg, hSame⟩ := hHas f hf
  obtain ⟨h, hh, hSame'⟩ := hStay g hg (hSame.settled (hSet f hf))
  exact ⟨h, hh, hSame.trans hSame'⟩

private theorem applySteps_has_target {target : ResidentLinker.Step}
    (P : List FwFunction → Prop)
    (hStepInstall : ∀ m out, applyStep false target m = .ok out →
      ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)) :
    ∀ (xs : List ResidentLinker.Step) (m out : FwModule),
      target ∈ xs → applySteps false xs m = .ok out →
      ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)
  | [], _, _, hMem, _ => by cases hMem
  | s :: xs, m, out, hMem, ok => by
    rw [applySteps] at ok
    obtain ⟨mid, hFirst, hRest⟩ := bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hTail
    · obtain ⟨fs, hP, hSet, hHas, hReal⟩ := hStepInstall m mid hFirst
      exact ⟨fs, hP, hSet, has_stay_settled hHas hSet (HelperStays.steps xs mid out hRest), hReal⟩
    · exact applySteps_has_target P hStepInstall xs mid out hTail hRest

private theorem plan_has_target {target : ResidentLinker.Step}
    (P : List FwFunction → Prop)
    (hStepInstall : ∀ m out, applyStep false target m = .ok out →
      ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true))
    {pending : Array ResidentLinker.Step} {m out : FwModule}
    (hIn : target ∈ pending.toList) (ok : applyPersistentPlan pending m = .ok out) :
    ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs := by
  rcases persistentPlan pending m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
  · cases pending with
    | mk l =>
      cases l with
      | nil => cases hIn
      | cons _ _ => simp [Array.isEmpty] at hEmpty
  · obtain ⟨fs, hP, hSet, hHasP, hReal⟩ :=
      applySteps_has_target P hStepInstall pending.toList (probeModule m) p hIn r.steps
    exact ⟨fs, hP, hSet, plan_new r hHasP hReal⟩

/-- Any closed `Group` installed by a non-tail, non-materialized step `target` stays present
after `applyStepsPlanned`. -/
private theorem planned_has_group {target : ResidentLinker.Step}
    (hNotTail : isTailCallStep target = false)
    (hNotMat : requiresMaterializedBodies target = false)
    (P : List FwFunction → Prop)
    (hStepInstall : ∀ m out, applyStep false target m = .ok out →
      ∃ fs, P fs ∧ Group fs ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true))
    (base : Nat) :
    ∀ (steps : List ResidentLinker.Step) (pending : Array ResidentLinker.Step)
      (m out : FwModule),
      applyStepsPlanned base steps pending m = .ok out →
      (target ∈ pending.toList ∨ target ∈ steps) →
      ∃ fs, P fs ∧ Group fs ∧ Has out.functions fs := by
  have hPlanHas : ∀ {pending : Array ResidentLinker.Step} {m out : FwModule},
      target ∈ pending.toList → applyPersistentPlan pending m = .ok out →
      ∃ fs, P fs ∧ Group fs ∧ Has out.functions fs := by
    intro pending m out hIn ok
    obtain ⟨fs, ⟨hP, hGrp⟩, _, hHas⟩ :=
      plan_has_target (fun fs => P fs ∧ Group fs)
        (fun m0 out0 h0 => by
          obtain ⟨fs, hP, hGrp, hHas, hReal⟩ := hStepInstall m0 out0 h0
          exact ⟨fs, ⟨hP, hGrp⟩, fun f hf => (hGrp f hf).1, hHas, hReal⟩)
        hIn ok
    exact ⟨fs, hP, hGrp, hHas⟩
  intro steps
  induction steps with
  | nil =>
    intro pending m out ok hIn
    rw [applyStepsPlanned] at ok
    exact hPlanHas (hIn.resolve_right (by simp)) ok
  | cons s xs ih =>
    intro pending m out ok hIn
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, hPlan, hRun⟩ := bind_ok ok
      rcases hIn with hPend | hMem
      · obtain ⟨fs, hP, hGrp, hHasA⟩ := hPlanHas hPend hPlan
        have hHasB := hHasA.stay hGrp (tails_stay base a)
        exact ⟨fs, hP, hGrp, planned_keeps base hGrp xs #[] _ out hRun hHasB⟩
      · rcases List.mem_cons.mp hMem with rfl | hRest
        · rw [hNotTail] at hTail; cases hTail
        · exact ih #[] _ out hRun (.inr hRest)
    · split at ok
      · next hMat =>
        obtain ⟨a, hPlan, hMore⟩ := bind_ok ok
        obtain ⟨b, hStep, hRun⟩ := bind_ok hMore
        rcases hIn with hPend | hMem
        · obtain ⟨fs, hP, hGrp, hHasA⟩ := hPlanHas hPend hPlan
          have hHasB := hHasA.stay hGrp (HelperStays.step s a b hStep)
          exact ⟨fs, hP, hGrp, planned_keeps base hGrp xs #[] b out hRun hHasB⟩
        · rcases List.mem_cons.mp hMem with rfl | hRest
          · rw [hNotMat] at hMat; cases hMat
          · exact ih #[] b out hRun (.inr hRest)
      · exact ih (pending.push s) m out ok (by
          rcases hIn with hPend | hMem
          · exact .inl (by simp [hPend])
          · rcases List.mem_cons.mp hMem with rfl | hRest
            · exact .inl (by simp)
            · exact .inr hRest)

/-- Strip an arbitrary prefix of steps from `applyStepsPlanned`. -/
private theorem planned_after_prefix (base : Nat) {Q : FwModule → Prop} :
    ∀ (pre rest : List ResidentLinker.Step) (pending : Array ResidentLinker.Step)
      (m out : FwModule),
      applyStepsPlanned base (pre ++ rest) pending m = .ok out →
      (∀ p' m', applyStepsPlanned base rest p' m' = .ok out → Q out) →
      Q out
  | [], rest, pending, m, out, ok, hRest => hRest pending m ok
  | s :: pre, rest, pending, m, out, ok, hRest => by
    rw [List.cons_append, applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, _, hRun⟩ := bind_ok ok
      exact planned_after_prefix base pre rest #[] (helperTailCalls base a) out hRun hRest
    · split at ok
      · obtain ⟨a, _, hMore⟩ := bind_ok ok
        obtain ⟨b, _, hRun⟩ := bind_ok hMore
        exact planned_after_prefix base pre rest #[] b out hRun hRest
      · exact planned_after_prefix base pre rest (pending.push s) m out ok hRest

/-- Inside the final batch ending with `.directSelfTailCallsAvailable` (no intermediate barriers),
any `Settled` helper list installed by `target` survives `applyStepsPlanned` without needing `Group`. -/
private theorem planned_tail_batch_has {target : ResidentLinker.Step}
    {fs : List FwFunction}
    (hSet : ∀ f ∈ fs, Settled f)
    (hReal : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)
    (hInstall : ∀ m out, applyStep false target m = .ok out → Has out.functions fs)
    (base : Nat) :
    ∀ (tail : List ResidentLinker.Step) (pending : Array ResidentLinker.Step)
      (m out : FwModule),
      applyStepsPlanned base (tail ++ [.directSelfTailCallsAvailable]) pending m = .ok out →
      (∀ s ∈ tail, isTailCallStep s = false ∧ requiresMaterializedBodies s = false) →
      (target ∈ pending.toList ∨ target ∈ tail) →
      Has out.functions fs
  | [], pending, m, out, ok, _, hIn => by
    have hPend : target ∈ pending.toList := hIn.resolve_right (by simp)
    rw [List.nil_append, applyStepsPlanned] at ok
    simp only [isTailCallStep, ↓reduceIte] at ok
    obtain ⟨a, hPlan, hRun⟩ := bind_ok ok
    rw [applyStepsPlanned] at hRun
    have hEqOut : out = helperTailCalls base a := by
      simp [applyPersistentPlan, pure, Except.pure] at hRun
      exact hRun.symm
    obtain ⟨_, rfl, _, hHasA⟩ :=
      plan_has_target (· = fs) (fun m0 out0 h0 => ⟨fs, rfl, hSet, hInstall m0 out0 h0, hReal⟩)
        hPend hPlan
    rw [hEqOut]
    exact has_stay_settled hHasA hSet (tails_stay base a)
  | s :: tail, pending, m, out, ok, hNoBar, hIn => by
    have ⟨hNT, hNM⟩ := hNoBar s (by simp)
    rw [List.cons_append, applyStepsPlanned] at ok
    simp only [hNT, hNM, Bool.false_eq_true, ↓reduceIte] at ok
    refine planned_tail_batch_has hSet hReal hInstall base tail (pending.push s) m out ok
      (fun x hx => hNoBar x (by simp [hx])) ?_
    rcases hIn with hPend | hMem
    · exact .inl (by simp [hPend])
    · rcases List.mem_cons.mp hMem with rfl | hRest
      · exact .inl (by simp)
      · exact .inr hRest

/-- Lift a list of `Settled`, `Still`, `Free` helpers installed by a step in the final
`closedApplicationFamilySteps` batch (ending at `.directSelfTailCallsAvailable`) through
`ResidentPanicReport.link`. -/
theorem link_tail_batch_ships {target : ResidentLinker.Step}
    {fs : List FwFunction}
    (hSet : ∀ f ∈ fs, Settled f)
    (hStill : ∀ f ∈ fs, Still f.body)
    (hFree : ∀ f ∈ fs, Linker.Free f.name)
    (hReal : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)
    (hInstall : ∀ m out, applyStep false target m = .ok out → Has out.functions fs)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : FwModule} {d : ResidentPanicReport.Descriptor}
    (once : policy.validateEachStep = false)
    (hSplit : ∃ pre tail,
      policy.steps.toList = pre ++ (tail ++ [.directSelfTailCallsAvailable]) ∧
      target ∈ tail ∧
      ∀ s ∈ tail, isTailCallStep s = false ∧ requiresMaterializedBodies s = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    Kept out.functions fs := by
  obtain ⟨pre, tail, hStepsEq, hMemTail, hNoBar⟩ := hSplit
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨l, hLinked, ok⟩ := bind_ok ok
  obtain ⟨r, hLast, ok⟩ := bind_ok ok
  cases ok
  have hLinked' : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l :=
    CompiledAbi.mapError_ok hLinked
  have hHasFromPlanned : ∀ base s x,
      applyStepsPlanned base policy.steps.toList #[] s = .ok x → Has x.functions fs := by
    intro base s x hRun
    rw [hStepsEq] at hRun
    exact planned_after_prefix base (Q := fun m => Has m.functions fs)
      pre (tail ++ [.directSelfTailCallsAvailable]) #[] s x hRun
      fun p' m' hRest =>
        planned_tail_batch_has hSet hReal hInstall base tail p' m' x hRest hNoBar (.inr hMemTail)
  have hKeptL : Kept l.functions fs := by
    unfold ResidentLinker.linkModule at hLinked'
    rw [once] at hLinked'
    simp only [Bool.false_eq_true, ↓reduceIte] at hLinked'
    obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
    split at hLinked'
    case h_2 => cases hLinked'
    cases pub : policy.publicExports with
    | none =>
      simp only [pub, Option.map_none] at hLinked'
      obtain ⟨_, h1, hLinked'⟩ := bind_ok hLinked'; cases h1
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨s, _, hLinked'⟩ := bind_ok hLinked'
      split at hLinked'
      case h_2 => cases hLinked'
      obtain ⟨x, hSteps, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨_, h2, hLinked'⟩ := bind_ok hLinked'; cases h2
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      cases hLinked'
      exact Kept.of_has (hHasFromPlanned _ s _ hSteps)
    | some exports =>
      simp only [pub, Option.map_some] at hLinked'
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨s, _, hLinked'⟩ := bind_ok hLinked'
      split at hLinked'
      case h_2 => cases hLinked'
      obtain ⟨x, hSteps, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨y, hPruned, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      cases hLinked'
      have hHas := hHasFromPlanned _ s x hSteps
      obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape (CompiledAbi.mapError_ok hPruned)
      generalize place names at_ old new _ = ρ at pruned
      intro f hf ⟨h, hThere, hName⟩
      obtain ⟨k, hIn, hSame⟩ := hHas f hf
      have hThereList : h ∈ l.functions.toList := by simpa using hThere
      rw [pruned.functions] at hThereList
      obtain ⟨h', hMem', rfl⟩ := List.mem_map.mp hThereList
      have hAlive := (List.mem_filter.mp hMem').2
      refine ⟨{ k with body := Linker.regl ρ k.body }, ?_,
        hSame.name, hSame.params, hSame.results, hSame.locals, ?_⟩
      · have hInOut : { k with body := Linker.regl ρ k.body } ∈ l.functions.toList := by
          rw [pruned.functions]
          refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using hIn, ?_⟩, rfl⟩
          have hNameK : k.name = h'.name := hSame.name.trans hName.symm
          have hLive : live k.name = live h'.name := congrArg live hNameK
          rw [hLive]; exact hAlive
        simpa using hInOut
      · dsimp only; rw [hSame.body, hStill f hf ρ]
  intro f hf ⟨h, hAt, hName⟩
  have hF := hFree f hf
  have hThere : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, hMemK, hEq⟩ := reserveRange_names hLast hAt
    rcases installBounds_names hMemK with hBad | ⟨k', hMemK', hEq'⟩
    · exact absurd ((hName.symm.trans hEq.symm).trans hBad) hF.2.1
    · exact ⟨k', hMemK', hEq'.trans (hEq.trans hName)⟩
  obtain ⟨k, hAtK, hSame⟩ := hKeptL f hf hThere
  have hNamed : Linker.Free k.name := hSame.name ▸ hF
  exact ⟨k, reserveRange_keeps hLast (installBounds_keeps _ _ hAtK hNamed) hNamed.1, hSame⟩

/-- Extract `ResidentAllocator.oomTrapFunction g` in `art.linked.functions` from
`compileBinaryArtifact` and `HeapStart art.linked g` (via `.allocator` + `allocateFunction` injectivity). -/
theorem compiled_oomTrap_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {g : Nat}
    (ok : compileBinaryArtifact program entries = .ok art)
    (valid : Fir.Wasm.validateModule art.linked = .ok ())
    (frontier : Linker.HeapStart art.linked g) :
    Kept art.linked.functions [ResidentAllocator.oomTrapFunction g] := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    rfl
  rw [hLinkedEq] at valid frontier ⊢
  have hLink := CompiledAbi.mapError_ok hMade
  unfold ResidentPanicReport.link at hLink
  obtain ⟨⟨p, d'⟩, _, hLink⟩ := bind_ok hLink; dsimp only at hLink
  obtain ⟨l, hLM, hLink⟩ := bind_ok hLink
  obtain ⟨r, hLast, hLink⟩ := bind_ok hLink
  cases hLink
  have hLM' : ResidentLinker.linkModule {
      ResidentLinker.closedApplicationAvailablePolicy (prepare source)
        (entries.map Fir.Wasm.Symbol.binaryName) with
      publicExports := (ResidentLinker.closedApplicationAvailablePolicy (prepare source)
        (entries.map Fir.Wasm.Symbol.binaryName)).publicExports.map
        (·.push ResidentPanicReport.resetName) } p = .ok l := CompiledAbi.mapError_ok hLM
  have hHasAllocStep : .allocator ∈ (ResidentLinker.closedApplicationAvailablePolicy
      (prepare source) (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList := by
    obtain ⟨pre, mid, hOrd, _⟩ := HelperStays.available_order (prepare source)
    unfold ResidentLinker.closedApplicationAvailablePolicy
    rw [hOrd]; simp
  have hInstallAlloc : ∀ m0 out0, applyStep false .allocator m0 = .ok out0 →
      ∃ fs, (∃ k, fs = [ResidentAllocator.allocateFunction k, ResidentAllocator.oomTrapFunction k]) ∧
        Group fs ∧ Has out0.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true) := by
    intro m0 out0 h0
    unfold applyStep at h0; dsimp only at h0
    have h0' := CompiledAbi.mapError_ok h0
    have hP : Post (fun r => ∃ k, ResidentAllocator.allocateFunction k ∈ r.functions ∧
        ResidentAllocator.oomTrapFunction k ∈ r.functions)
        (ResidentAllocator.install m0 false) := by
      unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]; post
      all_goals
        refine ⟨m0.cacheGlobalCount + m0.globals.size, ?_, ?_⟩ <;>
          (apply Array.mem_append_right; simp [ResidentAllocator.functions])
    obtain ⟨k, hA, hO⟩ := hP out0 h0'
    refine ⟨[ResidentAllocator.allocateFunction k, ResidentAllocator.oomTrapFunction k],
      ⟨k, rfl⟩, ?_, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · refine ⟨allocateFunction_settled k, ?_⟩
        exact Calls.imp (fun _ h => False.elim h) _ (by
          simp [ResidentAllocator.allocateFunction, trapWhenTrue, requireAligned,
            reuseSearchBody, validateCandidateBody, bucketAddressBody, oomWhenTrue,
            pagesForEnd, Calls, CallsOne])
      · refine ⟨oomTrapFunction_settled k, ?_⟩
        simp [ResidentAllocator.oomTrapFunction, Calls, CallsOne]
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨_, hA, .refl _⟩
      · exact ⟨_, hO, .refl _⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact allocateFunction_real k
      · exact ⟨by simp [ResidentAllocator.oomTrapFunction], isHelper_oomTrapName⟩
  unfold ResidentLinker.linkModule at hLM'
  simp only [ResidentLinker.closedApplicationAvailablePolicy, Bool.false_eq_true, ↓reduceIte,
    Option.map_some] at hLM'
  obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
  split at hLM'
  case h_2 => cases hLM'
  obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
  obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
  obtain ⟨s0, _, hLM'⟩ := bind_ok hLM'
  split at hLM'
  case h_2 => cases hLM'
  obtain ⟨x, hSteps, hLM'⟩ := bind_ok hLM'
  obtain ⟨y, hPruned, hLM'⟩ := bind_ok hLM'
  obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
  cases hLM'
  obtain ⟨fs, ⟨k, rfl⟩, _, hHasX⟩ := planned_has_group rfl rfl
    (fun fs => ∃ k, fs = [ResidentAllocator.allocateFunction k, ResidentAllocator.oomTrapFunction k])
    hInstallAlloc _ _ #[] s0 x hSteps (.inr hHasAllocStep)
  obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape (CompiledAbi.mapError_ok hPruned)
  generalize place names at_ old new _ = ρ at pruned
  have allocateFunction_free : Linker.Free ResidentAllocator.allocateName :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have oomTrapFunction_free : Linker.Free ResidentAllocator.oomTrapName :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hKeptPair : Kept linked.functions
      [ResidentAllocator.allocateFunction (ρ k), ResidentAllocator.oomTrapFunction (ρ k)] := by
    intro f hf ⟨h, hAt, hName⟩
    have hFreeF : Linker.Free f.name := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact allocateFunction_free
      · exact oomTrapFunction_free
    have hThere : ∃ h ∈ l.functions, h.name = f.name := by
      obtain ⟨q, hMemQ, hEq⟩ := reserveRange_names hLast hAt
      rcases installBounds_names hMemQ with hBad | ⟨q', hMemQ', hEq'⟩
      · exact absurd ((hName.symm.trans hEq.symm).trans hBad) hFreeF.2.1
      · exact ⟨q', hMemQ', hEq'.trans (hEq.trans hName)⟩
    obtain ⟨h0, hInY, hName0⟩ := hThere
    have hInYList : h0 ∈ l.functions.toList := by simpa using hInY
    rw [pruned.functions] at hInYList
    obtain ⟨h', hMem', rfl⟩ := List.mem_map.mp hInYList
    have hAlive := (List.mem_filter.mp hMem').2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · obtain ⟨kA, hInX, hSameA⟩ := hHasX (ResidentAllocator.allocateFunction k) (by simp)
      have hInOutY : { kA with body := Linker.regl ρ kA.body } ∈ l.functions := by
        have hMemL : { kA with body := Linker.regl ρ kA.body } ∈ l.functions.toList := by
          rw [pruned.functions]
          refine List.mem_map.mpr ⟨kA, List.mem_filter.mpr ⟨by simpa using hInX, ?_⟩, rfl⟩
          have hEqN : kA.name = h'.name := hSameA.name.trans hName0.symm
          rw [hEqN]; exact hAlive
        simpa using hMemL
      have hFreeK : Linker.Free kA.name := hSameA.name ▸ allocateFunction_free
      have hInLinked := reserveRange_keeps hLast (installBounds_keeps _ _ hInOutY hFreeK) hFreeK.1
      exact ⟨{ kA with body := Linker.regl ρ kA.body }, hInLinked,
        hSameA.name, hSameA.params, hSameA.results, hSameA.locals,
        by dsimp only; rw [hSameA.body, allocate_place]⟩
    · obtain ⟨kO, hInX, hSameO⟩ := hHasX (ResidentAllocator.oomTrapFunction k) (by simp)
      have hInOutY : { kO with body := Linker.regl ρ kO.body } ∈ l.functions := by
        have hMemL : { kO with body := Linker.regl ρ kO.body } ∈ l.functions.toList := by
          rw [pruned.functions]
          refine List.mem_map.mpr ⟨kO, List.mem_filter.mpr ⟨by simpa using hInX, ?_⟩, rfl⟩
          have hEqN : kO.name = h'.name := hSameO.name.trans hName0.symm
          rw [hEqN]; exact hAlive
        simpa using hMemL
      have hFreeK : Linker.Free kO.name := hSameO.name ▸ oomTrapFunction_free
      have hInLinked := reserveRange_keeps hLast (installBounds_keeps _ _ hInOutY hFreeK) hFreeK.1
      exact ⟨{ kO with body := Linker.regl ρ kO.body }, hInLinked,
        hSameO.name, hSameO.params, hSameO.results, hSameO.locals,
        by dsimp only; rw [hSameO.body, oomTrap_place]⟩
  obtain ⟨kA, hMemA, hSameA⟩ := hKeptPair (ResidentAllocator.allocateFunction (ρ k)) (by simp)
    ⟨ResidentAllocator.allocateFunction g, frontier.allocator, rfl⟩
  have hEqA : kA = ResidentAllocator.allocateFunction g := by
    obtain ⟨i1, h1, hEq1⟩ := Array.mem_iff_getElem.mp hMemA
    obtain ⟨i2, h2, hEq2⟩ := Array.mem_iff_getElem.mp frontier.allocator
    have hFnNodup : (linked.functions.toList.map (·.name)).Nodup := by
      simpa using (List.nodup_append.mp
        (FirTalos.Concrete.declarationNames_nodup_of_validateModule valid)).2.1
    have hIdxEq : i1 = i2 := by
      have hN1 : (linked.functions.toList.map (·.name))[i1]'(by simpa using h1) =
          ResidentAllocator.allocateName := by
        rw [List.getElem_map, Array.getElem_toList, hEq1, hSameA.name]; rfl
      have hN2 : (linked.functions.toList.map (·.name))[i2]'(by simpa using h2) =
          ResidentAllocator.allocateName := by
        rw [List.getElem_map, Array.getElem_toList, hEq2]; rfl
      exact (List.Nodup.getElem_inj_iff hFnNodup).mp (hN1.trans hN2.symm)
    subst hIdxEq; exact hEq1.symm.trans hEq2
  have hRhoEq : ρ k = g := allocateFunction_body_inj (by rw [← hSameA.body, hEqA])
  rw [hRhoEq] at hKeptPair
  intro f hf hThere
  exact hKeptPair f (by simp [List.mem_singleton.mp hf]) hThere

/-- The 3 `ResidentNumeric` helpers needed by `Nat.add` and `Nat.sub`. -/
private def numericArithHelpers : List FwFunction := [
  ResidentNumeric.allocateOneLimbFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.naturalSumFunction]

/-- The 19 `ResidentBigNumeric` helpers needed by `Nat.add` and `Nat.sub`. -/
private def bigNatAddSubHelpers : List FwFunction := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.magnitudeCountFunction,
  ResidentBigNumeric.magnitudeLowFunction,
  ResidentBigNumeric.magnitudeHighFunction,
  ResidentBigNumeric.allocateFunction,
  ResidentBigNumeric.sumCarryFromFunction,
  ResidentBigNumeric.writeSumFromFunction,
  ResidentBigNumeric.natAddFunction,
  ResidentBigNumeric.compareAtFunction,
  ResidentBigNumeric.compareFunction,
  ResidentBigNumeric.differenceScanFromFunction,
  ResidentBigNumeric.writeDifferenceFromFunction,
  ResidentBigNumeric.differenceLowFunction,
  ResidentBigNumeric.differenceHighFunction,
  ResidentBigNumeric.natSubFunction]

private theorem numericArithHelpers_inv : ∀ f ∈ numericArithHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [numericArithHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])

private theorem bigNatAddSubHelpers_inv : ∀ f ∈ bigNatAddSubHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [bigNatAddSubHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])

private theorem numericArithHelpers_real :
    ∀ f ∈ numericArithHelpers, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  simp only [numericArithHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact ⟨by decide, by decide +kernel⟩

private theorem bigNatAddSubHelpers_real :
    ∀ f ∈ bigNatAddSubHelpers, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  simp only [bigNatAddSubHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by decide, by decide +kernel⟩

private theorem closedFamily_split (m : FwModule) (target : ResidentLinker.Step)
    (hMem : target ∈ [ResidentLinker.Step.numericAvailable, .bigNumeric, .natArithmeticAvailable,
      .fixedWidthAvailable, .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
      .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable,
      .stringOperationsAvailable, .hashAvailable, .nameAvailable, .stringLiterals,
      .fallbacksAvailable]) :
    ∃ pre tail,
      (ResidentLinker.closedApplicationAvailablePolicy m (Array.map Fir.Wasm.Symbol.binaryName #[])).steps.toList =
        pre ++ (tail ++ [.directSelfTailCallsAvailable]) ∧
      target ∈ tail ∧
      ∀ s ∈ tail, isTailCallStep s = false ∧ requiresMaterializedBodies s = false := by
  refine ⟨(ResidentLinker.availableCommonSteps m).toList,
    [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
      .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable, .natShiftAvailable,
      .platformAvailable, .usizeAvailable, .stringOperationsAvailable, .hashAvailable, .nameAvailable,
      .stringLiterals, .fallbacksAvailable], ?_, hMem, ?_⟩
  · unfold ResidentLinker.closedApplicationAvailablePolicy ResidentLinker.closedApplicationFamilySteps
    simp
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem compiled_numericArith_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions numericArithHelpers := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    rfl
  rw [hLinkedEq]
  refine link_tail_batch_ships (target := .numericAvailable)
    (fun f hf => (numericArithHelpers_inv f hf).settled)
    (fun f hf => (numericArithHelpers_inv f hf).still)
    (fun f hf => (numericArithHelpers_inv f hf).free)
    numericArithHelpers_real ?_ rfl ?_ (CompiledAbi.mapError_ok hMade)
  · intro m0 out0 h0
    unfold applyStep at h0; dsimp only at h0
    have hP : Post (fun r => ∀ f ∈ ResidentNumeric.internalFunctions, f ∈ r.functions)
        (ResidentNumeric.internalizeAvailable m0 false) := by
      unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
      intro f hf
      exact Array.mem_append_left _ (Array.mem_append_right _ hf)
    have hInt := hP out0 (CompiledAbi.mapError_ok h0)
    intro f hf
    simp only [numericArithHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      exact ⟨_, hInt _ (by simp [ResidentNumeric.internalFunctions]), .refl _⟩
  · simpa [ResidentLinker.closedApplicationAvailablePolicy] using
      closedFamily_split (prepare source) .numericAvailable (by simp)

theorem compiled_bigNatAddSub_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions bigNatAddSubHelpers := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    rfl
  rw [hLinkedEq]
  refine link_tail_batch_ships (target := .bigNumeric)
    (fun f hf => (bigNatAddSubHelpers_inv f hf).settled)
    (fun f hf => (bigNatAddSubHelpers_inv f hf).still)
    (fun f hf => (bigNatAddSubHelpers_inv f hf).free)
    bigNatAddSubHelpers_real ?_ rfl ?_ (CompiledAbi.mapError_ok hMade)
  · intro m0 out0 h0
    have ⟨hInt, hExt⟩ := bigNumeric_step_installs_all h0
    intro f hf
    simp only [bigNatAddSubHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine ⟨_, hExt _ ?_, .refl _⟩; simp [ResidentBigNumeric.externalFunctions]; done)
      | (refine ⟨_, hInt _ ?_, .refl _⟩; simp [ResidentBigNumeric.internalFunctions,
          ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions])
  · simpa [ResidentLinker.closedApplicationAvailablePolicy] using
      closedFamily_split (prepare source) .bigNumeric (by simp)

/-! ### 2b. Transitive `NatAddInstalled` and `NatSubInstalled` extraction from `Decoded` -/

private theorem callee_mem_of_valid {linked : FwModule} {f : FwFunction} {callee : Name}
    (valid : Fir.Wasm.validateModule linked = .ok ())
    (closed : linked.imports = #[])
    (mem : f ∈ linked.functions)
    (called : .declaration callee ∈ FirTalos.Renaming.callees f.body) :
    ∃ h ∈ linked.functions, h.name = callee := by
  have ok := Fir.Wasm.validateFunction_ok_of_validateModule linked f valid (by simpa using mem)
  obtain ⟨_, _, _, checked, _⟩ := Fir.Wasm.validateFunction_facts ok
  obtain ⟨_, sig⟩ := FirTalos.Renaming.checked_calls checked (.declaration callee) called
  have sig' := (FirTalos.Renaming.checkIndex_signature linked (.declaration callee)).symm.trans sig
  simp only [Fir.Wasm.Module.callSignature?, closed, Array.find?_empty] at sig'
  cases hF : linked.functions.find? (·.name == callee) with
  | none => simp [hF] at sig'
  | some h => exact ⟨h, Array.mem_of_find?_eq_some hF, beq_iff_eq.mp (by simpa using Array.find?_some hF)⟩

private theorem callIndex_of_mem_name {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {nm : Name}
    (d : Decoded linked bytes rows decoded)
    (hThere : ∃ h ∈ linked.functions, h.name = nm) :
    ∃ idx, FirTalos.callIndex? linked (.declaration nm) = some idx := by
  obtain ⟨h, hMem, hNm⟩ := hThere
  obtain ⟨idx, _, hCall, _, _, _⟩ := decoded_func_of_mem d hMem
  rw [hNm] at hCall; exact ⟨idx, hCall⟩

private theorem kept_decode_same {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {fs : List FwFunction}
    (d : Decoded linked bytes rows decoded)
    (hKept : Kept linked.functions fs) {u : FwFunction} (hu : u ∈ fs)
    (hThere : ∃ h ∈ linked.functions, h.name = u.name) :
    ∃ idx actual fn,
      actual ∈ linked.functions ∧
      Same u actual ∧
      FirTalos.callIndex? linked (.declaration u.name) = some idx ∧
      FirTalos.function linked actual = .ok fn ∧
      (translated linked rows).funcs[idx]? = some fn := by
  obtain ⟨actual, hMem, hSame⟩ := hKept u hu hThere
  obtain ⟨idx, fn, hCall, _, hAdapt, hAt⟩ := decoded_func_of_mem d hMem
  rw [hSame.name] at hCall
  exact ⟨idx, actual, fn, hMem, hSame, hCall, hAdapt, hAt⟩

/-- Extract `NatBigCoreInstalled` whenever `validateNatural`, `makeNatural`,
`ResidentBigNumeric.allocate`, `magnitudeCount`, `magnitudeLow`, and `magnitudeHigh`
are present in `art.linked`. -/
private theorem natBigCoreInstalled_of_mem {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName)
    (hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName)
    (hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName)
    (hMC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeCountName)
    (hML : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeLowName)
    (hMH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeHighName) :
    Nonempty (NatBigCoreInstalled art.linked (translated art.linked rows) g) := by
  have hKeptNum := compiled_numericArith_ships compiled
  have hKeptBig := compiled_bigNatAddSub_ships compiled
  have hKeptOom := compiled_oomTrap_ships compiled d.valid frontier
  obtain ⟨allocIdx, allocFn, hAllocCall, _, hAllocAdapt, hAllocAt⟩ :=
    decoded_func_of_mem d frontier.allocator
  obtain ⟨vnIdx, vnAct, vnFn, hVnMem, hVnSame, hVnCall, hVnAdapt, hVnAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.validateNaturalFunction)
      (by simp [bigNatAddSubHelpers]) hVN
  have hVC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateCommonName :=
    callee_mem_of_valid d.valid d.closed hVnMem (hVnSame.body ▸ (by decide +kernel))
  obtain ⟨vcIdx, vcAct, vcFn, _, hVcSame, hVcCall, hVcAdapt, hVcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.validateCommonFunction)
      (by simp [bigNatAddSubHelpers]) hVC
  obtain ⟨mnIdx, mnAct, mnFn, hMnMem, hMnSame, hMnCall, hMnAdapt, hMnAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.makeNaturalFunction)
      (by simp [numericArithHelpers]) hMN
  have hOL : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.allocateOneLimbName :=
    callee_mem_of_valid d.valid d.closed hMnMem (hMnSame.body ▸ (by decide +kernel))
  obtain ⟨olIdx, olAct, olFn, _, hOlSame, hOlCall, hOlAdapt, hOlAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.allocateOneLimbFunction)
      (by simp [numericArithHelpers]) hOL
  obtain ⟨baIdx, baAct, baFn, hBaMem, hBaSame, hBaCall, hBaAdapt, hBaAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.allocateFunction)
      (by simp [bigNatAddSubHelpers]) hBA
  have hOomThere : ∃ h ∈ art.linked.functions, h.name = ResidentAllocator.oomTrapName :=
    callee_mem_of_valid d.valid d.closed hBaMem (hBaSame.body ▸ (by decide +kernel))
  obtain ⟨oomIdx, oomAct, oomFn, _, hOomSame, hOomCall, hOomAdapt, hOomAt⟩ :=
    kept_decode_same d hKeptOom (u := ResidentAllocator.oomTrapFunction g)
      (by simp) hOomThere
  have hOomEq : oomAct = ResidentAllocator.oomTrapFunction g :=
    same_eq_of_locals_empty hOomSame rfl
  rw [hOomEq] at hOomAdapt
  obtain ⟨mcIdx, mcAct, mcFn, hMcMem, hMcSame, hMcCall, hMcAdapt, hMcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.magnitudeCountFunction)
      (by simp [bigNatAddSubHelpers]) hMC
  obtain ⟨mlIdx, mlAct, mlFn, hMlMem, hMlSame, hMlCall, hMlAdapt, hMlAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.magnitudeLowFunction)
      (by simp [bigNatAddSubHelpers]) hML
  obtain ⟨mhIdx, mhAct, mhFn, hMhMem, hMhSame, hMhCall, hMhAdapt, hMhAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.magnitudeHighFunction)
      (by simp [bigNatAddSubHelpers]) hMH
  have hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName :=
    callee_mem_of_valid d.valid d.closed hMcMem (hMcSame.body ▸ (by decide +kernel))
  have hNL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalLowName :=
    callee_mem_of_valid d.valid d.closed hMlMem (hMlSame.body ▸ (by decide +kernel))
  have hNH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalHighName :=
    callee_mem_of_valid d.valid d.closed hMhMem (hMhSame.body ▸ (by decide +kernel))
  obtain ⟨ncIdx, ncAct, ncFn, _, hNcSame, hNcCall, hNcAdapt, hNcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalCountFunction)
      (by simp [bigNatAddSubHelpers]) hNC
  obtain ⟨nlIdx, nlAct, nlFn, _, hNlSame, hNlCall, hNlAdapt, hNlAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalLowFunction)
      (by simp [bigNatAddSubHelpers]) hNL
  obtain ⟨nhIdx, nhAct, nhFn, _, hNhSame, hNhCall, hNhAdapt, hNhAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalHighFunction)
      (by simp [bigNatAddSubHelpers]) hNH
  have hIC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerCountName :=
    callee_mem_of_valid d.valid d.closed hMcMem (hMcSame.body ▸ (by decide +kernel))
  have hIL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerLowName :=
    callee_mem_of_valid d.valid d.closed hMlMem (hMlSame.body ▸ (by decide +kernel))
  have hIH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerHighName :=
    callee_mem_of_valid d.valid d.closed hMhMem (hMhSame.body ▸ (by decide +kernel))
  obtain ⟨icIdx, hIcCall⟩ := callIndex_of_mem_name d hIC
  obtain ⟨ilIdx, hIlCall⟩ := callIndex_of_mem_name d hIL
  obtain ⟨ihIdx, hIhCall⟩ := callIndex_of_mem_name d hIH
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hMem32 : (translated art.linked rows).memIs64 = false := by
    unfold Wasm.Module.memIs64 translated
    cases art.linked.memory <;> rfl
  let core : NatCoreInstalled art.linked (translated art.linked rows) := {
    validateCommonIdx := vcIdx, validateNaturalIdx := vnIdx,
    naturalCountIdx := ncIdx, naturalLowIdx := nlIdx, naturalHighIdx := nhIdx,
    makeNaturalIdx := mnIdx,
    validateCommonActual := vcAct, validateNaturalActual := vnAct,
    naturalLowActual := nlAct, naturalHighActual := nhAct,
    validateCommonFn := vcFn, validateNaturalFn := vnFn,
    naturalCountFn := ncFn, naturalLowFn := nlFn, naturalHighFn := nhFn,
    makeNaturalFn := mnFn,
    validateCommonFound := hVcCall, validateNaturalFound := hVnCall,
    naturalCountFound := hNcCall, naturalLowFound := hNlCall, naturalHighFound := hNhCall,
    makeNaturalFound := hMnCall,
    validateCommonSame := hVcSame, validateNaturalSame := hVnSame,
    naturalLowSame := hNlSame, naturalHighSame := hNhSame,
    validateCommonAdapted := hVcAdapt, validateNaturalAdapted := hVnAdapt,
    naturalCountAdapted := naturalCount_adapt_of_same hNcSame hNcAdapt,
    naturalLowAdapted := hNlAdapt, naturalHighAdapted := hNhAdapt,
    makeNaturalAdapted := makeNatural_adapt_of_same hMnSame hMnAdapt,
    validateCommonNotImp := by simp [hClosed],
    validateNaturalNotImp := by simp [hClosed],
    naturalCountNotImp := by simp [hClosed],
    naturalLowNotImp := by simp [hClosed],
    naturalHighNotImp := by simp [hClosed],
    makeNaturalNotImp := by simp [hClosed],
    validateCommonAt := by simpa [hClosed] using hVcAt,
    validateNaturalAt := by simpa [hClosed] using hVnAt,
    naturalCountAt := by simpa [hClosed] using hNcAt,
    naturalLowAt := by simpa [hClosed] using hNlAt,
    naturalHighAt := by simpa [hClosed] using hNhAt,
    makeNaturalAt := by simpa [hClosed] using hMnAt }
  exact ⟨{
    closed := hClosed, memory32 := hMem32, core := core,
    allocIdx := allocIdx, oomIdx := oomIdx, oneLimbIdx := olIdx, bigAllocIdx := baIdx,
    magCountIdx := mcIdx, magLowIdx := mlIdx, magHighIdx := mhIdx,
    intCountIdx := icIdx, intLowIdx := ilIdx, intHighIdx := ihIdx,
    allocFn := allocFn, oomFn := oomFn, oneLimbFn := olFn, bigAllocFn := baFn,
    magCountFn := mcFn, magLowActual := mlAct, magLowFn := mlFn,
    magHighActual := mhAct, magHighFn := mhFn,
    allocCall := hAllocCall, oomCall := hOomCall, oneLimbCall := hOlCall, bigAllocCall := hBaCall,
    magCountCall := hMcCall, magLowCall := hMlCall, magHighCall := hMhCall,
    intCountCall := hIcCall, intLowCall := hIlCall, intHighCall := hIhCall,
    allocAdapted := hAllocAdapt, allocFound := hAllocAt,
    oomAdapted := hOomAdapt, oomFound := hOomAt,
    oneLimbAdapted := allocateOneLimb_adapt_of_same hOlSame hOlAdapt, oneLimbFound := hOlAt,
    bigAllocAdapted := bigAllocate_adapt_of_same hBaSame hBaAdapt, bigAllocFound := hBaAt,
    magCountAdapted := magnitudeCount_adapt_of_same hMcSame hMcAdapt, magCountFound := hMcAt,
    magLowSame := hMlSame, magLowAdapted := hMlAdapt, magLowFound := hMlAt,
    magHighSame := hMhSame, magHighAdapted := hMhAdapt, magHighFound := hMhAt }⟩

/-- Whenever `ResidentBigNumeric.natAddFunction` survives pruning in `art.linked`,
extract the complete `NatAddInstalled` record at its exact `callIndex?`! -/
theorem natAddInstalled_of_decoded {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (there : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.natAddFunction.name) :
    ∃ (inst : NatAddInstalled art.linked (translated art.linked rows) g),
      FirTalos.callIndex? art.linked (.declaration ResidentBigNumeric.natAddFunction.name) =
        some inst.natAddIdx := by
  have hKeptNum := compiled_numericArith_ships compiled
  have hKeptBig := compiled_bigNatAddSub_ships compiled
  obtain ⟨addIdx, addAct, addFn, hAddMem, hAddSame, hAddCall, hAddAdapt, hAddAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.natAddFunction)
      (by simp [bigNatAddSubHelpers]) there
  have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  have hNS : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.naturalSumName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  have hMC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeCountName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  have hSC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.sumCarryFromName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  have hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  have hWS : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.writeSumFromName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  obtain ⟨nsIdx, nsAct, nsFn, hNsMem, hNsSame, hNsCall, hNsAdapt, hNsAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.naturalSumFunction)
      (by simp [numericArithHelpers]) hNS
  obtain ⟨scIdx, scAct, scFn, hScMem, hScSame, hScCall, hScAdapt, hScAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.sumCarryFromFunction)
      (by simp [bigNatAddSubHelpers]) hSC
  obtain ⟨wsIdx, wsAct, wsFn, _, hWsSame, hWsCall, hWsAdapt, hWsAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.writeSumFromFunction)
      (by simp [bigNatAddSubHelpers]) hWS
  have hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName :=
    callee_mem_of_valid d.valid d.closed hNsMem (hNsSame.body ▸ (by decide +kernel))
  have hML : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeLowName :=
    callee_mem_of_valid d.valid d.closed hScMem (hScSame.body ▸ (by decide +kernel))
  have hMH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeHighName :=
    callee_mem_of_valid d.valid d.closed hScMem (hScSame.body ▸ (by decide +kernel))
  obtain ⟨big⟩ := natBigCoreInstalled_of_mem compiled d frontier hVN hMN hBA hMC hML hMH
  exact ⟨{
    big := big,
    natSumIdx := nsIdx, sumCarryIdx := scIdx, writeSumIdx := wsIdx, natAddIdx := addIdx,
    natSumFn := nsFn, sumCarryActual := scAct, sumCarryFn := scFn,
    writeSumActual := wsAct, writeSumFn := wsFn,
    natAddActual := addAct, natAddFn := addFn,
    natSumCall := hNsCall, sumCarryCall := hScCall, writeSumCall := hWsCall,
    natSumAdapted := naturalSum_adapt_of_same hNsSame hNsAdapt, natSumFound := hNsAt,
    sumCarrySame := hScSame, sumCarryAdapted := hScAdapt, sumCarryFound := hScAt,
    writeSumSame := hWsSame, writeSumAdapted := hWsAdapt, writeSumFound := hWsAt,
    natAddSame := hAddSame, natAddAdapted := hAddAdapt, natAddFound := hAddAt }, hAddCall⟩

/-- Whenever `ResidentBigNumeric.natSubFunction` survives pruning in `art.linked`,
extract the complete `NatSubInstalled` record at its exact `callIndex?`! -/
theorem natSubInstalled_of_decoded {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (there : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.natSubFunction.name) :
    ∃ (inst : NatSubInstalled art.linked (translated art.linked rows) g),
      FirTalos.callIndex? art.linked (.declaration ResidentBigNumeric.natSubFunction.name) =
        some inst.natSubIdx := by
  have hKeptBig := compiled_bigNatAddSub_ships compiled
  obtain ⟨subIdx, subAct, subFn, hSubMem, hSubSame, hSubCall, hSubAdapt, hSubAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.natSubFunction)
      (by simp [bigNatAddSubHelpers]) there
  have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hCmp : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.compareName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hDS : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.differenceScanFromName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hDL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.differenceLowName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hDH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.differenceHighName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hWD : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.writeDifferenceFromName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  obtain ⟨cmpIdx, cmpAct, cmpFn, hCmpMem, hCmpSame, hCmpCall, hCmpAdapt, hCmpAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.compareFunction)
      (by simp [bigNatAddSubHelpers]) hCmp
  have hCmpAtT : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.compareAtName :=
    callee_mem_of_valid d.valid d.closed hCmpMem (hCmpSame.body ▸ (by decide +kernel))
  obtain ⟨caIdx, caAct, caFn, _, hCaSame, hCaCall, hCaAdapt, hCaAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.compareAtFunction)
      (by simp [bigNatAddSubHelpers]) hCmpAtT
  obtain ⟨dsIdx, dsAct, dsFn, hDsMem, hDsSame, hDsCall, hDsAdapt, hDsAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.differenceScanFromFunction)
      (by simp [bigNatAddSubHelpers]) hDS
  obtain ⟨dlIdx, dlAct, dlFn, _, hDlSame, hDlCall, hDlAdapt, hDlAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.differenceLowFunction)
      (by simp [bigNatAddSubHelpers]) hDL
  obtain ⟨dhIdx, dhAct, dhFn, _, hDhSame, hDhCall, hDhAdapt, hDhAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.differenceHighFunction)
      (by simp [bigNatAddSubHelpers]) hDH
  obtain ⟨wdIdx, wdAct, wdFn, _, hWdSame, hWdCall, hWdAdapt, hWdAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.writeDifferenceFromFunction)
      (by simp [bigNatAddSubHelpers]) hWD
  have hMC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeCountName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hML : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeLowName :=
    callee_mem_of_valid d.valid d.closed hDsMem (hDsSame.body ▸ (by decide +kernel))
  have hMH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeHighName :=
    callee_mem_of_valid d.valid d.closed hDsMem (hDsSame.body ▸ (by decide +kernel))
  obtain ⟨big⟩ := natBigCoreInstalled_of_mem compiled d frontier hVN hMN hBA hMC hML hMH
  exact ⟨{
    big := big,
    cmpAtIdx := caIdx, cmpIdx := cmpIdx, diffScanIdx := dsIdx, diffLowIdx := dlIdx,
    diffHighIdx := dhIdx, writeDiffIdx := wdIdx, natSubIdx := subIdx,
    cmpAtActual := caAct, cmpAtFn := caFn, cmpActual := cmpAct, cmpFn := cmpFn,
    diffScanActual := dsAct, diffScanFn := dsFn, diffLowActual := dlAct, diffLowFn := dlFn,
    diffHighActual := dhAct, diffHighFn := dhFn, writeDiffActual := wdAct, writeDiffFn := wdFn,
    natSubActual := subAct, natSubFn := subFn,
    cmpAtCall := hCaCall, cmpCall := hCmpCall, diffScanCall := hDsCall, diffLowCall := hDlCall,
    diffHighCall := hDhCall, writeDiffCall := hWdCall,
    cmpAtSame := hCaSame, cmpAtAdapted := hCaAdapt, cmpAtFound := hCaAt,
    cmpSame := hCmpSame, cmpAdapted := hCmpAdapt, cmpFound := hCmpAt,
    diffScanSame := hDsSame, diffScanAdapted := hDsAdapt, diffScanFound := hDsAt,
    diffLowSame := hDlSame, diffLowAdapted := hDlAdapt, diffLowFound := hDlAt,
    diffHighSame := hDhSame, diffHighAdapted := hDhAdapt, diffHighFound := hDhAt,
    writeDiffSame := hWdSame, writeDiffAdapted := hWdAdapt, writeDiffFound := hWdAt,
    natSubSame := hSubSame, natSubAdapted := hSubAdapt, natSubFound := hSubAt }, hSubCall⟩

end FirTalos.Linking.Joint.NatAddSub

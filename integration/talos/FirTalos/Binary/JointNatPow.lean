import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.LinkerNatPowExec
import FirTalos.Binary.FixedWidthNatContract
import FirTalos.Binary.JointNatAddSub.Ship

/-!
# Allocating Joint-Table Entry for Arbitrary-Precision `Nat.pow` over `tableHostIn`

Constructs the complete, unconditional `HelperEntry tablePrimitives tableHostIn` for
`Nat.pow` (`FirTalos.Linking.Joint.NatPow.entry`), with ZERO argument conditions in
`covers` and ZERO extra premises, covering both observing and bounded execution modes
(`JointTable.Mode`) across:

- `y = 0` (`1`), `x < 2` (`x`): immediate return in zero allocations,
- single-limb base with tagged exponent and 1-limb result (`x ^ y < 2^64`): immediate
  or single 40-byte `makeNatural` allocation (reuse / bump / OOM),
- power-of-two fast path (`powSingleBit`): exact `L`-limb single allocation + zero fill
  + top bit store (or marked OOM when `L ≥ 536870908` or heap full),
- `y ≥ 2^35` or `L_lo ≥ 536870907`: marked OOM trap before any allocation,
- `y = 1` with multi-limb `x`: fresh `cx`-limb copy (reuse / bump / OOM),
- general `2 ≤ y < 2^35` (`powGeneric`): 64-bit normalized interval limb bounds
  (`L_lo ≤ L ≤ L_hi ≤ L_lo + 1`), single-buffer Modes 0..3 (zero transient public heap
  allocations!), in-place MSB-first Comba squaring & multiply-by-base, and Mode 2/3
  promotion + Mode 1/2/3 finalization matching `allocateIn (allocateNatural · (x ^ y))`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatPow

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.HelperExports FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.FixedWidthNat
open FirTalos.Linking.Joint.NatBitwise
open FirTalos.Linking.NatPowMath
open FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (oomTrapFunction oomTrapName oomFrontierMark
  frontierFunction frontierName setFrontierFunction setFrontierName)
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps isTailCallStep helperTailCalls)
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Linker

open private requiredHelpers from Fir.Wasm.Emit.ResidentNatArithmetic
open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator
open private calls_of_declCalls declCalls from FirTalos.Binary.LinkerNatArith
open private natPair_external_host bounded_contradicts_oom
  natArith_present_nonempty natArith_required_names
  unpack_natPair_return unpack_natPair_trap
  from FirTalos.Binary.JointNatBitwise
open private callee_mem_of_valid from FirTalos.Binary.JointNatAddSub.Ship
open private hasNames_of_names plan_hasNames_of_old tailCall_rewriteFunction_name
  from FirTalos.Binary.FixedWidthNatContract

/-! ## Section 1: Host Side (`Pow.Typed`, `Pow.served`) -/

section HostSide

/-- Source declaration signature for `Nat.pow`: two lent objects, returns an owned object. -/
def Pow.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.pow ∧ TwoObjects m n

/-- Complete host-side `Served` proof for `Nat.pow` over `tableHostIn`. -/
theorem Pow.served : Served tablePrimitives tableHostIn Pow.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_nat reads_nat (f := Nat.pow) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

end HostSide

/-! ## Section 2: Linker Installation (`powInstalled`) -/

section LinkerShipping

/-- `ResidentNatArithmetic.powFunction` calls ONLY the 6 big-nat/numeric core helpers plus
the 3 allocator helpers (`oomTrapName`, `frontierName`, `setFrontierName`). -/
private theorem natPow_callees :
    Calls (fun nm =>
      nm = ResidentBigNumeric.validateNaturalName ∨
      nm = ResidentBigNumeric.naturalCountName ∨
      nm = ResidentBigNumeric.naturalLowName ∨
      nm = ResidentBigNumeric.naturalHighName ∨
      nm = ResidentNumeric.makeNaturalName ∨
      nm = ResidentBigNumeric.allocateName ∨
      nm = oomTrapName ∨
      nm = frontierName ∨
      nm = setFrontierName) ResidentNatArithmetic.powFunction.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have hAll : (declCalls ResidentNatArithmetic.powFunction.body).all (fun nm =>
      nm == ResidentBigNumeric.validateNaturalName ||
      nm == ResidentBigNumeric.naturalCountName ||
      nm == ResidentBigNumeric.naturalLowName ||
      nm == ResidentBigNumeric.naturalHighName ||
      nm == ResidentNumeric.makeNaturalName ||
      nm == ResidentBigNumeric.allocateName ||
      nm == oomTrapName ||
      nm == frontierName ||
      nm == setFrontierName) = true := by decide +kernel
  intro nm hNm
  have hB := (List.all_eq_true.mp hAll) nm hNm
  simp only [Bool.or_eq_true, beq_iff_eq] at hB
  rcases hB with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;> simp [h]

/-- Representative list carrying the 3 allocator helper names called by `powFunction`. -/
private def powAllocHelpers (g : Nat) : List FwFunction :=
  [oomTrapFunction g, frontierFunction g, setFrontierFunction g]

private theorem powAllocHelpers_settled (g : Nat) : ∀ f ∈ powAllocHelpers g, Settled f := by
  intro f hf
  simp only [powAllocHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by simp [oomTrapFunction]; decide,
      by simp [oomTrapFunction, Calls, CallsOne],
      by simp [oomTrapFunction, TailCall.containsDirectSelfTailCall,
        TailCall.instructionContainsDirectSelfTailCall]⟩
  · exact ⟨by simp [frontierFunction]; decide,
      by simp [frontierFunction, Calls, CallsOne],
      by simp [frontierFunction, TailCall.containsDirectSelfTailCall,
        TailCall.instructionContainsDirectSelfTailCall]⟩
  · exact ⟨by simp [setFrontierFunction]; decide,
      by simp [setFrontierFunction, trapWhenTrue, requireAligned, pagesForEnd, Calls, CallsOne],
      by simp [setFrontierFunction, trapWhenTrue, requireAligned, pagesForEnd,
        TailCall.containsDirectSelfTailCall, TailCall.instructionContainsDirectSelfTailCall]⟩

private theorem powAllocHelpers_real (g : Nat) : ∀ f ∈ powAllocHelpers g, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  simp only [powAllocHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by simp [oomTrapFunction], by simp [oomTrapFunction]; decide +kernel⟩
  · exact ⟨by simp [frontierFunction], by simp [frontierFunction]; decide +kernel⟩
  · exact ⟨by simp [setFrontierFunction], by simp [setFrontierFunction]; decide +kernel⟩

private theorem allocator_installs_powAllocHelpers {m out : FwModule}
    (ok : applyStep false .allocator m = .ok out) :
    ∃ g, Has out.functions (powAllocHelpers g) := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  have hPost : Post (fun out => ∃ g, Has out.functions (powAllocHelpers g))
      (ResidentAllocator.install m false) := by
    unfold ResidentAllocator.install
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals
      refine ⟨m.cacheGlobalCount + m.globals.size, fun f hf => ?_⟩
      simp only [powAllocHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;>
        exact ⟨_, Array.mem_append_right _ (by simp [ResidentAllocator.functions]), .refl _⟩
  exact hPost out ok'

/-- Order + presence invariant: either `.allocator` is still ahead (before `.natArithmeticAvailable`)
or all 3 allocator helpers (`oomTrapName`, `frontierName`, `setFrontierName`) are already present in `m.functions`. -/
private def PowAllocNamesReady (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  (.allocator ∈ ss ∧ ∀ s1 s2, ss = s1 ++ .natArithmeticAvailable :: s2 → .allocator ∈ s1) ∨
  HasNames m.functions (powAllocHelpers 0)

private theorem powAllocNamesReady_invariant : PlanInvariant (fun ss m => PowAllocNamesReady ss m) where
  probe h := h.imp id fun has f mem => by
    obtain ⟨g, hg, hName⟩ := has f mem
    simp only [probeModule]
    exact ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem hg), hName⟩
  step {s ss m out} plain h ok := by
    rcases h with ⟨hMem, hBef⟩ | hHas
    · by_cases hEq : s = .allocator
      · subst hEq
        obtain ⟨g, hHasG⟩ := allocator_installs_powAllocHelpers ok
        right
        intro f hf
        simp only [powAllocHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · obtain ⟨k, hk, hS⟩ := hHasG (oomTrapFunction g) (by simp [powAllocHelpers])
          exact ⟨k, hk, hS.name⟩
        · obtain ⟨k, hk, hS⟩ := hHasG (frontierFunction g) (by simp [powAllocHelpers])
          exact ⟨k, hk, hS.name⟩
        · obtain ⟨k, hk, hS⟩ := hHasG (setFrontierFunction g) (by simp [powAllocHelpers])
          exact ⟨k, hk, hS.name⟩
      · left
        refine ⟨(List.mem_cons.mp hMem).resolve_left (Ne.symm hEq), fun s1 s2 hSplit => ?_⟩
        have hIn := hBef (s :: s1) s2 (by rw [hSplit]; rfl)
        exact (List.mem_cons.mp hIn).resolve_left (Ne.symm hEq)
    · have hTrack := step_track (W := fun _ => False) plain (fun _ h => h.elim) m out ok
      exact .inr (hasNames_of_names hHas hTrack.names)
  tails {s ss m} n tail h := by
    rcases h with ⟨hMem, hBef⟩ | hHas
    · have hNe : s ≠ .allocator := by intro hE; subst hE; simp [isTailCallStep] at tail
      left
      refine ⟨(List.mem_cons.mp hMem).resolve_left (Ne.symm hNe), fun s1 s2 hSplit => ?_⟩
      have hIn := hBef (s :: s1) s2 (by rw [hSplit]; rfl)
      exact (List.mem_cons.mp hIn).resolve_left (Ne.symm hNe)
    · right
      intro f hf
      obtain ⟨g, hGMem, hName⟩ := hHas f hf
      obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
      have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
      have hEq := (Array.getElem?_eq_some_iff.mp hAt).2
      unfold helperTailCalls; dsimp only
      by_cases hIdx : i < n
      · refine ⟨g, Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩, hName⟩
      · refine ⟨(TailCall.rewriteFunction g).1,
          Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩,
          (tailCall_rewriteFunction_name g).trans hName⟩
  plan {xs ss m out} plain h ok := by
    rcases persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, _, r⟩
    · have hNil : xs.toList = [] := by rw [Array.isEmpty_iff.mp hEmpty]
      rw [hNil, List.nil_append] at h; exact h
    · rcases h with ⟨hMem, hBef⟩ | hHas
      · by_cases hInXs : .allocator ∈ xs.toList
        · have hStep : ∀ {ys : List ResidentLinker.Step} {a b : FwModule},
              (∀ t ∈ ys, isTailCallStep t = false) → .allocator ∈ ys →
              applySteps false ys a = .ok b →
              ∀ f ∈ powAllocHelpers 0, ∃ k ∈ b.functions, k.name = f.name ∧ k.body ≠ [] := by
            intro ys
            induction ys with
            | nil => intro _ _ _ hm; cases hm
            | cons t ts ih =>
              intro a b pl hm run
              rw [applySteps] at run
              obtain ⟨mid, h1, h2⟩ := Linker.bind_ok run
              have pl' : ∀ u ∈ ts, isTailCallStep u = false := fun u hu => pl u (List.mem_cons_of_mem _ hu)
              by_cases ht : t = .allocator
              · subst ht
                obtain ⟨g, hHasG⟩ := allocator_installs_powAllocHelpers h1
                have hTr := steps_track (W := fun _ => False) ts
                  (fun u hu => ⟨pl' u hu, fun _ h => h.elim⟩) mid b h2
                intro f hf
                simp only [powAllocHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
                have hPick : ∃ f' ∈ powAllocHelpers g, f'.name = f.name := by
                  rcases hf with rfl | rfl | rfl
                  · exact ⟨oomTrapFunction g, by simp [powAllocHelpers], rfl⟩
                  · exact ⟨frontierFunction g, by simp [powAllocHelpers], rfl⟩
                  · exact ⟨setFrontierFunction g, by simp [powAllocHelpers], rfl⟩
                obtain ⟨f', hf', hfn⟩ := hPick
                obtain ⟨k0, hk0, hSame0⟩ := hHasG f' hf'
                have hSet0 : Settled k0 := hSame0.settled (powAllocHelpers_settled g f' hf')
                have hNe0 : k0.body ≠ [] := hSame0.body ▸ (powAllocHelpers_real g f' hf').1
                obtain ⟨k, hk, hKSame⟩ := hTr.stay k0 hk0 hSet0
                exact ⟨k, hk, (hKSame.name.trans hSame0.name).trans hfn, hKSame.body ▸ hNe0⟩
              · exact ih pl' ((List.mem_cons.mp hm).resolve_left (Ne.symm ht)) h2
          have hP := hStep (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hInXs r.steps
          refine .inr fun f hf => ?_
          obtain ⟨g, hg, hgn, hgne⟩ := hP f hf
          obtain ⟨outFns, _, hEq⟩ := r.functions
          obtain ⟨i, hlt, rfl⟩ := Array.mem_iff_getElem.mp hg
          have hBig : m.functions.size + 1 ≤ i := by
            rcases Nat.lt_trichotomy i m.functions.size with hSm | rfl | hBg
            · have hHdr := r.headers i hSm
              rw [getElem!_pos p.functions i hlt] at hHdr
              exact absurd hHdr hgne
            · have hPrb := r.probe
              rw [getElem!_pos p.functions _ hlt] at hPrb
              have hHlp := (powAllocHelpers_real 0 f hf).2
              rw [← hgn, hPrb] at hHlp
              exact absurd hHlp (by decide +kernel)
            · exact hBg
          refine ⟨p.functions[i], ?_, hgn⟩
          rw [hEq]
          refine Array.mem_append_right _ (Array.mem_iff_getElem.mpr
            ⟨i - (m.functions.size + 1), by simp; omega, ?_⟩)
          rw [Array.getElem_extract]; congr 1; omega
        · left
          refine ⟨(List.mem_append.mp hMem).resolve_left hInXs, fun s1 s2 hSplit => ?_⟩
          have hIn := hBef (xs.toList ++ s1) s2 (by rw [List.append_assoc, hSplit])
          exact (List.mem_append.mp hIn).resolve_left hInXs
      · exact .inr (plan_hasNames_of_old r hHas)

/-- Direct out-of-line installation proof for `ResidentNatArithmetic.powFunction`. -/
def powInstalled : HelperInstalled (· = .declaration ``Nat.pow)
    (fun _ _ p fs => p = [.call (.declaration ResidentNatArithmetic.powFunction.name)] ∧
      fs = [ResidentNatArithmetic.powFunction]) :=
  .of_steps (fun _ ss m => PowAllocNamesReady ss m) (fun _ _ _ => True)
    (fun _ => powAllocNamesReady_invariant) (fun _ => .any)
    (start := by
      intro program entries art p s d _ _ _
      have hAllocInCommon : .allocator ∈ (ResidentLinker.availableCommonSteps (prepare art.source)).toList := by
        unfold ResidentLinker.availableCommonSteps
        rw [Array.toList_filter]
        exact List.mem_filter.mpr ⟨by simp [ResidentLinker.commonSteps], rfl⟩
      have hNoNatArithInCommon : .natArithmeticAvailable ∉ (ResidentLinker.availableCommonSteps (prepare art.source)).toList := by
        intro hIn
        unfold ResidentLinker.availableCommonSteps at hIn
        rw [Array.toList_filter] at hIn
        have hMem := (List.mem_filter.mp hIn).1
        simp [ResidentLinker.commonSteps] at hMem
      have hStepsEq : (Linker.artifactFrontPolicy art entries).steps.toList =
          (ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
          ResidentLinker.closedApplicationFamilySteps.toList := by
        simp [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy]
      refine ⟨.inl ⟨?_, ?_⟩, trivial⟩
      · rw [hStepsEq]; exact List.mem_append_left _ hAllocInCommon
      · intro s1 s2 hSplit
        rw [hStepsEq] at hSplit
        rcases List.append_eq_append_iff.mp hSplit with ⟨u, hS1, _⟩ | ⟨u, hA, hTail⟩
        · rw [hS1]; exact List.mem_append_left _ hAllocInCommon
        · cases u with
          | nil =>
            simp only [List.append_nil] at hA
            rw [← hA]; exact hAllocInCommon
          | cons hd tl =>
            simp only [List.cons_append, List.cons.injEq] at hTail
            have hMemNat : .natArithmeticAvailable ∈ (ResidentLinker.availableCommonSteps (prepare art.source)).toList := by
              rw [hA, ← hTail.1]; simp
            exact absurd hMemNat hNoNatArithInCommon)
    (step := by
      rintro _ _ rfl s nc light ss m out hInv ok
      have tracked : Slots ``Nat.pow ``Nat.pow m.functions out.functions ∨
          (Rooted out.functions ResidentNatArithmetic.powFunction ∧
           Slots ``Nat.pow ResidentNatArithmetic.powFunction.name m.functions out.functions) := by
        by_cases belongs : s = .natArithmeticAvailable
        · subst s
          have hHasAlloc : HasNames m.functions (powAllocHelpers 0) := by
            rcases hInv with ⟨_, hBef⟩ | hHas
            · have hIn := hBef [] ss rfl; simp at hIn
            · exact hHas
          rcases natArith_direct_slots (n := ``Nat.pow) (.inr (.inr rfl)) ok with same | ⟨enabled, slots⟩
          · exact .inl same
          · right
            have hNonempty := natArith_present_nonempty
              (by simp [ResidentNatArithmetic.externalDeclarations]) enabled
            have hMemPow : ResidentNatArithmetic.powFunction ∈ out.functions :=
              (FirTalos.Linking.NatMulDiv.natArithmeticAvailable_installs_op .pow enabled ok).1
            have hHasOut := hasNames_of_names hHasAlloc
              (step_track (W := fun _ => False) light (fun _ h => h.elim) m out ok).names
            refine ⟨⟨⟨_, hMemPow, .refl _⟩, natPow_invariants.settled, ?_, natPow_invariants.helper, by decide⟩,
              by exact slots⟩
            exact natPow_callees.imp (fun nm hNm => by
              rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact natArith_required_names (CompiledAbi.mapError_ok ok) hNonempty (by simp [requiredHelpers])
              · exact natArith_required_names (CompiledAbi.mapError_ok ok) hNonempty (by simp [requiredHelpers])
              · exact natArith_required_names (CompiledAbi.mapError_ok ok) hNonempty (by simp [requiredHelpers])
              · exact natArith_required_names (CompiledAbi.mapError_ok ok) hNonempty (by simp [requiredHelpers])
              · exact natArith_required_names (CompiledAbi.mapError_ok ok) hNonempty (by simp [requiredHelpers])
              · exact natArith_required_names (CompiledAbi.mapError_ok ok) hNonempty (by simp [requiredHelpers])
              · exact hHasOut (oomTrapFunction 0) (by simp [powAllocHelpers])
              · exact hHasOut (frontierFunction 0) (by simp [powAllocHelpers])
              · exact hHasOut (setFrontierFunction 0) (by simp [powAllocHelpers])) _
        · left
          exact natArith_other_step_slots_id (by simp [NatArithDecl]) nc light (by simp)
            (fun _ => belongs) (by simp) ok
      rcases tracked with same | ⟨root, replaced⟩
      · refine ⟨_, .inl rfl, fun i h at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := same i h at_
        exact ⟨g, there, (slot cells).2⟩
      · refine ⟨_, .inr ⟨[ResidentNatArithmetic.powFunction], ⟨rfl, rfl⟩, by simpa using root,
          by simp [Calls, CallsOne]⟩, fun i h at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := replaced i h at_
        exact ⟨g, there, (slot cells).2⟩)
    (finish := by
      rintro _ _ _ _ _ _ ⟨_, rfl⟩ _ there
      exact there ResidentNatArithmetic.powFunction rfl)

end LinkerShipping

/-! ## Section 3: `Operation` and `HelperEntry tablePrimitives tableHostIn` -/

section Entry

private theorem operation_pow {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l powIdx : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {z : Shape} {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    {powActual : FwFunction} {powFn : Wasm.Function}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hOrig : hosted.symbolic.imports[l]? = some row)
    (hAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external ``Nat.pow)
    (hTwo : TwoObjects mod ``Nat.pow)
    (inst : PowCoreInstalled art.linked (translated art.linked rows) g)
    (hSame : Same ResidentNatArithmetic.powFunction powActual)
    (hAdapt : FirTalos.function art.linked powActual = .ok powFn)
    (hFound : (translated art.linked rows).funcs[powIdx]? = some powFn)
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l [.call powIdx] := by
  set n := translated art.linked rows
  set start := linkedReportFinish art.linked
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have emitted : FirTalos.ExecSteps.Emitted n := translated_emitted site.bytes
  obtain ⟨op, hHostAt, hOpName, hNotPanic, hParams, hParamsLen, hResultsLen⟩ :=
    natPair_external_host site hOrig hAt hKey hTwo
  obtain ⟨hf', hAt', hReturns, hTraps⟩ := mode.row hHostAt
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp; simp [Word32.ofUInt32]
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
        obtain ⟨uL, uR, x, y, e, hArgs, hRepL, hRepR, hBlkL, _, hSilent, hOutcome⟩ :=
          unpack_natPair_return site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 Nat.pow))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
        have hPowEq : x.pow y = x ^ y := rfl
        rw [hPowEq] at hOutcome
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hRef := pow_allocating_refines store.allocating (store.viewGrow rel)
          (fun rel' => mode.cutOom rel rel') inst hSame hAdapt hFound rel hMemRel hRepL hRepR hBlkL (tail := tail)
        cases hRef with
        | immediate hFits hRun =>
          rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
          · obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut', hWordEq, hWordEq] at hRan
            let resW := Word32.encodeImmediate (x ^ y) hFits
            refine .inl ⟨b, { t with values := .i32 (UInt32.ofNat resW.value) :: tail },
              store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x ^ y) hFits').value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat resW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail, resW]
              rw [hTakeOut]; exact more.withValues _
            · rw [← hTvals] at hRan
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
            · rw [← hTvals] at hRan
              exact walk_call hClosed emitted hRan
        | oom hLarge hNoRoom bOom hCutOom hViewOom hTrap =>
          rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
          · rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
            · omega
            · exact False.elim (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom)
          · obtain ⟨N, hTrap⟩ := hTrap
            have hT := hTrap N (Nat.le_refl _)
            rw [hWordEq, hWordEq, ← hTvals] at hT
            exact .inr fun rest frames => exhausts_call_trap emitted hT (hCutOom hCut) hViewOom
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
        obtain ⟨uL, uR, x, y, hArgs, hRepL, hRepR, hBlkL, _, hLarge, err, hAlErr⟩ :=
          unpack_natPair_trap site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 Nat.pow))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
            (store.exhausted a' ended)
        have hPowEq : x.pow y = x ^ y := rfl
        rw [hPowEq] at hLarge hAlErr
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hRef := pow_allocating_refines store.allocating (store.viewGrow rel)
          (fun rel' => mode.cutOom rel rel') inst hSame hAdapt hFound rel hMemRel hRepL hRepR hBlkL (tail := tail)
        cases hRef with
        | immediate hFits _ => omega
        | allocated _ _ _ _ _ hAlOk _ _ => rw [hAlOk] at hAlErr; cases hAlErr
        | oom _ _ bOom hCutOom hViewOom hTrap =>
          obtain ⟨N, hTrap⟩ := hTrap
          have hT := hTrap N (Nat.le_refl _)
          rw [hWordEq, hWordEq, ← hTvals] at hT
          exact fun rest frames => exhausts_call_trap emitted hT (hCutOom hCut) hViewOom

/-- Complete unconditional allocating `HelperEntry tablePrimitives tableHostIn` for `Nat.pow`. -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn where
  covers mod t := ∃ n, t = .declaration n ∧ Pow.Typed mod n
  owns t := t = .declaration ``Nat.pow
  owned := by rintro _ _ ⟨_, rfl, rfl, _⟩; rfl
  make _ _ p fs := p = [.call (.declaration ResidentNatArithmetic.powFunction.name)] ∧
    fs = [ResidentNatArithmetic.powFunction]
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; rintro ⟨_, h⟩; cases h
  ordinary := by
    rintro _ _ d attr ⟨_, eq, rfl, d', attr', found', ext', hNotPanic, _⟩ found ext
    cases eq; cases Option.some.inj (found.symm.trans found')
    cases (by injection ext.symm.trans ext' : attr = attr'); exact hNotPanic
  free := by
    rintro _ _ _ _ ⟨_, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact natPow_invariants.free
  falls := by
    rintro _ _ _ _ ⟨rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact Pow.served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact Pow.served.related p t }
  installed := powInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.pow := by
      have eq' : targetOf art.source row = .declaration ``Nat.pow := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration ``Nat.pow := eq
    rw [teq] at made
    obtain ⟨hCall, rfl⟩ := made
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hCall
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨actual, there, move⟩ := moved ResidentNatArithmetic.powFunction (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move natPow_invariants.still) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have hBodyEq : k.body = ResidentNatArithmetic.powFunction.body := same.body
    have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    obtain ⟨inst⟩ := powCoreInstalled_of_mem site.compiled site.bytes site.frontier hVN hNC hMN hBA
    exact operation_pow site orig at_ key hTwo inst same adapt func store mode

end Entry

end FirTalos.Linking.Joint.NatPow

import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointNatAddSub
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.JointStringSize
import FirTalos.Binary.JointTable
import FirTalos.Binary.LinkerArrayWriteFull
import FirTalos.Binary.ReleaseInstalled

/-! Linked allocator and core-name facts shared by the private Array.push proof. -/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayAlloc

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.CompiledAbi (mapError_ok)
open FirTalos.Binary.HelperStays FirTalos.Binary.HelperExports FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Linking.Joint.StringRead (plan_probed_helper_local)
open FirTalos.Linking.Joint.NatAddSub (compiled_oomTrap_ships)
open private splitList from FirTalos.Binary.JointStringSize
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction allocateName oomTrapFunction oomTrapName)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps isTailCallStep helperTailCalls transform
  from Fir.Wasm.Emit.ResidentLinker
open private internalizeSelected functionsFor trustedCalls from Fir.Wasm.Emit.ResidentArray
open private mem_selectedHelperNames_of_mem mem_selectedHelperNames_allocateEmpty
  mem_selectedHelperNames_swapElements internalizeSelected_trusted_decomp
  from FirTalos.Binary.LinkerArrayWrite

private theorem allocator_installs_oomTrap {m out : FwModule}
    (ok : applyStep false .allocator m = .ok out) :
    ∃ g, ResidentAllocator.oomTrapFunction g ∈ out.functions ∧
      ResidentAllocator.allocateFunction g ∈ out.functions ∧
      ResidentAllocator.recycleFunction g ∈ out.functions := by
  unfold applyStep at ok; dsimp only at ok
  have h := mapError_ok ok
  have hP : Post (fun o => ∃ g, ResidentAllocator.oomTrapFunction g ∈ o.functions ∧
      ResidentAllocator.allocateFunction g ∈ o.functions ∧
      ResidentAllocator.recycleFunction g ∈ o.functions) (ResidentAllocator.install m false) := by
    unfold ResidentAllocator.install
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals
      refine ⟨m.cacheGlobalCount + m.globals.size, ?_, ?_, ?_⟩ <;>
        exact Array.mem_append_right _ (by simp [ResidentAllocator.functions])
  exact hP out h

/-- Shared `PlanInvariant` for all `Array` write/alloc operations:
1. No checked or strict array step (`.arraysStrict`, `.arraysTrustedStrict`, `.arraysAvailable`)
   remains in `ss`.
2. Either `oomTrapName`, `allocateName`, and `recycleName` are already present in `m.functions`,
   or `.allocator` appears in `ss` strictly before `.arraysTrustedAvailable`. -/
def ArrayStepsReady (_source : FwModule) (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  (∀ s ∈ ss, s ≠ .arraysStrict ∧ s ≠ .arraysTrustedStrict ∧ s ≠ .arraysAvailable) ∧
  ((∃ g ∈ m.functions, g.name = ResidentAllocator.oomTrapName) ∧
   (∃ g ∈ m.functions, g.name = ResidentAllocator.allocateName) ∧
   (∃ g ∈ m.functions, g.name = ResidentAllocator.recycleName) ∨
    ∃ pre post, ss = pre ++ .allocator :: post ∧ .arraysTrustedAvailable ∉ pre)

private theorem isHelper_oomTrapName : isHelper ResidentAllocator.oomTrapName = true := by
  unfold ResidentAllocator.oomTrapName isHelper; decide +kernel

private theorem isHelper_recycleName : isHelper ResidentAllocator.recycleName = true := by
  unfold ResidentAllocator.recycleName isHelper; decide +kernel

theorem arrayStepsReady_invariant (source : FwModule) :
    PlanInvariant (ArrayStepsReady source) where
  probe {ss m} h := by
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨⟨g1, h1, e1⟩, ⟨g2, h2, e2⟩, ⟨g3, h3, e3⟩⟩ | hOrd
    · left
      exact ⟨⟨{ g1 with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem h1), e1⟩,
        ⟨{ g2 with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem h2), e2⟩,
        ⟨{ g3 with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem h3), e3⟩⟩
    · exact .inr hOrd
  step {s ss m out} light h ok := by
    refine ⟨fun t ht => h.1 t (List.mem_cons_of_mem s ht), ?_⟩
    rcases h.2 with ⟨⟨g1, h1, e1⟩, ⟨g2, h2, e2⟩, ⟨g3, h3, e3⟩⟩ | ⟨pre, post, hSplit, hNoArr⟩
    · left
      have tr := step_track (W := fun _ => False) light (fun _ x => x.elim) m out ok
      obtain ⟨g1', h1', n1'⟩ := tr.names g1 h1
      obtain ⟨g2', h2', n2'⟩ := tr.names g2 h2
      obtain ⟨g3', h3', n3'⟩ := tr.names g3 h3
      exact ⟨⟨g1', h1', n1'.trans e1⟩, ⟨g2', h2', n2'.trans e2⟩, ⟨g3', h3', n3'.trans e3⟩⟩
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hSplit
        obtain ⟨rfl, rfl⟩ := hSplit
        obtain ⟨k, hOom, hAlloc, hRec⟩ := allocator_installs_oomTrap ok
        exact .inl ⟨⟨_, hOom, rfl⟩, ⟨_, hAlloc, rfl⟩, ⟨_, hRec, rfl⟩⟩
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hSplit
        obtain ⟨rfl, rfl⟩ := hSplit
        exact .inr ⟨pre', post, rfl, fun hMem => hNoArr (List.mem_cons_of_mem _ hMem)⟩
  tails {s ss m} k hTail h := by
    have keepName : ∀ {nm : Name}, (∃ g ∈ m.functions, g.name = nm) →
        ∃ g ∈ (helperTailCalls k m).functions, g.name = nm := by
      rintro nm ⟨g, hG, hEq⟩
      obtain ⟨idx, hLt, rfl⟩ := Array.mem_iff_getElem.mp hG
      refine ⟨(helperTailCalls k m).functions[idx]'(by simp [helperTailCalls, hLt]),
        Array.getElem_mem (by simp [helperTailCalls, hLt]), ?_⟩
      simp only [helperTailCalls, Array.getElem_mapIdx]
      split
      · exact hEq
      · unfold TailCall.rewriteFunction; split <;> exact hEq
    refine ⟨fun t ht => h.1 t (List.mem_cons_of_mem s ht), ?_⟩
    rcases h.2 with ⟨h1, h2, h3⟩ | ⟨pre, post, hSplit, hNoArr⟩
    · exact .inl ⟨keepName h1, keepName h2, keepName h3⟩
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hSplit
        obtain ⟨rfl, _⟩ := hSplit
        simp [isTailCallStep] at hTail
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hSplit
        obtain ⟨rfl, rfl⟩ := hSplit
        exact .inr ⟨pre', post, rfl, fun hMem => hNoArr (List.mem_cons_of_mem _ hMem)⟩
  plan {xs ss m out} light h ok := by
    refine ⟨fun t ht => h.1 t (List.mem_append_right _ ht), ?_⟩
    rcases persistentPlan xs m out ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil, List.nil_append] at h
      exact h.2
    · have keepOne : ∀ {nm : Name}, isHelper nm = true → (∃ g ∈ m.functions, g.name = nm) →
          ∃ g ∈ out.functions, g.name = nm := by
        rintro nm hH ⟨g, hG, hEq⟩
        have tr := steps_track (W := fun _ => False) xs.toList
          (fun t mem => ⟨light t (by simpa using mem), fun _ x => x.elim⟩) (probeModule m) p r.steps
        obtain ⟨g', hG', hName⟩ := tr.names _ (Array.mem_push_of_mem _ (Array.mem_map_of_mem hG))
        exact plan_probed_helper_local r light hH ⟨g', hG', hName.trans hEq⟩
      rcases h.2 with ⟨h1, h2, h3⟩ | ⟨pre, post, hSplit, hNoArr⟩
      · exact .inl ⟨keepOne isHelper_oomTrapName h1,
          keepOne isHelper_allocateName h2, keepOne isHelper_recycleName h3⟩
      · rcases splitList hSplit with ⟨pre1, post1, hXs, _⟩ | ⟨pre2, rfl, hSs⟩
        · left
          have hInP : (∃ g ∈ p.functions, g.name = ResidentAllocator.oomTrapName) ∧
              (∃ g ∈ p.functions, g.name = ResidentAllocator.allocateName) ∧
              (∃ g ∈ p.functions, g.name = ResidentAllocator.recycleName) := by
            have hSteps : ∀ (steps : List ResidentLinker.Step)
                (_ : ∀ s ∈ steps, isTailCallStep s = false) {a b : FwModule},
                applySteps false steps a = .ok b →
                ∀ p1 p2, steps = p1 ++ .allocator :: p2 →
                (∃ g ∈ b.functions, g.name = ResidentAllocator.oomTrapName) ∧
                (∃ g ∈ b.functions, g.name = ResidentAllocator.allocateName) ∧
                (∃ g ∈ b.functions, g.name = ResidentAllocator.recycleName) := by
              intro steps
              induction steps with
              | nil => intro _ _ _ _ p1 _ hE; cases p1 <;> simp at hE
              | cons st tl ih =>
                intro lS a b ok1 p1 p2 hE
                rw [applySteps] at ok1
                obtain ⟨mid, h1, h2⟩ := bind_ok ok1
                have lTl : ∀ t ∈ tl, isTailCallStep t = false := fun t ht => lS t (List.mem_cons_of_mem st ht)
                cases p1 with
                | nil =>
                  simp only [List.nil_append, List.cons.injEq] at hE
                  obtain ⟨rfl, rfl⟩ := hE
                  obtain ⟨k, hOom, hAlloc, hRec⟩ := allocator_installs_oomTrap h1
                  have tr := steps_track (W := fun _ => False) tl
                    (fun t mem => ⟨lTl t mem, fun _ x => x.elim⟩) mid b h2
                  obtain ⟨g1', h1', n1'⟩ := tr.names _ hOom
                  obtain ⟨g2', h2', n2'⟩ := tr.names _ hAlloc
                  obtain ⟨g3', h3', n3'⟩ := tr.names _ hRec
                  exact ⟨⟨g1', h1', n1'⟩, ⟨g2', h2', n2'⟩, ⟨g3', h3', n3'⟩⟩
                | cons q0 p1' =>
                  simp only [List.cons_append, List.cons.injEq] at hE
                  obtain ⟨rfl, rfl⟩ := hE
                  exact ih lTl h2 p1' p2 rfl
            exact hSteps xs.toList (fun s hs => light s (by simpa using hs)) r.steps pre1 post1 hXs
          exact ⟨plan_probed_helper_local r light isHelper_oomTrapName hInP.1,
            plan_probed_helper_local r light isHelper_allocateName hInP.2.1,
            plan_probed_helper_local r light isHelper_recycleName hInP.2.2⟩
        · exact .inr ⟨pre2, post, hSs, fun hMem => hNoArr (List.mem_append_right _ hMem)⟩

theorem arrayStepsReady_start {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {p s : FwModule} {d : ResidentPanicReport.Descriptor}
    (_ : compileBinaryArtifact program entries = .ok art)
    (_ : ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d))
    (_ : Linker.Front (Linker.artifactFrontPolicy art entries) p s) :
    ArrayStepsReady (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s := by
  have hNoOther := closedApplicationAvailablePolicy_no_other_array_steps (prepare art.source)
    (entries.map Fir.Wasm.Symbol.binaryName)
  have hPolicy : (Linker.artifactFrontPolicy art entries).steps =
      (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
        (entries.map Fir.Wasm.Symbol.binaryName)).steps := rfl
  refine ⟨fun st hst => ⟨fun he => hNoOther.1 (he ▸ hPolicy ▸ hst),
      fun he => hNoOther.2.1 (he ▸ hPolicy ▸ hst),
      fun he => hNoOther.2.2 (he ▸ hPolicy ▸ hst)⟩, .inr ?_⟩
  let p : ResidentLinker.Step → Bool := fun step =>
    match step with
    | .getTag => (prepare art.source).runtimeOperations.contains .getTag
    | .isShared => (prepare art.source).runtimeOperations.contains .isShared
    | _ => true
  have hCommonSplit : ResidentLinker.commonSteps.toList =
      [.getTag, .isShared, .getObjTagNatAvailable, .readProjections] ++ .allocator ::
      [.closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters, .cacheSets, .scalarBoxesAvailable] := rfl
  refine ⟨[.getTag, .isShared, .getObjTagNatAvailable, .readProjections].filter p,
    [.closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters, .cacheSets, .scalarBoxesAvailable].filter p ++
      ResidentLinker.closedApplicationFamilySteps.toList, ?_, ?_⟩
  · change ((ResidentLinker.commonSteps.filter p) ++ ResidentLinker.closedApplicationFamilySteps).toList = _
    rw [Array.toList_append, Array.toList_filter, hCommonSplit, List.filter_append,
      List.filter_cons_of_pos (show p .allocator = true from rfl), List.append_assoc, List.cons_append]
  · intro hMem
    have hIn := (List.mem_filter.mp hMem).1
    simp at hIn

/-- `Make` relation for `Array.mkEmpty` and `Array.emptyWithCapacity`:
a call to `n` becomes `[.call (.declaration (arrayWriteHelper n).name)]` with primary
helper `[arrayWriteHelper n]`. -/
private theorem transform_ok {ε : Type} [Repr ε] {label : String}
    {link : FwModule → Except ε FwModule} {m out : FwModule}
    (h : transform label link m = .ok out) : link m = .ok out :=
  mapError_ok h

private theorem array_step_requires_core_names {m out : FwModule}
    (ok : applyStep false .arraysTrustedAvailable m = .ok out) :
    (∃ g ∈ out.functions, g.name = ResidentAllocator.allocateName) ∧
    (∃ g ∈ out.functions, g.name = ResidentAllocator.oomTrapName) ∧
    (∃ g ∈ out.functions, g.name = ResidentAllocator.recycleName) ∧
    (∃ g ∈ out.functions, g.name = ResidentReferenceCount.incrementOnceName) ∧
    (∃ g ∈ out.functions, g.name = ResidentRelease.decrementOnceName) := by
  have tr := step_track (W := fun _ => False) rfl (fun _ x => x.elim) m out ok
  have hasOfAny : ∀ nm : Name, m.functions.any (·.name == nm) = true →
      ∃ g ∈ out.functions, g.name = nm := by
    intro nm hAny
    obtain ⟨i, hL, hE⟩ := Array.any_eq_true.mp hAny
    obtain ⟨g, hG, nEq⟩ := tr.names _ (Array.getElem_mem hL)
    exact ⟨g, hG, nEq.trans (beq_iff_eq.mp hE)⟩
  unfold applyStep at ok; dsimp only at ok
  have ok' := mapError_ok ok
  unfold ResidentArray.internalizeAvailableTrusted at ok'
  have hP : Post (fun _ =>
      m.functions.any (·.name == ResidentAllocator.allocateName) = true ∧
      m.functions.any (·.name == ResidentAllocator.oomTrapName) = true ∧
      m.functions.any (·.name == ResidentAllocator.recycleName) = true ∧
      m.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true ∧
      m.functions.any (·.name == ResidentRelease.decrementOnceName) = true)
      (internalizeSelected m (ResidentArray.availableExternalDeclarations.filter fun d =>
        m.imports.any (·.declaration? == some d)) trustedCalls false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    cases hCheck : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
        m.functions.any (·.name == ResidentAllocator.recycleName) &&
        m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
    | false => exact Post.throwBind
    | true =>
      simp only [Bool.and_eq_true] at hCheck
      cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
      | false =>
        simp only [↓reduceIte]
        exact Post.throwBind
      | true =>
        simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
        intro o hOk
        simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
          Bind.bind, Except.bind, Pure.pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at hOk
        cases hN1 : m.functions.any (·.name == ResidentNumeric.validateNaturalName)
        · simp [hN1] at hOk
        simp only [hN1, ↓reduceIte] at hOk
        cases hN2 : m.functions.any (·.name == ResidentNumeric.naturalLowName)
        · simp [hN2] at hOk
        simp only [hN2, ↓reduceIte] at hOk
        cases hN3 : m.functions.any (·.name == ResidentNumeric.naturalHighName)
        · simp [hN3] at hOk
        simp only [hN3, ↓reduceIte] at hOk
        cases hInc : m.functions.any (·.name == ResidentReferenceCount.incrementOnceName)
        · simp [hInc] at hOk
        simp only [hInc, ↓reduceIte] at hOk
        cases hDec : m.functions.any (·.name == ResidentRelease.decrementOnceName)
        · simp [hDec] at hOk
        exact ⟨hCheck.1.1, hCheck.2, hCheck.1.2, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP out ok'
  exact ⟨hasOfAny _ h1, hasOfAny _ h2, hasOfAny _ h3, hasOfAny _ h4, hasOfAny _ h5⟩
theorem site_allocator_and_oom_decoded {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hClosed : art.linked.imports = #[])
    {allocIdx oomIdx : Nat}
    (hAllocCall : FirTalos.callIndex? art.linked (.declaration allocateName) = some allocIdx)
    (hOomCall : FirTalos.callIndex? art.linked (.declaration oomTrapName) = some oomIdx) :
    ∃ gAlloc gOom,
      FirTalos.function art.linked (allocateFunction g) = .ok gAlloc ∧
      (translated art.linked rows).funcs[allocIdx]? = some gAlloc ∧
      FirTalos.function art.linked (oomTrapFunction g) = .ok gOom ∧
      (translated art.linked rows).funcs[oomIdx]? = some gOom := by
  have hR := decoded_rows site.bytes
  have hThere : ∀ {nm : Name} {i : Nat},
      FirTalos.callIndex? art.linked (.declaration nm) = some i →
      ∃ f ∈ art.linked.functions, f.name = nm := by
    intro nm i index
    obtain ⟨j, lt, eq, _⟩ := Linker.defined_target index (by simp [hClosed])
    injection eq with eq
    exact ⟨_, Array.getElem_mem lt, eq.symm⟩
  obtain ⟨iA, gAlloc, hIdxA, hAtA, hCodeA⟩ := found_by_name hR hClosed site.frontier.allocator
  rw [show (allocateFunction g).name = allocateName from rfl, hAllocCall] at hIdxA
  cases hIdxA
  have hKeptOom := compiled_oomTrap_ships site.compiled site.bytes.valid site.frontier
  obtain ⟨fO, hMemO, hSameO⟩ := hKeptOom (oomTrapFunction g) (by simp) (hThere hOomCall)
  obtain ⟨iO, gOom, hIdxO, hAtO, hCodeO⟩ := found_by_name hR hClosed hMemO
  rw [hSameO.name, show (oomTrapFunction g).name = oomTrapName from rfl, hOomCall] at hIdxO
  cases hIdxO
  have hLocEq : fO.locals = (oomTrapFunction g).locals := by
    have h := hSameO.locals
    simp only [oomTrapFunction, Linker.slots] at h ⊢
    exact Array.eq_empty_of_size_eq_zero (by simpa using congrArg List.length h)
  have hEqFO : fO = oomTrapFunction g := by
    rcases fO with ⟨fn, fp, fr, fl, fb⟩
    have hName := hSameO.name
    have hBody := hSameO.body
    have hParams := hSameO.params
    have hResults := hSameO.results
    simp only [oomTrapFunction] at hName hBody hParams hResults hLocEq ⊢
    subst hName; subst hBody; subst hLocEq; subst hParams; subst hResults; rfl
  rw [hEqFO] at hCodeO
  exact ⟨gAlloc, gOom, hCodeA, hAtA, hCodeO, hAtO⟩

/-! ## Section 3: Byte-Level Bump Equivalence & Mechanized Reuse Discrepancy Witness -/
private theorem terminatesWith_mono {α : Type} {env : Wasm.HostEnv α} {m : Wasm.Module}
    {idx : Nat} {st : Wasm.Store α} {args : List Wasm.Value}
    {P Q : Wasm.Store α → List Wasm.Value → Prop}
    (h : TerminatesWith env m idx st args P)
    (hImp : ∀ s vs, P s vs → Q s vs) :
    TerminatesWith env m idx st args Q := by
  obtain ⟨N, hRun⟩ := h
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨vs, st', hEq, hP⟩ := hRun fuel hle
  exact ⟨vs, st', hEq, hImp st' vs hP⟩

end FirTalos.Linking.Joint.ArrayAlloc

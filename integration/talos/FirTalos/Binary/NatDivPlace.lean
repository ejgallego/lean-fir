import FirTalos.Binary.NatDivSlots

/-! # Joint linker placement of direct division and inline remainder -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivGeneric

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerNatArith FirTalos.Linking.Joint FirTalos.Linking.NatMulDiv
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Linker (bind_ok)
open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (applyStep callSiteRewritesForStep)
open private requiredHelpers landCallSiteRewrite modCallSiteRewrite mulCallSiteRewrite
  inlineLeftLocal inlineRightLocal inlineLeftPayloadLocal inlineRightPayloadLocal boxImmediatePayload
  inlineResultLocal binaryImmediateTest binaryFallback binaryPrefix rewriteInstruction
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private CodeSlots.refl CodeSlots.trans CodeSlots.append CodeSlots.of_track CodeSlots.of_map
  CodeSlots.of_callSite_rewrite
  from FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.NatDecisionContract (CodeSlots)
open private natArith_present_nonempty natArith_required_names policy_has_natArithmetic
  from FirTalos.Binary.JointNatBitwise
open private calls_of_declCalls from FirTalos.Binary.LinkerNatArith
open private ResidentNatArithmetic_rewrites from FirTalos.Binary.HelperStays

theorem public_mem (q : Bool) : publicFn q ∈ natMulDivHelpers := by
  cases q <;> simp [publicFn, natMulDivHelpers]

private theorem dependencies (q : Bool) :
    Calls (fun n => n ∈ requiredHelpers ∨ n = (worker q).name) (publicFn q).body := by
  cases q <;> refine calls_of_declCalls _ (by decide +kernel) ?_
  all_goals
    repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
      | exact Or.inr rfl
      | exact Or.inl (by decide +kernel)

private theorem root (q : Bool) {m out : FwModule}
    (ok : applyStep false .natArithmeticAvailable m = .ok out)
    (imp : m.imports.any (·.declaration? == some (decl q)) = true) :
    Rooted out.functions (publicFn q) := by
  have nonempty := natArith_present_nonempty
    (by cases q <;> simp [decl, ResidentNatArithmetic.externalDeclarations]) imp
  have pair : publicFn q ∈ out.functions ∧ worker q ∈ out.functions := by
    cases q
    · have h := natArithmeticAvailable_installs_op .mod imp ok
      exact ⟨h.1,h.2.2.2.2.1 rfl⟩
    · have h := natArithmeticAvailable_installs_op .div imp ok
      exact ⟨h.1,h.2.2.2.1 rfl⟩
  refine ⟨⟨_, pair.1, .refl _⟩, natMulDivHelpers_settled _ (public_mem q), ?_,
    natMulDivHelpers_isHelper _ (public_mem q), natMulDivHelpers_nonempty _ (public_mem q)⟩
  exact (dependencies q).imp (fun nm h => by
    rcases h with req | rfl
    · exact natArith_required_names (CompiledAbi.mapError_ok ok) nonempty req
    · exact ⟨_, pair.2, rfl⟩) _

def snippet (q : Bool) : List Instruction :=
  if q then [.call (.declaration (publicFn q).name)] else modCallSiteRewrite.body

def code (q : Bool) : Make := fun _ _ p fs => p = snippet q ∧ fs = [publicFn q]

private theorem div_step {m out : FwModule} (src : FwModule)
    (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    StepAt (code true src (.declaration ``Nat.div)) (.declaration ``Nat.div) m out := by
  rcases div_slots ok with same | ⟨enabled, replaced⟩
  · refine ⟨_, .inl rfl, fun i h at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := same i h at_
    exact ⟨g, there, (slot cells).2⟩
  · refine ⟨snippet true, .inr ⟨[publicFn true], ⟨rfl, rfl⟩, by simpa using root true ok enabled,
        by simp [snippet,Calls, CallsOne]⟩, fun i h at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := replaced i h at_
    exact ⟨g, there, (slot cells).2⟩

private theorem mod_step {m out : FwModule} (src : FwModule)
    (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    StepAt (code false src (.declaration ``Nat.mod)) (.declaration ``Nat.mod) m out := by
  have hRun : ResidentNatArithmetic.internalizeAvailable m false = .ok out := CompiledAbi.mapError_ok ok
  cases hMod : m.imports.any (·.declaration? == some ``Nat.mod) with
  | false =>
    have hId : CodeSlots [.call (.declaration ``Nat.mod)] [.call (.declaration ``Nat.mod)]
        m.functions out.functions := by
      unfold ResidentNatArithmetic.internalizeAvailable at hRun
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [hMem, Bind.bind, Except.bind] at hRun
      | true =>
        simp only [hMem, ↓reduceIte] at hRun
        cases hEmpty : (ResidentNatArithmetic.externalDeclarations.filter fun d =>
            m.imports.any (·.declaration? == some d)).isEmpty with
        | true =>
          simp only [hEmpty, ↓reduceIte, pure, Except.pure] at hRun
          cases hRun; exact CodeSlots.refl _ _
        | false =>
          simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hRun
          obtain ⟨_, _, rest⟩ := bind_ok hRun
          obtain ⟨_, _, rest⟩ := bind_ok rest
          obtain ⟨_, _, rest⟩ := bind_ok rest
          obtain ⟨fs, hRw, finish⟩ := bind_ok rest
          cases finish
          set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
            m.imports.any (·.declaration? == some d)
          have hNoCont : present.contains ``Nat.mod = false := by
            cases hC : present.contains ``Nat.mod with
            | false => rfl
            | true =>
              have hM := Array.contains_iff_mem.mp hC
              have hI := (Array.mem_filter.mp hM).2
              rw [hMod] at hI; cases hI
          have hAway : (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
              match rw.target with
              | .declaration d => present.contains d
              | .runtime _ => false).find? (·.target == .declaration ``Nat.mod) = none := by
            rw [Array.find?_eq_none]
            intro x hx hEq
            have ⟨_, hPred⟩ := Array.mem_filter.mp hx
            have hTgt : x.target = .declaration ``Nat.mod := beq_iff_eq.mp hEq
            rw [hTgt] at hPred
            simp only [hNoCont] at hPred
            cases hPred
          have hRw' : ResidentCallSite.rewriteModuleFunctions
              (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
                match rw.target with
                | .declaration d => present.contains d
                | .runtime _ => false) m = .ok fs := CompiledAbi.mapError_ok hRw
          have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.mod)
            (dstCode := [.call (.declaration ``Nat.mod)])
            (by rw [hAway]) hRw'
          have hS2 : CodeSlots [.call (.declaration ``Nat.mod)] [.call (.declaration ``Nat.mod)]
              fs (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
            CodeSlots.of_map
              (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
              (fun l => by simp only [List.map_cons, List.map_nil, rewriteInstruction,
                Instruction.mapCalls, hNoCont, Bool.false_eq_true, ↓reduceIte]) fs
          exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.trans hS1 hS2))
    refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hId i f at_
    exact ⟨g, there, (slot cells).2⟩
  | true =>
    have hNonEmpty := natArith_present_nonempty
      (by simp [ResidentNatArithmetic.externalDeclarations]) hMod
    have hRoot : Rooted out.functions ResidentNatArithmetic.modFunction := root false ok hMod
    have hCallsBody : Calls (fun nm => nm = ResidentNatArithmetic.modFunction.name)
        modCallSiteRewrite.body := by
      simp [modCallSiteRewrite, binaryPrefix, binaryImmediateTest, binaryFallback,
        ResidentBigNumeric.immediateNaturalPayload, boxImmediatePayload, Calls, CallsOne, ResidentNatArithmetic.modFunction]
    have hOut : CodeSlots [.call (.declaration ``Nat.mod)] modCallSiteRewrite.body
        m.functions out.functions := by
      unfold ResidentNatArithmetic.internalizeAvailable at hRun
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hM : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [hM, Bind.bind, Except.bind] at hRun
      | true =>
        simp only [hM, ↓reduceIte, hNonEmpty, Bool.false_eq_true] at hRun
        obtain ⟨_, _, rest⟩ := bind_ok hRun
        obtain ⟨_, _, rest⟩ := bind_ok rest
        obtain ⟨_, _, rest⟩ := bind_ok rest
        obtain ⟨fs, hRw, finish⟩ := bind_ok rest
        cases finish
        set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
          m.imports.any (·.declaration? == some d)
        have hCont : present.contains ``Nat.mod = true :=
          Array.contains_iff_mem.mpr (Array.mem_filter.mpr
            ⟨by simp [ResidentNatArithmetic.externalDeclarations], hMod⟩)
        have hFind : (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
            match rw.target with
            | .declaration d => present.contains d
            | .runtime _ => false).find? (·.target == .declaration ``Nat.mod) =
            some modCallSiteRewrite := by
          set p : ResidentCallSite.Rewrite → Bool := fun rw =>
            match rw.target with
            | .declaration d => present.contains d
            | .runtime _ => false
          have hToList : (ResidentNatArithmetic.callSiteRewrites.filter p).toList =
              ([landCallSiteRewrite, modCallSiteRewrite, mulCallSiteRewrite].filter p) := by
            rw [Array.toList_filter]
            change ([landCallSiteRewrite, modCallSiteRewrite, mulCallSiteRewrite].filter p) = _
            rfl
          have hPMod : p modCallSiteRewrite = true := by
            simp only [p, modCallSiteRewrite, hCont]
          have hNe0 : (landCallSiteRewrite.target == .declaration ``Nat.mod) = false := by
            simp [landCallSiteRewrite]
          have hEq2 : (modCallSiteRewrite.target == .declaration ``Nat.mod) = true := by
            simp [modCallSiteRewrite]
          have hListFind : ([landCallSiteRewrite, modCallSiteRewrite, mulCallSiteRewrite].filter p).find?
              (·.target == .declaration ``Nat.mod) = some modCallSiteRewrite := by
            cases h0 : p landCallSiteRewrite <;> cases h1 : p mulCallSiteRewrite <;>
              simp [h0, h1, hPMod, hNe0, hEq2]
          rw [← Array.find?_toList, hToList, hListFind]
        have hRw' : ResidentCallSite.rewriteModuleFunctions
            (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
              match rw.target with
              | .declaration d => present.contains d
              | .runtime _ => false) m = .ok fs := CompiledAbi.mapError_ok hRw
        have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.mod)
          (dstCode := modCallSiteRewrite.body) (by rw [hFind]) hRw'
        have hCallsHelper : Calls (fun nm => isHelper nm = true) modCallSiteRewrite.body :=
          hCallsBody.imp (fun _ eq => by rw [eq]; exact natMulDivHelpers_isHelper _ (public_mem false)) _
        have hS2 : CodeSlots modCallSiteRewrite.body modCallSiteRewrite.body
            fs (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
          CodeSlots.of_track hCallsHelper
            (Track.map (W := fun _ => False)
              (ResidentNatArithmetic_rewrites (absent_filter NatArithmetic_none _)))
        exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.trans hS1 hS2))
    refine ⟨modCallSiteRewrite.body, .inr ⟨[ResidentNatArithmetic.modFunction], ⟨rfl, rfl⟩,
      by simpa using hRoot, by simpa using hCallsBody⟩, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hOut i f at_
    exact ⟨g, there, (slot cells).2⟩

attribute [local irreducible] modReady

private theorem startReady (art : Fir.Compiler.Contract.BinaryArtifact)
    (entries : Array Name) (s : FwModule) :
    modReady (Linker.artifactFrontPolicy art entries).steps.toList s := by
  simp only [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    Array.toList_append]
  exact scheduled (BinaryNames.prepare art.source) s

def placed (q : Bool) : HelperInstalled (· = .declaration (decl q)) (code q) :=
  .of_steps (fun _ => modReady) (fun _ _ _ => True) (fun _ => ready_invariant) (fun _ => .any)
    (start := fun {_ entries art _ s _} _ _ _ => ⟨startReady art entries s,trivial⟩)
    (step := by
      rintro src _ rfl s nc light _ m out plan ok
      by_cases h : s = .natArithmeticAvailable
      · subst s
        cases q
        · exact mod_step src ok
        · exact div_step src ok
      · have same := other_slots q nc light h plan ok
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := same i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (finish := by
      rintro _ _ _ _ _ _ ⟨_, rfl⟩ _ there
      exact there (publicFn q) rfl)

end FirTalos.Binary.NatDivGeneric

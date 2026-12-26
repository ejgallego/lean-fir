import FirTalos.ExportRoutingRefinementCommute
import FirTalos.Binary.RuntimeLayout
import FirTalos.Binary.GetTagPlacement

/-!
# The front of the linker with lazy constants

`Front` first routes the exported constants of its input. The lemmas of `RuntimeLayout` on the
front assume that the input has no constant, so that routing changes nothing. Here they are
stated for the routed module, with no premise on constants: every function of the routed
module goes through the two passes of the front.

The second part relates the routing in the linker, where the module also has the report
functions, to the routing of the prepared module alone.
-/

set_option autoImplicit false

namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Wasm (CallTarget Function Instruction RuntimeOp AbiKind validateModule)
open FirTalos.Binary FirTalos.Binary.BinaryPureBridge FirTalos.Binary.CompiledAbi
open FirTalos.Linking (RuntimeOnly)
open private availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall
open private rewritten_emitted from FirTalos.Binary.TailStable
open private tail_fixed_runtime rewriteFunction_name rewriteFunction_params rewriteFunction_results
  from FirTalos.Binary.RuntimeLayout

/-! ### The two passes of the front on the routed module -/

/-- The module that the front routes its input to. Routing is a function, so there is one. -/
def RoutedOf (policy : ResidentLinker.Policy) (p routed : Mod) : Prop :=
  match policy.publicExports with
  | none => routed = p
  | some exports => CachedExport.route p exports = .ok routed

theorem RoutedOf.unique {policy : ResidentLinker.Policy} {p a b : Mod} (ha : RoutedOf policy p a)
    (hb : RoutedOf policy p b) : a = b := by
  unfold RoutedOf at ha hb
  cases pub : policy.publicExports with
  | none => rw [pub] at ha hb; exact ha.trans hb.symm
  | some exports => rw [pub] at ha hb; exact Except.ok.inj (ha.symm.trans hb)

/-- `Front.runtime_unchanged` without the premise on constants: for a function of the routed
module. -/
theorem Front.routed_unchanged {policy : ResidentLinker.Policy} {p s : Mod} (front : Front policy p s) :
    ∃ routed, RoutedOf policy p routed ∧ ∀ f ∈ routed.functions, TailStable f →
      ResidentRelease.specializeCheckedDecrementFunction
          (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed) f) =
        ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed) f →
      ∃ g ∈ s.functions, Kept keep f g := by
  obtain ⟨routed, route, tail, _⟩ := front
  refine ⟨routed, route, fun f mem stable unchanged => ?_⟩
  suffices h : ∃ g ∈ (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (typed policy routed) else typed policy routed).functions,
      Kept keep f g by
    obtain ⟨g, atG, kept⟩ := h
    rcases ResidentLinker.sourceTailCalls_ok tail with rfl | rfl
    · exact ⟨g, atG, kept⟩
    · exact ⟨_, Array.mem_map.mpr ⟨g, atG, rfl⟩, by rw [tail_fixed_runtime kept stable]; exact kept⟩
  have base : ∃ g ∈ (typed policy routed).functions, Kept keep f g :=
    ⟨_, Array.mem_map.mpr ⟨f, mem, rfl⟩, refineLocals_keeps _ f⟩
  split
  · obtain ⟨g, atG, kept⟩ := base
    have gAt : ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed) f ∈
        (typed policy routed).functions := Array.mem_map.mpr ⟨f, mem, rfl⟩
    exact ⟨_, Array.mem_map.mpr ⟨_, gAt, unchanged⟩, refineLocals_keeps _ f⟩
  · exact base

/-- `Front.runtime_general` without the premise on constants: for every module `m` whose
functions are functions of the routed module. The kinds of the locals come from the routed
module. -/
theorem Front.routed_general {policy : ResidentLinker.Policy} {p s : Mod} (front : Front policy p s) :
    ∃ routed, RoutedOf policy p routed ∧ ∀ m : Mod, RuntimeOnly m →
      (∀ f ∈ m.functions, f ∈ routed.functions) →
      let base := frontUserBase policy routed m
      ∃ s₁ : Mod,
        (s₁ = base ∨
          s₁ = { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }) ∧
        (∀ f ∈ s₁.functions, f ∈ s.functions) ∧
        RuntimeOnly s₁ ∧
        ((∀ f ∈ m.functions, Free f.name) → ∀ f ∈ s₁.functions, Free f.name) ∧
        ((∀ f ∈ m.functions, emitted f.body = true) → ∀ f ∈ s₁.functions, emitted f.body = true) ∧
        (∀ f ∈ m.functions, ∃ g ∈ s₁.functions,
          g.name = f.name ∧ g.params = f.params ∧ g.results = f.results) := by
  obtain ⟨routed, route, tail, _⟩ := front
  refine ⟨routed, route, fun m rtM sub => ?_⟩
  intro base
  let refine := ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)
  have hBaseSub : ∀ f ∈ base.functions,
      f ∈ (if policy.steps.contains .releases then
        ResidentRelease.specializeCheckedDecrements (typed policy routed) else typed policy routed).functions := by
    intro f mem
    unfold base frontUserBase at mem
    dsimp only at mem
    split at mem
    · rename_i hRel
      simp only [hRel, ↓reduceIte]
      simp only [DecrementPass.pass, ResidentRelease.specializeCheckedDecrements,
        Array.map_map] at mem
      obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem
      have hTyped : refine f0 ∈ (typed policy routed).functions :=
        Array.mem_map.mpr ⟨f0, sub f0 mem0, rfl⟩
      exact Array.mem_map.mpr ⟨refine f0, hTyped, rfl⟩
    · rename_i hRel
      simp only [hRel]
      obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem
      exact Array.mem_map.mpr ⟨f0, sub f0 mem0, rfl⟩
  have hBaseMeta : ∀ f ∈ base.functions, ∃ f0 ∈ m.functions,
      f.name = f0.name ∧ (emitted f0.body = true → emitted f.body = true) := by
    intro f mem
    unfold base frontUserBase at mem
    dsimp only at mem
    split at mem
    · simp only [DecrementPass.pass, ResidentRelease.specializeCheckedDecrements] at mem
      obtain ⟨f1, mem1, rfl⟩ := Array.mem_map.mp mem
      obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem1
      have k := refineLocals_keeps (availableCallSiteRewrites policy.steps routed) f0
      refine ⟨f0, mem0, k.name, fun hEm => ?_⟩
      exact emitted_specializeCheckedDecrementFunction _ (by rw [k.body, subst_keep]; exact hEm)
    · obtain ⟨f0, mem0, rfl⟩ := Array.mem_map.mp mem
      have k := refineLocals_keeps (availableCallSiteRewrites policy.steps routed) f0
      exact ⟨f0, mem0, k.name, fun hEm => by rw [k.body, subst_keep]; exact hEm⟩
  have hBaseImg : ∀ f ∈ m.functions, ∃ g ∈ base.functions,
      g.name = f.name ∧ g.params = f.params ∧ g.results = f.results := by
    intro f mem
    have k := refineLocals_keeps (availableCallSiteRewrites policy.steps routed) f
    unfold base frontUserBase
    dsimp only
    split
    · refine ⟨ResidentRelease.specializeCheckedDecrementFunction (refine f), ?_,
        k.name, k.params, k.results⟩
      simp only [DecrementPass.pass, ResidentRelease.specializeCheckedDecrements]
      exact Array.mem_map.mpr ⟨refine f, Array.mem_map.mpr ⟨f, mem, rfl⟩, rfl⟩
    · exact ⟨refine f, Array.mem_map.mpr ⟨f, mem, rfl⟩, k.name, k.params, k.results⟩
  have hBaseRt : RuntimeOnly base := frontUserBase_runtimeOnly rtM
  rcases ResidentLinker.sourceTailCalls_ok tail with rfl | rfl
  · refine ⟨base, .inl rfl, hBaseSub, hBaseRt, ?_, ?_, hBaseImg⟩
    · intro hFree f mem
      obtain ⟨f0, mem0, hNm, _⟩ := hBaseMeta f mem
      rw [hNm]; exact hFree f0 mem0
    · intro hEm f mem
      obtain ⟨f0, mem0, _, hEm'⟩ := hBaseMeta f mem
      exact hEm' (hEm f0 mem0)
  · let s₁ : Mod := { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }
    refine ⟨s₁, .inr rfl, ?_, hBaseRt, ?_, ?_, ?_⟩
    · intro f mem
      obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
      exact Array.mem_map.mpr ⟨g, hBaseSub g memG, rfl⟩
    · intro hFree f mem
      obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
      obtain ⟨f0, mem0, hNm, _⟩ := hBaseMeta g memG
      rw [rewriteFunction_name, hNm]; exact hFree f0 mem0
    · intro hEm f mem
      obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
      obtain ⟨f0, mem0, _, hEm'⟩ := hBaseMeta g memG
      exact rewritten_emitted g (hEm' (hEm f0 mem0))
    · intro f mem
      obtain ⟨g, memG, hN, hP, hR⟩ := hBaseImg f mem
      exact ⟨(TailCall.rewriteFunction g).1, Array.mem_map.mpr ⟨g, memG, rfl⟩,
        (rewriteFunction_name g).trans hN, (rewriteFunction_params g).trans hP,
        (rewriteFunction_results g).trans hR⟩

end FirTalos.Linker

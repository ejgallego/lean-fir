import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.AllocOpsPlaced
import FirTalos.Binary.HostedClosureMatches
import FirTalos.Binary.HostedClosureStart
import FirTalos.Binary.ClosureDispatchStart
import FirTalos.Binary.RuntimeHeadroomGrowth
import FirTalos.Binary.RuntimeHeadroomRelease

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code Free Front Placed Falls Layout bind_ok regl reglOne slots)
open FirTalos.Binary.NonAllocatingCoreContract

open private applyStep from Fir.Wasm.Emit.ResidentLinker
open private ClosureApplicationGlobals ClosureApplicationGlobals.mk
  ClosureApplicationGlobals.object ClosureApplicationGlobals.remaining
  closureApplicationGlobalDecls isClosureApplicationOperation
  installClosureApplicationGlobals existingClosureApplicationGlobals
  closureProjectionSuffix? checkedProjectionOffset
  liveClosureBody closureHeapBody requireActiveClosureApplication
  clearClosureApplication finishClosureProjection
  closureProjectionFunction closureMatchFunction
  takeClosureApplicationName takeClosureApplicationFunction
  checkedClosureWord equalsConst loadFlags requireFlag offset
  RuntimeBinding RuntimeBinding.mk
  RuntimeBinding.operation RuntimeBinding.name RuntimeBinding.function
  internalizeOperationsUnchecked rewriteRuntimeInstructionBatch
  validateInput validateOutput
  from Fir.Wasm.Emit.ResidentRuntime
open private runtime_batch_forIn_track_mem functionsByName_init_inv
  from FirTalos.Binary.ReadWriteOpsPlaced
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall

/-! ## Shared helper lemmas for `ResidentRuntime` batch internalization and `regl` -/

private theorem calls_append {P : Name → Prop} {W : RuntimeOp → Prop} :
    ∀ {xs ys : List Instruction}, Calls P xs W → Calls P ys W → Calls P (xs ++ ys) W
  | [], _, _, hy => hy
  | i :: xs, ys, hx, hy => by
    rw [Calls] at hx
    rw [List.cons_append, Calls]
    exact ⟨hx.1, calls_append hx.2 hy⟩

private theorem regl_append (ρ : Nat → Nat) :
    ∀ (xs ys : List Instruction), regl ρ (xs ++ ys) = regl ρ xs ++ regl ρ ys
  | [], _ => by simp [regl]
  | i :: xs, ys => by
    simp only [List.cons_append, regl, regl_append ρ xs ys]

private theorem regl_noGlobals (ρ : Nat → Nat) {p : List Instruction}
    (h : NoGlobals p) : regl ρ p = p :=
  still_of_noGlobals p h ρ

private theorem array_mapM_mem_exists {ε α β : Type} {f : α → Except ε β}
    {xs : Array α} {ys : Array β} (h : xs.mapM f = .ok ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hL : xs.toList.mapM f with
  | error _ => rw [hL] at h; cases h
  | ok zs =>
    rw [hL] at h; cases h
    have key : ∀ (as : List α) (bs : List β), as.mapM f = .ok bs →
        ∀ b ∈ bs, ∃ a ∈ as, f a = .ok b := by
      intro as
      induction as with
      | nil => intro _ hOk b hb; cases hOk; cases hb
      | cons a as ih =>
        intro bs hOk b hb
        rw [List.mapM_cons] at hOk
        obtain ⟨y, hy, hOk⟩ := bind_ok hOk
        obtain ⟨ws, hw, hOk⟩ := bind_ok hOk
        cases hOk
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨a, List.mem_cons_self .., hy⟩
        · obtain ⟨x, hx, hfx⟩ := ih ws hw b hb
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
    intro y hy
    obtain ⟨x, hx, hfx⟩ := key _ _ hL y (by simpa using hy)
    exact ⟨x, Array.mem_toList_iff.mp hx, hfx⟩

private theorem noTailCall_of_calls_ne {f : Function} {P : Name → Prop}
    (hCalls : Calls P f.body) (hNe : ∀ n, P n → n ≠ f.name) :
    containsDirectSelfTailCall f f.body = false :=
  calls_open (hCalls.imp hNe _)

private theorem runtime_batch_puts_rooted {G : Maker} {op : RuntimeOp}
    (bs : Array RuntimeBinding) (m : Fir.Wasm.Module)
    (hBsSpec : ∀ b ∈ bs, RuntimeBinding.operation b = op →
      (RuntimeBinding.function b).name = RuntimeBinding.name b ∧
      G op [.call (.declaration (RuntimeBinding.function b).name)] (RuntimeBinding.function b) ∧
      ∀ outFns : Array Function,
        (∀ g ∈ m.functions, ∃ h ∈ outFns, h.name = g.name) →
        RuntimeBinding.function b ∈ outFns →
        Rooted outFns (RuntimeBinding.function b)) :
    Post (fun out => Puts G op m.functions out.functions)
      (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure (Track.refl _).puts) (fun _ => ?_)
  post
  all_goals
    obtain ⟨hTr, hMemBs⟩ := runtime_batch_forIn_track_mem (W := (· = op)) bs _ _ #[]
      (functionsByName_init_inv _ _) _ (by assumption)
    refine Puts.map (φ := rewriteRuntimeInstructionBatch _)
      (by rewriter rewriteRuntimeInstructionBatch) ?_ hTr
    rw [rewriteRuntimeInstructionBatch]
    split
    · next name hGet =>
      obtain ⟨b, hbMem, hbOp, hbName⟩ := entry_of hGet
      obtain ⟨hFName, hG, hRoot⟩ := hBsSpec b hbMem hbOp
      refine .inr ⟨RuntimeBinding.function b, by rw [← hbName, ← hFName]; exact hG,
        hRoot _ ?_ (hMemBs b hbMem),
        by rw [Calls, CallsOne, Calls]; exact ⟨by rw [hFName, hbName], trivial⟩⟩
      intro g hg
      obtain ⟨idx, hAt⟩ := Array.getElem?_of_mem hg
      have step := hTr idx
      rw [Array.getElem?_map, hAt] at step
      obtain ⟨h, hAtOut, hLink⟩ := step _ rfl
      exact ⟨h, Array.mem_of_getElem? hAtOut, hLink.name⟩
    · exact .inl rfl

private theorem closureHeapBody_noGlobals {load : List Instruction} (h : NoGlobals load) :
    NoGlobals (closureHeapBody load) := by
  unfold closureHeapBody liveClosureBody requireFlag loadFlags equalsConst
  simp [NoGlobals, NoGlobalsOne, h]

private theorem closureHeapBody_calls {P : Name → Prop} {load : List Instruction}
    (h : Calls P load) : Calls P (closureHeapBody load) := by
  unfold closureHeapBody liveClosureBody requireFlag loadFlags equalsConst
  simp [Calls, CallsOne, h]

end FirTalos.Binary.HelperStays

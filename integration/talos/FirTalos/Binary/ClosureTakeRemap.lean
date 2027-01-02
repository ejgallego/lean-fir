module

public import FirTalos.Binary.ClosureProjectionPlaced
public import FirTalos.Binary.ClosureTakeStart
import all Fir.Wasm.Emit.ResidentRuntime

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Linker (regl reglOne bind_ok)

open private closureDescriptorApplicationBody beginClosureApplication checkedClosureWord
  liveClosureBody requireFlag loadFlags equalsConst retainClosureCapture
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (clearClosureApplication)
open Fir.Wasm.Emit.ResidentRuntime (retainClosureCaptures)
open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open Fir.Wasm.Emit.ResidentRuntime (takeClosureApplicationFunction closureHeapBody
  ClosureApplicationGlobals ClosureApplicationGlobals.mk ClosureApplicationGlobals.object
  ClosureApplicationGlobals.remaining)
open Fir.Wasm.Emit.ResidentRuntime (offset)

private theorem retainClosureCaptures_regl
    (ρ : Nat → Nat) (descriptor : Array AbiKind) :
    regl ρ (retainClosureCaptures descriptor) = retainClosureCaptures descriptor := by
  unfold retainClosureCaptures
  induction descriptor.toList.zipIdx with
  | nil => simp [regl]
  | cons x xs ih =>
      obtain ⟨kind, index⟩ := x
      rw [List.flatMap_cons, FirTalos.Linker.regl_append, ih]
      cases hKind : kind.isObjectField <;>
        simp [hKind, retainClosureCapture, equalsConst, regl, reglOne]

private theorem beginClosureApplication_regl_ok
    {obj rem : Nat} {descriptor : Array AbiKind} {recycle : Bool}
    {body : List Instruction} (ρ : Nat → Nat)
    (h : beginClosureApplication (ClosureApplicationGlobals.mk obj rem)
        descriptor recycle = .ok body) :
    beginClosureApplication (ClosureApplicationGlobals.mk (ρ obj) (ρ rem))
        descriptor recycle = .ok (regl ρ body) := by
  unfold beginClosureApplication at h ⊢
  simp only [Bind.bind, Except.bind] at h ⊢
  cases hCount : checkedClosureWord .captureCount (projectedCaptureCount descriptor) with
  | error e => rw [hCount] at h; cases h
  | ok count =>
      simp only [hCount, pure, Except.pure, Except.ok.injEq] at h ⊢
      cases h
      have hRetain := retainClosureCaptures_regl ρ descriptor
      by_cases hZero : count = 0 <;>
        by_cases hRecycle : recycle = true <;>
          simp [hZero, hRecycle, clearClosureApplication,
            canonicalClosureApplicationRelease, loadFlags, equalsConst, offset,
            FirTalos.Linker.regl_append, regl, reglOne, hRetain]

private theorem closureDescriptorApplicationBody_regl_ok
    {ds : Array (Array AbiKind)} {globals : ClosureApplicationGlobals}
    {idx : Nat} {recycle : Bool} {body : List Instruction} (ρ : Nat → Nat)
    (h : closureDescriptorApplicationBody ds globals idx recycle = .ok body) :
    closureDescriptorApplicationBody ds
      (ClosureApplicationGlobals.mk (ρ (ClosureApplicationGlobals.object globals))
        (ρ (ClosureApplicationGlobals.remaining globals))) idx recycle =
      .ok (regl ρ body) := by
  rw [closureDescriptorApplicationBody] at h ⊢
  split at h
  next lt =>
    simp only [lt, ↓reduceDIte]
    obtain ⟨_, idEq, h⟩ := bind_ok h
    obtain ⟨_, sizeEq, h⟩ := bind_ok h
    obtain ⟨_, beginEq, h⟩ := bind_ok h
    obtain ⟨_, restEq, h⟩ := bind_ok h
    cases h
    rw [idEq, sizeEq, beginClosureApplication_regl_ok ρ beginEq,
      closureDescriptorApplicationBody_regl_ok ρ restEq]
    simp [Bind.bind, Except.bind, pure, Except.pure, regl, reglOne, equalsConst, offset]
  next ge =>
    simp only [ge, ↓reduceDIte]
    cases h
    simp [pure, Except.pure, regl, reglOne]
termination_by ds.size - idx

private theorem closureHeapBody_regl (ρ : Nat → Nat) (body : List Instruction) :
    regl ρ (closureHeapBody body) = closureHeapBody (regl ρ body) := by
  simp [closureHeapBody, liveClosureBody, requireFlag, equalsConst, offset,
    loadFlags, regl, reglOne]

/-- Global remapping commutes with the take helper for every descriptor table
and both closure application global indices. -/
theorem takeClosureApplicationFunction_regl_ok
    {ds : Array (Array AbiKind)} {obj rem : Nat} {recycle : Bool}
    {tf : Function} (ρ : Nat → Nat)
    (h : takeClosureApplicationFunction ds (ClosureApplicationGlobals.mk obj rem)
        recycle = .ok tf) :
    takeClosureApplicationFunction ds
      (ClosureApplicationGlobals.mk (ρ obj) (ρ rem)) recycle =
      .ok { tf with body := regl ρ tf.body } := by
  unfold takeClosureApplicationFunction at h ⊢
  obtain ⟨_, emitted, h⟩ := bind_ok h
  cases h
  rw [closureDescriptorApplicationBody_regl_ok ρ emitted]
  simp [Bind.bind, Except.bind, pure, Except.pure, closureHeapBody_regl,
    FirTalos.Linker.regl_append, regl, reglOne]

end FirTalos.Binary.HelperStays

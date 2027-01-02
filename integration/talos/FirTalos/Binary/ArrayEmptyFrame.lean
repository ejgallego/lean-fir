module

public import FirTalos.Binary.ArrayPushInit

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayEmptyFrame

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos FirTalos.Concrete
open FirTalos.Binary FirTalos.Binary.ArrayPushInit FirTalos.Binary.LinkerArrayWrite
open Fir.Wasm.Emit.ResidentAllocator (allocateName oomTrapName)
open Fir.Wasm.Emit.ResidentArray (allocateEmptyName)

/-- With no live slots, the initialization image is exactly the empty-array allocation image. -/
theorem initialized_empty_eq_allocateEmptyMemory (mem : Wasm.Mem) (addr : UInt32) (cap : Nat) :
    ArrayPushInit.initialized mem addr 0 cap = allocateEmptyMemory mem addr cap := by
  simp [ArrayPushInit.initialized, ArrayTail.afterUsedSlots, allocateEmptyMemory,
    ArrayTail.afterHeader]

/-- A zero-length array allocation frame supplies the exact return state for either immediate
capacity wrapper. -/
theorem immediate_empty_frame
    {nm : Name} (hOwn : nm = ``Array.mkEmpty ∨ nm = ``Array.emptyWithCapacity)
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g idx allocEmptyIdx oomIdx allocIdx : Nat}
    {gf gAE : Wasm.Function}
    {R : Store Host → Store Unit → Prop}
    {a : Store Host} {b b₁ : Store Unit} {t : MemoryState}
    {rest : ReleasedBlockIndex} {dst : Word32} {cap : Nat}
    {erasedW : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration allocateEmptyName) = some allocEmptyIdx)
    (hWrapAdapt : FirTalos.function sm (arrayWriteHelper nm) = .ok gf)
    (hWrapFound : n.funcs[idx]? = some gf)
    (hAEAdapt : FirTalos.function sm allocateEmptyFn = .ok gAE)
    (hAEFound : n.funcs[allocEmptyIdx]? = some gAE)
    (hImmediate : cap ≤ maxImmediatePayload)
    (stage : ArrayPushInit.Frame R n start g allocIdx a b b₁ t rest dst 0 cap) :
    ∃ b',
      Wasm.TerminatesWith {} n idx b
        ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImmediate).value), .i32 erasedW] ++ tail)
        (fun st out => st = b' ∧ out = .i32 (UInt32.ofNat dst.value) :: tail) ∧
      R (setHeap a t rest) b' := by
  obtain ⟨complete, hReady, hPages, hBytes⟩ := stage.ready
  have hComplete : complete = allocateEmptyMemory b₁.mem (UInt32.ofNat dst.value) cap := by
    cases complete with
    | mk pages bytes =>
      have hPage : pages = (allocateEmptyMemory b₁.mem (UInt32.ofNat dst.value) cap).pages := by
        simpa [allocateEmptyMemory] using hPages
      have hByteFn : bytes = (allocateEmptyMemory b₁.mem (UInt32.ofNat dst.value) cap).bytes := by
        funext x
        have hInterval : x < dst.value + headerBytes ∨ dst.value + headerBytes + 4 * 0 ≤ x := by
          omega
        have hByte := hBytes x hInterval
        simpa [initialized_empty_eq_allocateEmptyMemory] using hByte
      cases hPage
      cases hByteFn
      rfl
  have hReady' : R (setHeap a t rest)
      { b₁ with mem := allocateEmptyMemory b₁.mem (UInt32.ofNat dst.value) cap } := by
    simpa [hComplete] using hReady
  have hAERun : Wasm.TerminatesWith {} n allocEmptyIdx b [.i32 (UInt32.ofNat cap)]
      (fun st out =>
        st = { b₁ with mem := allocateEmptyMemory b₁.mem (UInt32.ofNat dst.value) cap } ∧
        out = [.i32 (UInt32.ofNat dst.value)]) :=
    allocateEmpty_runs_ok hClosed hOomCall hAllocCall hAEAdapt hAEFound stage.fits stage.run
  have hWrapRun : Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap hImmediate).value), .i32 erasedW] ++ tail)
      (fun st out =>
        st = { b₁ with mem := allocateEmptyMemory b₁.mem (UInt32.ofNat dst.value) cap } ∧
        out = .i32 (UInt32.ofNat dst.value) :: tail) := by
    rcases hOwn with hNm | hNm
    · subst nm
      have hExact : FirTalos.function sm mkEmptyFn = .ok gf := by
        simpa [arrayWriteHelper] using hWrapAdapt
      exact mkEmpty_runs_immediate_ok hClosed hOomCall hAECall hExact hWrapFound hAERun
    · subst nm
      have hExact : FirTalos.function sm emptyWithCapacityFn = .ok gf := by
        simpa [arrayWriteHelper] using hWrapAdapt
      exact emptyWithCapacity_runs_immediate_ok hClosed hOomCall hAECall hExact hWrapFound hAERun
  exact ⟨_, hWrapRun, hReady'⟩

end FirTalos.Binary.ArrayEmptyFrame

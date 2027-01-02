module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.LinkerTable
public import FirTalos.ConcreteResidentRelease
public import Fir.Wasm.Emit.ResidentRuntime
import all Fir.Wasm.Emit.ResidentRuntime

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Concrete
open FirTalos.Concrete.ResidentRelease
open FirTalos.Linker (targets targetsOne targets_found)
open Fir.Wasm.Emit.ResidentRuntime (offset)

/-- Physical code for the seven header-word stores followed by the recycler
call in the exclusive closure-application branch. -/
def closureReleaseStore (value offset : UInt32) : Wasm.Program :=
  [.localGet 0, .const 0, .add, .const value, .store32 offset]

def closureReleaseProgram (idx : Nat) : Wasm.Program :=
  closureReleaseStore ObjectKind.freed.code (UInt32.ofNat headerKindOffset) ++
    (closureReleaseStore 0 (UInt32.ofNat headerFlagsOffset) ++
      (closureReleaseStore 0 (UInt32.ofNat headerRefCountOffset) ++
        (closureReleaseStore 0 (UInt32.ofNat headerAux0Offset) ++
          (closureReleaseStore 0 (UInt32.ofNat headerAux1Offset) ++
            (closureReleaseStore 0 (UInt32.ofNat headerAux2Offset) ++
              (closureReleaseStore 0 (UInt32.ofNat headerAux3Offset) ++
                [.localGet 0, .extendUI32, .wrapI64, .call idx]))))))

/-- The source release body adapts to its physical stores and selected
recycler index. -/
theorem closureRelease_adapted {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {idx : Nat}
    (obj : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0)
    (target : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some idx) :
    FirTalos.instructions sm f labels (canonicalClosureApplicationRelease true) =
      .ok (closureReleaseProgram idx) := by
  have localGet : FirTalos.instruction sm f labels (.localGet objectParam) =
      .ok (.localGet 0) := by
    simp only [FirTalos.instruction, obj, pure, Except.pure]
  have target' : FirTalos.callIndex? sm (.declaration releasedBlockRecyclerName) = some idx := by
    simpa [ResidentAllocator.recycleName] using target
  have recycleCall : FirTalos.instruction sm f labels
      (.call (.declaration releasedBlockRecyclerName)) = .ok (.call idx) := by
    simp only [FirTalos.instruction, target', pure, Except.pure]
  simp [canonicalClosureApplicationRelease, closureReleaseProgram, closureReleaseStore, offset,
    FirTalos.instructions, FirTalos.instruction, localGet, recycleCall,
    Bind.bind, Except.bind, pure, Except.pure]

/-- A successful adaptation of the exclusive release body exposes the
recycler's selected call index. -/
theorem closureRelease_index {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {prog : Wasm.Program}
    (adapt : FirTalos.instructions sm f labels (canonicalClosureApplicationRelease true) =
      .ok prog) :
    ∃ idx, FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some idx := by
  have hit : Fir.Wasm.CallTarget.declaration ResidentAllocator.recycleName ∈
      FirTalos.Linker.targets (canonicalClosureApplicationRelease true) := by
    simp [FirTalos.Linker.targets, FirTalos.Linker.targetsOne,
      canonicalClosureApplicationRelease, ResidentAllocator.recycleName,
      releasedBlockRecyclerName]
  exact FirTalos.Linker.targets_found _ labels prog adapt
    (.declaration ResidentAllocator.recycleName) hit

private theorem releaseLocals_withValues_eq_self {l : Wasm.Locals}
    (empty : l.values = []) : ({ l with values := [] } : Wasm.Locals) = l := by
  cases l
  simp_all

private theorem u32_wrap_extend_release (x : UInt32) :
    UInt32.ofNat ((UInt64.ofNat x.toNat).toNat % 2 ^ 32) = x := by
  apply UInt32.toNat_inj.mp
  have hLt : x.toNat < 2 ^ 32 := x.toNat_lt
  rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' hLt]

private theorem wp_closureReleaseStore
    {n : Wasm.Module} {b : Wasm.Store Unit} {l : Wasm.Locals}
    {bits value offset : UInt32} {Q : Wasm.Assertion Unit}
    {rest : Wasm.Program}
    (empty : l.values = [])
    (obj : l.get 0 = some (.i32 bits))
    (inside : bits.toNat + offset.toNat + 4 ≤ b.mem.pages * wasmPageBytes)
    (continued : Wasm.wp n rest Q
      (ResidentMemoryRel.write32Store b (bits + offset) value)
      ({ l with values := [] }) {}) :
    Wasm.wp n (closureReleaseStore value offset ++ rest) Q b l {} := by
  have obj' : ({ l with values := [] } : Wasm.Locals).get 0 = some (.i32 bits) := by
    simpa [Wasm.Locals.get] using obj
  rw [← releaseLocals_withValues_eq_self empty]
  simp only [closureReleaseStore, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, obj', Wasm.wp_const_cons, Wasm.wp_add_cons,
    UInt32.zero_add, Wasm.wp_const_cons]
  exact ResidentMemoryRel.wp_store32_of_inBounds inside continued

/-- The exclusive release sequence clears all seven header words, calls the
recycler with the object address, and continues from its supplied post-state. -/
theorem wp_closureRelease
    {n : Wasm.Module} {b : Wasm.Store Unit} {mem : Wasm.Mem}
    {bits : UInt32} {idx : Nat} {l : Wasm.Locals}
    {Q : Wasm.Assertion Unit}
    (obj : l.get 0 = some (.i32 bits))
    (empty : l.values = [])
    (inside : bits.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (call : TerminatesWith {} n idx
      { b with mem := releaseHeaderMemory b.mem bits } [.i32 bits]
      (fun st out => st = { b with mem := mem } ∧ out = []))
    (done : Q (.Fallthrough { b with mem := mem } l)) :
    Wasm.wp n (closureReleaseProgram idx) Q b l {} := by
  let s1 := ResidentMemoryRel.write32Store b
    (bits + UInt32.ofNat headerKindOffset) ObjectKind.freed.code
  let s2 := ResidentMemoryRel.write32Store s1
    (bits + UInt32.ofNat headerFlagsOffset) 0
  let s3 := ResidentMemoryRel.write32Store s2
    (bits + UInt32.ofNat headerRefCountOffset) 0
  let s4 := ResidentMemoryRel.write32Store s3
    (bits + UInt32.ofNat headerAux0Offset) 0
  let s5 := ResidentMemoryRel.write32Store s4
    (bits + UInt32.ofNat headerAux1Offset) 0
  let s6 := ResidentMemoryRel.write32Store s5
    (bits + UInt32.ofNat headerAux2Offset) 0
  let s7 := ResidentMemoryRel.write32Store s6
    (bits + UInt32.ofNat headerAux3Offset) 0
  have obj' : ({ l with values := [] } : Wasm.Locals).get 0 = some (.i32 bits) := by
    simpa [Wasm.Locals.get] using obj
  have releaseState : s7 = { b with mem := releaseHeaderMemory b.mem bits } := by
    simp [s7, s6, s5, s4, s3, s2, s1, ResidentMemoryRel.write32Store,
      releaseHeaderMemory]
  have done' : Q (.Fallthrough { b with mem := mem } ({ l with values := [] })) := by
    simpa [releaseLocals_withValues_eq_self empty] using done
  have tail : Wasm.wp n [.localGet 0, .extendUI32, .wrapI64, .call idx]
      Q s7 ({ l with values := [] }) {} := by
    rw [releaseState]
    simp only [Wasm.wp_localGet_cons, obj', Wasm.wp_extendUI32_cons,
      Wasm.wp_wrapI64_cons, u32_wrap_extend_release]
    refine Wasm.wp_call_tw call ?_
    intro final values complete
    rcases complete with ⟨rfl, rfl⟩
    simpa only [Wasm.wp_nil] using done'
  unfold closureReleaseProgram
  refine wp_closureReleaseStore empty obj ?_ ?_
  · simp [headerBytes, headerKindOffset] at inside ⊢
    omega
  · refine wp_closureReleaseStore rfl obj' ?_ ?_
    · simp [headerBytes, headerFlagsOffset] at inside ⊢
      omega
    · refine wp_closureReleaseStore rfl obj' ?_ ?_
      · simp [headerBytes, headerRefCountOffset] at inside ⊢
        omega
      · refine wp_closureReleaseStore rfl obj' ?_ ?_
        · simp [headerBytes, headerAux0Offset] at inside ⊢
          omega
        · refine wp_closureReleaseStore rfl obj' ?_ ?_
          · simp [headerBytes, headerAux1Offset] at inside ⊢
            omega
          · refine wp_closureReleaseStore rfl obj' ?_ ?_
            · simp [headerBytes, headerAux2Offset] at inside ⊢
              omega
            · refine wp_closureReleaseStore rfl obj' ?_ ?_
              · simp [headerBytes, headerAux3Offset] at inside ⊢
                omega
              · simpa [s1, s2, s3, s4, s5, s6, s7] using tail

end FirTalos.Linking

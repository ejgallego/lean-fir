import FirTalos.Binary.NatDivDecode

/-! # The tagged remainder rewrite as a silent structured walk -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivGeneric

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Resident.Reuse
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Linking.NatMulDiv
open private boxImmediate_u32_eq setWith_values from FirTalos.Binary.JointNatBitwise

set_option maxHeartbeats 850000 in
theorem fast {n : Wasm.Module} {b : Store Unit} {s t : Wasm.Locals}
    {z : FirTalos.Linking.Shape} {V : Type} (view : Store Unit → V)
    {i leftIdx rightIdx lp rp resIdx x y : Nat} {tail : List Wasm.Value}
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload)
    (more : More z s t)
    (hTvals : t.values = .i32 (encNat y) :: .i32 (encNat x) :: tail)
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (lpLo : z.own ≤ lp) (lpHi : lp < z.own + z.extra)
    (rpLo : z.own ≤ rp) (rpHi : rp < z.own + z.extra)
    (hNeLR : leftIdx ≠ rightIdx) (lne : leftIdx ≠ rp) (pne : lp ≠ rp) :
    ∃ tr, More z s tr ∧ ∀ rest frames,
      Walk n (Quiet view (Binary.Endless.callDepth frames) b)
        (Quiet view (Binary.Endless.callDepth frames) b)
        ⟨b, .running t (modCallSiteProgram i leftIdx rightIdx lp rp resIdx ++ rest), frames⟩
        ⟨b, .running { tr with values := .i32 (encNat (x % y)) :: tail } rest, frames⟩ := by
  obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 (encNat y)) hRightLo hRightHi
  obtain ⟨t2, hSetL, hGetL, hOtherL, hMore2⟩ := hMore1.setExtra (v := .i32 (encNat x)) hLeftLo hLeftHi
  have hGetR : t2.get rightIdx = some (.i32 (encNat y)) := (hOtherL rightIdx hNeLR.symm).trans hGetR1
  have hSetL' := setWith_values (.i32 (encNat x) :: tail) hSetL
  obtain ⟨t3,srp,grp,other,m3⟩ := hMore2.setExtra (v := .i32 (UInt32.ofNat y)) rpLo rpHi
  have gl := (other leftIdx lne).trans hGetL
  have hBoth : ((1 &&& encNat y) &&& (1 &&& encNat x)) ≠ 0 := by
    rw [encNat_odd hx, encNat_odd hy]; decide
  have fits := (Nat.mod_le x y).trans hx
  have y32 : y < UInt32.size := by unfold UInt32.size; unfold maxImmediatePayload at hy; omega
  have x32 : x < UInt32.size := by unfold UInt32.size; unfold maxImmediatePayload at hx; omega
  obtain ⟨t4,slp,glp,others,m4⟩ := m3.setExtra (v := .i32 (UInt32.ofNat x)) lpLo lpHi
  have gr := (others rp pne.symm).trans grp
  let last := if y = 0 then t3 else t4
  have ml : More z s last := by unfold last; split <;> assumption
  obtain ⟨tr,sr,getr,misc,mr⟩ := ml.setExtra (v := .i32 (encNat (x % y))) hResLo hResHi
  refine ⟨tr,mr,fun rest frames => ?_⟩
  unfold modCallSiteProgram; simp only [List.cons_append, List.nil_append]
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 (encNat x)) from hGetL])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& (encNat x)) :: tail } : Wasm.Locals).get rightIdx = some (.i32 (encNat y)) from hGetR])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
  refine walk_before_step (.enterIffThen hBoth) rfl ?_
  simp only [List.drop_zero]
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get rightIdx = some (.i32 (encNat y)) from hGetR])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
  rw [encNat_shr1_mod32 hy]
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat y) :: tail) srp])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t3 with values := tail } : Wasm.Locals).get rp = some (.i32 (UInt32.ofNat y)) from grp])) rfl ?_
  refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
  by_cases zero : y = 0
  · subst y
    simp only [last,Nat.mod_zero,↓reduceIte] at sr getr ⊢
    refine walk_before_step (.enterIffThen (by decide)) rfl ?_
    simp only [List.drop_zero]
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t3 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 (encNat x)) from gl])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (encNat x) :: tail) sr])) rfl ?_
    refine walk_before_step .leaveLabel rfl ?_
    simp only [List.take_zero,List.nil_append]
    refine walk_before_step .leaveLabel rfl ?_
    simp only [List.take_zero,List.nil_append]
    exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tr with values := tail } : Wasm.Locals).get resIdx = some (.i32 (encNat x)) from getr]))
  · have ne : UInt32.ofNat y ≠ 0 := by
      intro bad
      apply zero
      have eq := congrArg UInt32.toNat bad
      rw [UInt32.toNat_ofNat_of_lt' y32] at eq
      exact eq
    have rem : UInt32.ofNat x % UInt32.ofNat y = UInt32.ofNat (x % y) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_mod,UInt32.toNat_ofNat_of_lt' x32,UInt32.toNat_ofNat_of_lt' y32,
        UInt32.toNat_ofNat_of_lt' ((Nat.mod_le x y).trans_lt x32)]
    simp only [last,zero,↓reduceIte] at sr
    rw [ite_eq_right ne]
    refine walk_before_step .enterIffElse rfl ?_
    simp only [List.drop_zero]
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t3 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 (encNat x)) from gl])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
    rw [encNat_shr1_mod32 hx]
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat x) :: tail) slp])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t4 with values := tail } : Wasm.Locals).get lp = some (.i32 (UInt32.ofNat x)) from glp])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t4 with values := .i32 (UInt32.ofNat x) :: tail } : Wasm.Locals).get rp = some (.i32 (UInt32.ofNat y)) from gr])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [ite_eq_right ne])) rfl ?_
    rw [rem]
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
    rw [show (1 : UInt64) % 64 = 1 from rfl,boxImmediate_u32_eq fits,← encNat_eq_encodeImmediate fits]
    refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (encNat (x % y)) :: tail) sr])) rfl ?_
    refine walk_before_step .leaveLabel rfl ?_
    simp only [List.take_zero,List.nil_append]
    refine walk_before_step .leaveLabel rfl ?_
    simp only [List.take_zero,List.nil_append]
    exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tr with values := tail } : Wasm.Locals).get resIdx = some (.i32 (encNat (x % y))) from getr]))

end FirTalos.Binary.NatDivGeneric

import FirTalos.Binary.LinkerCall
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointNumberCodeHas
import FirTalos.Binary.JointStringPosRaw
import FirTalos.Binary.JointArrayRead
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.LinkerNatAddSubAlloc

/-! Decoding the inline call sites of `Nat.add` and `Nat.sub`. -/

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

/-! ## Section 3: Inline Call-Site Decode, `Walk`/`Exhausts` Combinators, & `Operation` -/

/-- Decoded Wasm program for `natAddCallSiteBody`. -/
def natAddCallSiteProgram (i leftIdx rightIdx payloadIdx resIdx : Nat) : Wasm.Program :=
  [ .localSet rightIdx,
    .localSet leftIdx,
    .localGet leftIdx, .const 1, .and,
    .localGet rightIdx, .const 1, .and,
    .and,
    .iff 0 0
      [ .localGet leftIdx, .const 1, .shrU,
        .localGet rightIdx, .const 1, .shrU,
        .add,
        .localSet payloadIdx,
        .localGet payloadIdx, .const 2147483648, .ltU,
        .iff 0 0
          [ .localGet payloadIdx, .extendUI32, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64,
            .localSet resIdx ]
          [ .localGet leftIdx, .localGet rightIdx, .call i, .localSet resIdx ] ]
      [ .localGet leftIdx, .localGet rightIdx, .call i, .localSet resIdx ],
    .localGet resIdx ]

/-- Decoded Wasm program for `natSubCallSiteBody`. -/
def natSubCallSiteProgram (i leftIdx rightIdx resIdx : Nat) : Wasm.Program :=
  [ .localSet rightIdx,
    .localSet leftIdx,
    .localGet leftIdx, .const 1, .and,
    .localGet rightIdx, .const 1, .and,
    .and,
    .iff 0 0
      [ .localGet leftIdx, .localGet rightIdx, .ltU,
        .iff 0 0
          [ .const 1, .localSet resIdx ]
          [ .localGet leftIdx, .localGet rightIdx, .sub, .const 1, .add, .extendUI32, .wrapI64,
            .localSet resIdx ] ]
      [ .localGet leftIdx, .localGet rightIdx, .call i, .localSet resIdx ],
    .localGet resIdx ]

theorem instructions_natAddCallSite_decode {out : FwModule}
    {g : FwFunction} {L : FirTalos.LabelContext} {q : Wasm.Program}
    (hCode : FirTalos.instructions out g L
      (natAddCallSiteBody ResidentBigNumeric.natAddFunction.name) = .ok q) :
    ∃ leftIdx rightIdx payloadIdx resIdx i,
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddLeftLocal = some leftIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddRightLocal = some rightIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddPayloadLocal = some payloadIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddResultLocal = some resIdx ∧
      FirTalos.callIndex? out (.declaration ResidentBigNumeric.natAddFunction.name) = some i ∧
      leftIdx ≠ rightIdx ∧ payloadIdx ≠ leftIdx ∧ payloadIdx ≠ rightIdx ∧
      q = natAddCallSiteProgram i leftIdx rightIdx payloadIdx resIdx := by
  unfold natAddCallSiteBody at hCode
  obtain ⟨j1, q1, h1, hCode1, rfl⟩ := Linker.instructions_cons hCode
  obtain ⟨j2, q2, h2, hCode2, rfl⟩ := Linker.instructions_cons hCode1
  obtain ⟨j3, q3, h3, hCode3, rfl⟩ := Linker.instructions_cons hCode2
  obtain ⟨j4, q4, h4, hCode4, rfl⟩ := Linker.instructions_cons hCode3
  obtain ⟨j5, q5, h5, hCode5, rfl⟩ := Linker.instructions_cons hCode4
  obtain ⟨j6, q6, h6, hCode6, rfl⟩ := Linker.instructions_cons hCode5
  obtain ⟨j7, q7, h7, hCode7, rfl⟩ := Linker.instructions_cons hCode6
  obtain ⟨j8, q8, h8, hCode8, rfl⟩ := Linker.instructions_cons hCode7
  obtain ⟨j9, q9, h9, hCode9, rfl⟩ := Linker.instructions_cons hCode8
  obtain ⟨jIf, q10, hIf, hCode10, rfl⟩ := Linker.instructions_cons hCode9
  obtain ⟨jLast, q11, hLast, hNil, rfl⟩ := Linker.instructions_cons hCode10
  rw [FirTalos.instructions] at hNil; cases hNil
  rw [FirTalos.instruction] at h1; dsimp only at h1
  cases hR : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddRightLocal with
  | none => rw [hR] at h1; cases h1
  | some rightIdx =>
  rw [hR] at h1; cases h1
  rw [FirTalos.instruction] at h2; dsimp only at h2
  cases hL : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddLeftLocal with
  | none => rw [hL] at h2; cases h2
  | some leftIdx =>
  rw [hL] at h2; cases h2
  rw [FirTalos.instruction] at h3; dsimp only at h3; rw [hL] at h3; cases h3
  rw [FirTalos.instruction] at h4; cases h4
  rw [FirTalos.instruction] at h5; cases h5
  rw [FirTalos.instruction] at h6; dsimp only at h6; rw [hR] at h6; cases h6
  rw [FirTalos.instruction] at h7; cases h7
  rw [FirTalos.instruction] at h8; cases h8
  rw [FirTalos.instruction] at h9; cases h9
  rw [FirTalos.instruction] at hLast; dsimp only at hLast
  cases hRes : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddResultLocal with
  | none => rw [hRes] at hLast; cases hLast
  | some resIdx =>
  rw [hRes] at hLast; cases hLast
  rw [FirTalos.instruction] at hIf
  obtain ⟨thenP, hThen, hIf⟩ := Linker.bind_ok hIf
  obtain ⟨elseP, hElse, hIf⟩ := Linker.bind_ok hIf
  cases hIf
  -- Decode `elseP` to get `callIndex?` = `some i`
  obtain ⟨e1, eq1, he1, hE1, rfl⟩ := Linker.instructions_cons hElse
  obtain ⟨e2, eq2, he2, hE2, rfl⟩ := Linker.instructions_cons hE1
  obtain ⟨e3, eq3, he3, hE3, rfl⟩ := Linker.instructions_cons hE2
  obtain ⟨e4, eq4, he4, hENil, rfl⟩ := Linker.instructions_cons hE3
  rw [FirTalos.instructions] at hENil; cases hENil
  rw [FirTalos.instruction] at he1; dsimp only at he1; rw [hL] at he1; cases he1
  rw [FirTalos.instruction] at he2; dsimp only at he2; rw [hR] at he2; cases he2
  rw [FirTalos.instruction] at he3
  cases hCall : FirTalos.callIndex? out (.declaration ResidentBigNumeric.natAddFunction.name) with
  | none => rw [hCall] at he3; cases he3
  | some i =>
  rw [hCall] at he3; cases he3
  rw [FirTalos.instruction] at he4; dsimp only at he4; rw [hRes] at he4; cases he4
  -- Decode `thenP`
  simp only [ResidentBigNumeric.immediateNaturalPayload, List.cons_append, List.nil_append] at hThen
  obtain ⟨t1, tq1, ht1, hT1, rfl⟩ := Linker.instructions_cons hThen
  obtain ⟨t2, tq2, ht2, hT2, rfl⟩ := Linker.instructions_cons hT1
  obtain ⟨t3, tq3, ht3, hT3, rfl⟩ := Linker.instructions_cons hT2
  obtain ⟨t4, tq4, ht4, hT4, rfl⟩ := Linker.instructions_cons hT3
  obtain ⟨t5, tq5, ht5, hT5, rfl⟩ := Linker.instructions_cons hT4
  obtain ⟨t6, tq6, ht6, hT6, rfl⟩ := Linker.instructions_cons hT5
  obtain ⟨t7, tq7, ht7, hT7, rfl⟩ := Linker.instructions_cons hT6
  obtain ⟨t8, tq8, ht8, hT8, rfl⟩ := Linker.instructions_cons hT7
  obtain ⟨t9, tq9, ht9, hT9, rfl⟩ := Linker.instructions_cons hT8
  obtain ⟨t10, tq10, ht10, hT10, rfl⟩ := Linker.instructions_cons hT9
  obtain ⟨t11, tq11, ht11, hT11, rfl⟩ := Linker.instructions_cons hT10
  obtain ⟨t12, tq12, ht12, hTNil, rfl⟩ := Linker.instructions_cons hT11
  rw [FirTalos.instructions] at hTNil; cases hTNil
  rw [FirTalos.instruction] at ht1; dsimp only at ht1; rw [hL] at ht1; cases ht1
  rw [FirTalos.instruction] at ht2; cases ht2
  rw [FirTalos.instruction] at ht3; cases ht3
  rw [FirTalos.instruction] at ht4; dsimp only at ht4; rw [hR] at ht4; cases ht4
  rw [FirTalos.instruction] at ht5; cases ht5
  rw [FirTalos.instruction] at ht6; cases ht6
  rw [FirTalos.instruction] at ht7; cases ht7
  rw [FirTalos.instruction] at ht8; dsimp only at ht8
  cases hPay : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddPayloadLocal with
  | none => rw [hPay] at ht8; cases ht8
  | some payloadIdx =>
  rw [hPay] at ht8; cases ht8
  rw [FirTalos.instruction] at ht9; dsimp only at ht9; rw [hPay] at ht9; cases ht9
  rw [FirTalos.instruction] at ht10; cases ht10
  rw [FirTalos.instruction] at ht11; cases ht11
  rw [FirTalos.instruction] at ht12
  obtain ⟨itP, hIt, ht12⟩ := Linker.bind_ok ht12
  obtain ⟨ieP, hIe, ht12⟩ := Linker.bind_ok ht12
  cases ht12
  simp only [boxImmediatePayload, List.cons_append, List.nil_append] at hIt
  obtain ⟨b1, bq1, hb1, hB1, rfl⟩ := Linker.instructions_cons hIt
  obtain ⟨b2, bq2, hb2, hB2, rfl⟩ := Linker.instructions_cons hB1
  obtain ⟨b3, bq3, hb3, hB3, rfl⟩ := Linker.instructions_cons hB2
  obtain ⟨b4, bq4, hb4, hB4, rfl⟩ := Linker.instructions_cons hB3
  obtain ⟨b5, bq5, hb5, hB5, rfl⟩ := Linker.instructions_cons hB4
  obtain ⟨b6, bq6, hb6, hB6, rfl⟩ := Linker.instructions_cons hB5
  obtain ⟨b7, bq7, hb7, hB7, rfl⟩ := Linker.instructions_cons hB6
  obtain ⟨b8, bq8, hb8, hBNil, rfl⟩ := Linker.instructions_cons hB7
  rw [FirTalos.instructions] at hBNil; cases hBNil
  rw [FirTalos.instruction] at hb1; dsimp only at hb1; rw [hPay] at hb1; cases hb1
  rw [FirTalos.instruction] at hb2; cases hb2
  rw [FirTalos.instruction] at hb3; cases hb3
  rw [FirTalos.instruction] at hb4; cases hb4
  rw [FirTalos.instruction] at hb5; cases hb5
  rw [FirTalos.instruction] at hb6; cases hb6
  rw [FirTalos.instruction] at hb7; cases hb7
  rw [FirTalos.instruction] at hb8; dsimp only at hb8; rw [hRes] at hb8; cases hb8
  obtain ⟨f1, fq1, hf1, hF1, rfl⟩ := Linker.instructions_cons hIe
  obtain ⟨f2, fq2, hf2, hF2, rfl⟩ := Linker.instructions_cons hF1
  obtain ⟨f3, fq3, hf3, hF3, rfl⟩ := Linker.instructions_cons hF2
  obtain ⟨f4, fq4, hf4, hFNil, rfl⟩ := Linker.instructions_cons hF3
  rw [FirTalos.instructions] at hFNil; cases hFNil
  rw [FirTalos.instruction] at hf1; dsimp only at hf1; rw [hL] at hf1; cases hf1
  rw [FirTalos.instruction] at hf2; dsimp only at hf2; rw [hR] at hf2; cases hf2
  rw [FirTalos.instruction] at hf3; rw [hCall] at hf3; cases hf3
  rw [FirTalos.instruction] at hf4; dsimp only at hf4; rw [hRes] at hf4; cases hf4
  exact ⟨leftIdx, rightIdx, payloadIdx, resIdx, i, rfl, rfl, rfl, rfl, rfl,
    findFVar_ne_of_ne (by intro h; injection h with h'; exact absurd h' (by decide)) hL hR,
    findFVar_ne_of_ne (by intro h; injection h with h'; exact absurd h' (by decide)) hPay hL,
    findFVar_ne_of_ne (by intro h; injection h with h'; exact absurd h' (by decide)) hPay hR, rfl⟩

theorem instructions_natSubCallSite_decode {out : FwModule}
    {g : FwFunction} {L : FirTalos.LabelContext} {q : Wasm.Program}
    (hCode : FirTalos.instructions out g L
      (natSubCallSiteBody ResidentBigNumeric.natSubFunction.name) = .ok q) :
    ∃ leftIdx rightIdx resIdx i,
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubLeftLocal = some leftIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubRightLocal = some rightIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubResultLocal = some resIdx ∧
      FirTalos.callIndex? out (.declaration ResidentBigNumeric.natSubFunction.name) = some i ∧
      leftIdx ≠ rightIdx ∧
      q = natSubCallSiteProgram i leftIdx rightIdx resIdx := by
  unfold natSubCallSiteBody at hCode
  obtain ⟨j1, q1, h1, hCode1, rfl⟩ := Linker.instructions_cons hCode
  obtain ⟨j2, q2, h2, hCode2, rfl⟩ := Linker.instructions_cons hCode1
  obtain ⟨j3, q3, h3, hCode3, rfl⟩ := Linker.instructions_cons hCode2
  obtain ⟨j4, q4, h4, hCode4, rfl⟩ := Linker.instructions_cons hCode3
  obtain ⟨j5, q5, h5, hCode5, rfl⟩ := Linker.instructions_cons hCode4
  obtain ⟨j6, q6, h6, hCode6, rfl⟩ := Linker.instructions_cons hCode5
  obtain ⟨j7, q7, h7, hCode7, rfl⟩ := Linker.instructions_cons hCode6
  obtain ⟨j8, q8, h8, hCode8, rfl⟩ := Linker.instructions_cons hCode7
  obtain ⟨j9, q9, h9, hCode9, rfl⟩ := Linker.instructions_cons hCode8
  obtain ⟨jIf, q10, hIf, hCode10, rfl⟩ := Linker.instructions_cons hCode9
  obtain ⟨jLast, q11, hLast, hNil, rfl⟩ := Linker.instructions_cons hCode10
  rw [FirTalos.instructions] at hNil; cases hNil
  rw [FirTalos.instruction] at h1; dsimp only at h1
  cases hR : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubRightLocal with
  | none => rw [hR] at h1; cases h1
  | some rightIdx =>
  rw [hR] at h1; cases h1
  rw [FirTalos.instruction] at h2; dsimp only at h2
  cases hL : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubLeftLocal with
  | none => rw [hL] at h2; cases h2
  | some leftIdx =>
  rw [hL] at h2; cases h2
  rw [FirTalos.instruction] at h3; dsimp only at h3; rw [hL] at h3; cases h3
  rw [FirTalos.instruction] at h4; cases h4
  rw [FirTalos.instruction] at h5; cases h5
  rw [FirTalos.instruction] at h6; dsimp only at h6; rw [hR] at h6; cases h6
  rw [FirTalos.instruction] at h7; cases h7
  rw [FirTalos.instruction] at h8; cases h8
  rw [FirTalos.instruction] at h9; cases h9
  rw [FirTalos.instruction] at hLast; dsimp only at hLast
  cases hRes : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubResultLocal with
  | none => rw [hRes] at hLast; cases hLast
  | some resIdx =>
  rw [hRes] at hLast; cases hLast
  rw [FirTalos.instruction] at hIf
  obtain ⟨thenP, hThen, hIf⟩ := Linker.bind_ok hIf
  obtain ⟨elseP, hElse, hIf⟩ := Linker.bind_ok hIf
  cases hIf
  obtain ⟨e1, eq1, he1, hE1, rfl⟩ := Linker.instructions_cons hElse
  obtain ⟨e2, eq2, he2, hE2, rfl⟩ := Linker.instructions_cons hE1
  obtain ⟨e3, eq3, he3, hE3, rfl⟩ := Linker.instructions_cons hE2
  obtain ⟨e4, eq4, he4, hENil, rfl⟩ := Linker.instructions_cons hE3
  rw [FirTalos.instructions] at hENil; cases hENil
  rw [FirTalos.instruction] at he1; dsimp only at he1; rw [hL] at he1; cases he1
  rw [FirTalos.instruction] at he2; dsimp only at he2; rw [hR] at he2; cases he2
  rw [FirTalos.instruction] at he3
  cases hCall : FirTalos.callIndex? out (.declaration ResidentBigNumeric.natSubFunction.name) with
  | none => rw [hCall] at he3; cases he3
  | some i =>
  rw [hCall] at he3; cases he3
  rw [FirTalos.instruction] at he4; dsimp only at he4; rw [hRes] at he4; cases he4
  obtain ⟨t1, tq1, ht1, hT1, rfl⟩ := Linker.instructions_cons hThen
  obtain ⟨t2, tq2, ht2, hT2, rfl⟩ := Linker.instructions_cons hT1
  obtain ⟨t3, tq3, ht3, hT3, rfl⟩ := Linker.instructions_cons hT2
  obtain ⟨t4, tq4, ht4, hTNil, rfl⟩ := Linker.instructions_cons hT3
  rw [FirTalos.instructions] at hTNil; cases hTNil
  rw [FirTalos.instruction] at ht1; dsimp only at ht1; rw [hL] at ht1; cases ht1
  rw [FirTalos.instruction] at ht2; dsimp only at ht2; rw [hR] at ht2; cases ht2
  rw [FirTalos.instruction] at ht3; cases ht3
  rw [FirTalos.instruction] at ht4
  obtain ⟨itP, hIt, ht4⟩ := Linker.bind_ok ht4
  obtain ⟨ieP, hIe, ht4⟩ := Linker.bind_ok ht4
  cases ht4
  obtain ⟨a1, aq1, ha1, hA1, rfl⟩ := Linker.instructions_cons hIt
  obtain ⟨a2, aq2, ha2, hANil, rfl⟩ := Linker.instructions_cons hA1
  rw [FirTalos.instructions] at hANil; cases hANil
  rw [FirTalos.instruction] at ha1; cases ha1
  rw [FirTalos.instruction] at ha2; dsimp only at ha2; rw [hRes] at ha2; cases ha2
  obtain ⟨b1, bq1, hb1, hB1, rfl⟩ := Linker.instructions_cons hIe
  obtain ⟨b2, bq2, hb2, hB2, rfl⟩ := Linker.instructions_cons hB1
  obtain ⟨b3, bq3, hb3, hB3, rfl⟩ := Linker.instructions_cons hB2
  obtain ⟨b4, bq4, hb4, hB4, rfl⟩ := Linker.instructions_cons hB3
  obtain ⟨b5, bq5, hb5, hB5, rfl⟩ := Linker.instructions_cons hB4
  obtain ⟨b6, bq6, hb6, hB6, rfl⟩ := Linker.instructions_cons hB5
  obtain ⟨b7, bq7, hb7, hB7, rfl⟩ := Linker.instructions_cons hB6
  obtain ⟨b8, bq8, hb8, hBNil, rfl⟩ := Linker.instructions_cons hB7
  rw [FirTalos.instructions] at hBNil; cases hBNil
  rw [FirTalos.instruction] at hb1; dsimp only at hb1; rw [hL] at hb1; cases hb1
  rw [FirTalos.instruction] at hb2; dsimp only at hb2; rw [hR] at hb2; cases hb2
  rw [FirTalos.instruction] at hb3; cases hb3
  rw [FirTalos.instruction] at hb4; cases hb4
  rw [FirTalos.instruction] at hb5; cases hb5
  rw [FirTalos.instruction] at hb6; cases hb6
  rw [FirTalos.instruction] at hb7; cases hb7
  rw [FirTalos.instruction] at hb8; dsimp only at hb8; rw [hRes] at hb8; cases hb8
  exact ⟨leftIdx, rightIdx, resIdx, i, rfl, rfl, rfl, rfl,
    findFVar_ne_of_ne (by intro h; injection h with h'; exact absurd h' (by decide)) hL hR, rfl⟩

end FirTalos.Linking.Joint.NatAddSub

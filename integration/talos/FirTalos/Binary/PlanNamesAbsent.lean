import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.ExternalNameSteps
import FirTalos.Binary.JointStringRead

/-!
# Generic Linker Plan Preservation for Absent External Names

Proves once—parametrically over any non-flat external declaration name `target : Name`
(`¬ ExternalNames.Flat target`) and any linker step `ownerStep`—that once `target` is absent
from imports and every function either contains a terminal/control instruction (`HasNonBlockNonCall`,
hence cannot satisfy `Cells`) or contains no call to `target` (`SafeFn target`), that absence
(`NoCell target`) is preserved through:

- every single step `applyStep false s` of `fullPolicySteps` before `.stringOperationsAvailable`
  (all 15 `PreScalarBoxStep` steps, `.scalarBoxesAvailable`, and all 11 `BetweenScalarAndString` steps),
- multi-step chains `applySteps` (both preserving `NoCell target` and producing `NoCell target`
  when `ownerStep` appears in the chain), and
- persistent rewrite-plan batches `applyPersistentPlan` (both preserving `HasExtImport target` /
  `NoCell target` and producing `NoCell target` when `ownerStep` runs inside a batch).

`namesInvariant`, `names_start`, and `stepAt_of_noCell` package this into a reusable
`PlanInvariant` / `HelperInstalled` front-end for any helper rewritten unconditionally without
requiring an import (starting with `JointUInt32DecEq`).
-/

set_option autoImplicit false

namespace FirTalos.Binary.PlanNamesAbsent

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.HelperExports
open FirTalos.Linker (PlanResult persistentPlan probeModule planTargets bind_ok)
open FirTalos.Linking.Joint.StringRead (HasExtImport)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps applyPersistentPlan isTailCallStep rewriteFunctionBatch
  rewriteInstructionBatch rewriteInstructionsBatch RewritePlan RewritePlan.mk
  RewritePlan.callSiteRewrites RewritePlan.callRewrites
  transform rewriteProbeName rewriteProbeLabel
  from Fir.Wasm.Emit.ResidentLinker
open private runtimeOpWithRewrites_keeps_import runtimeOp_keeps_import
  hasExtImport_of_decl_filter hasExtImport_of_runtime_filter
  Post.runtimeOpsUnchecked_of Post.mutBindings Post.cacheRewind_of
  transform_ok mapError_ok from FirTalos.Binary.JointStringRead
open private installClosureApplicationGlobals validateInput validateOutput
  internalizeOperationUnchecked internalizeOperationsUnchecked internalizeOperation
  internalizeOperationWithCallSiteRewrites getObjTagNatFunction RuntimeBinding
  RuntimeBinding.operation RuntimeBinding.name RuntimeBinding.function
  rewriteRuntimeInstructionBatch rewriteRuntimeFunction
  readProjectionFunction objectProjectionFunction usizeProjectionFunction scalarProjectionFunction wordProjection
  isClosureApplicationOperation existingClosureApplicationGlobals closureProjectionFunction
  takeClosureApplicationFunction closureMatchFunction
  from Fir.Wasm.Emit.ResidentRuntime
open private internalizeMatching operationName naturalFunction stringFunction
  from Fir.Wasm.Emit.ResidentLiteral
open private installCacheAwareRewind markPersistentFunction cacheSetFunction retainedObjectCache
  from Fir.Wasm.Emit.ResidentCache
open private internalizeBindings Binding Binding.operation Binding.name Binding.function
  rawAddressPrefix objectSetFunction scalarSetFunction usizeSetFunction
  from Fir.Wasm.Emit.ResidentMutation
open private incrementOnceFunction from Fir.Wasm.Emit.ResidentReferenceCount
open private specializeCheckedDecrementInstructions decrementWrapper deleteWrapper operationFunction
  from Fir.Wasm.Emit.ResidentRelease
open private rewriteInstructions rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentCallSite
open private BinaryNames.instructions from Fir.Wasm.Emit.BinaryNames
open private installPanic installPanic_facts buildPanicFunction_facts panicStubFor ResidentPanicReport.validateOutput from Fir.Wasm.Emit.ResidentPanicReport
open private singletonResult? freshEvaluator from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (routeOne)
open private core_bind fun_sizeOf alt_sizeOf from Fir.Wasm.LoweredCalls
open private ResidentConstructor.installBinding ResidentConstructor.Binding
  ResidentConstructor.Binding.operation ResidentConstructor.Binding.name ResidentConstructor.Binding.function
  ResidentConstructor.rewriteFunction ResidentConstructor.rewriteInstruction
  ResidentConstructor.typedAddressResult
  from Fir.Wasm.Emit.ResidentConstructor
open private ResidentLiteral.installBinding ResidentLiteral.Binding
  ResidentLiteral.Binding.operation ResidentLiteral.Binding.name ResidentLiteral.Binding.function
  ResidentLiteral.rewriteFunction ResidentLiteral.rewriteInstruction ResidentLiteral.retagAddress
  from Fir.Wasm.Emit.ResidentLiteral
open private ResidentClosureAllocation.HelperKey ResidentClosureAllocation.HelperKey.fields
  ResidentClosureAllocation.HelperKey.result
  ResidentClosureAllocation.Binding ResidentClosureAllocation.Binding.key
  ResidentClosureAllocation.Binding.name ResidentClosureAllocation.Binding.function
  ResidentClosureAllocation.RewriteBinding ResidentClosureAllocation.RewriteBinding.mk
  ResidentClosureAllocation.RewriteBinding.name
  ResidentClosureAllocation.rewriteInstructions ResidentClosureAllocation.rewriteInstruction
  ResidentClosureAllocation.partialApplicationFunctionForKey
  from Fir.Wasm.Emit.ResidentClosureAllocation
open private ResidentReferenceCount.Binding ResidentReferenceCount.Binding.operation
  ResidentReferenceCount.Binding.name ResidentReferenceCount.Binding.function
  ResidentReferenceCount.rewriteInstruction
  from Fir.Wasm.Emit.ResidentReferenceCount
open private ResidentRelease.rewriteFunction ResidentRelease.rewriteInstruction
  from Fir.Wasm.Emit.ResidentRelease
open private ResidentCache.rewriteFunction ResidentCache.rewriteInstruction
  from Fir.Wasm.Emit.ResidentCache
open private ResidentScalarBox.Binding ResidentScalarBox.Binding.mk ResidentScalarBox.Binding.operation
  ResidentScalarBox.Binding.name ResidentScalarBox.Binding.function
  ResidentScalarBox.rewriteInstruction ResidentScalarBox.installBinding
  ResidentScalarBox.runtimeName? ResidentScalarBox.runtimeFunction
  from Fir.Wasm.Emit.ResidentScalarBox
open private ResidentNumeric.rewriteFunction ResidentNumeric.rewriteInstruction
  from Fir.Wasm.Emit.ResidentNumeric
open private ResidentBigNumeric.rewriteFunction ResidentBigNumeric.rewriteInstruction
  ResidentBigNumeric.replacementNames ResidentBigNumeric.internalCallSiteRewrites
  from Fir.Wasm.Emit.ResidentBigNumeric
open private ResidentNatArithmetic.rewriteInstruction
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private batch from FirTalos.Binary.ExternalNamePlan
open private ResidentFixedWidth.internalizeSelected ResidentFixedWidth.rewriteInstruction
  from Fir.Wasm.Emit.ResidentFixedWidth
open private ResidentFloat.internalizeRuntime ResidentFloat.internalizeRuntimeOne
  ResidentFloat.rewriteRuntimeFunction ResidentFloat.rewriteRuntimeInstruction
  ResidentFloat.rewriteExternalInstruction ResidentFloat.runtimeName? ResidentFloat.runtimeFunction
  from Fir.Wasm.Emit.ResidentFloat
open private ResidentArray.internalizeSelected ResidentArray.functionsFor
  ResidentArray.rewriteInstruction
  from Fir.Wasm.Emit.ResidentArray
open private ResidentByteArray.internalizeSelected ResidentByteArray.functionsFor
  ResidentByteArray.rewriteInstruction
  from Fir.Wasm.Emit.ResidentByteArray
open private ResidentNatMod.rewriteInstruction from Fir.Wasm.Emit.ResidentNatMod
open private ResidentNatShift.rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift
open private ResidentPlatform.rewriteInstruction from Fir.Wasm.Emit.ResidentPlatform
open private ResidentUSize.rewriteInstruction from Fir.Wasm.Emit.ResidentUSize

/-! ## Section 1: Generic `SafeFn`, `NoCell`, and Flat-Name Call Predicates -/

/-- Instruction that is a terminal or structured control/set instruction (never `.block`,
`.call`, or `.localGet`, so never deleted by `specializeCheckedDecrementInstructions` and never
satisfies `Cells`). -/
def IsTerminalOrControl : Ins → Prop
  | .ret | .unreachable | .br _ | .ifElse _ _ | .loop _ _ | .localSet _ => True
  | _ => False

/-- Body containing at least one `IsTerminalOrControl` instruction. -/
def HasNonBlockNonCall (body : List Ins) : Prop :=
  ∃ i ∈ body, IsTerminalOrControl i

/-- A function that either cannot satisfy `Cells` (via an `IsTerminalOrControl` instruction)
or makes no call to `.declaration target` anywhere in its body. -/
def SafeFn (target : Name) (f : FwFunction) : Prop :=
  HasNonBlockNonCall f.body ∨ Calls (· ≠ target) f.body (fun _ => True)

/-- `m` has no external import of `target` and every function in `m` is `SafeFn target`. -/
def NoCell (target : Name) (m : FwModule) : Prop :=
  m.imports.any (·.declaration? == some target) = false ∧
  ∀ f ∈ m.functions, SafeFn target f

theorem safeFn_of_ret {target : Name} {f : FwFunction} (h : .ret ∈ f.body) : SafeFn target f :=
  .inl ⟨.ret, h, trivial⟩

theorem safeFn_of_unreach {target : Name} {f : FwFunction} (h : .unreachable ∈ f.body) : SafeFn target f :=
  .inl ⟨.unreachable, h, trivial⟩

theorem safeFn_of_ifElse {target : Name} {f : FwFunction} {a b : List Ins}
    (h : .ifElse a b ∈ f.body) : SafeFn target f :=
  .inl ⟨.ifElse a b, h, trivial⟩

theorem safeFn_of_localSet {target : Name} {f : FwFunction} {v : FVarId}
    (h : .localSet v ∈ f.body) : SafeFn target f :=
  .inl ⟨.localSet v, h, trivial⟩

theorem safeFn_no_cell {target : Name} {f : FwFunction} (hSafe : SafeFn target f) (hCells : Cells f)
    {j : Nat} {l : FVarId} (hAt : f.body[j]? = some (.block l [.call (.declaration target)])) :
    False := by
  rcases hSafe with ⟨i, hi, htc⟩ | hCalls
  · obtain ⟨l', b', rfl⟩ := hCells.blocks i hi
    exact htc
  · have hMem : Instruction.block l [.call (.declaration target)] ∈ f.body :=
      List.mem_of_getElem? hAt
    have hWalk : ∀ (xs : List Ins), Calls (· ≠ target) xs (fun _ => True) →
        ∀ x ∈ xs, CallsOne (· ≠ target) x (fun _ => True) := by
      intro xs
      induction xs with
      | nil => intro _ _ hm; cases hm
      | cons hd tl ih =>
        intro hc x hm
        rw [Calls] at hc
        rcases List.mem_cons.mp hm with rfl | htl
        · exact hc.1
        · exact ih hc.2 x htl
    have hOne := hWalk f.body hCalls _ hMem
    rw [CallsOne, Calls, CallsOne] at hOne
    exact hOne.1 rfl

theorem calls_append_iff {P : Name → Prop} {W : RuntimeOp → Prop} (xs ys : List Ins) :
    Calls P (xs ++ ys) W ↔ Calls P xs W ∧ Calls P ys W := by
  induction xs with
  | nil => simp [Calls]
  | cons x xs ih =>
    simp only [List.cons_append, Calls, ih, and_assoc]

def isFlatBool : Name → Bool
  | .str .anonymous _ => true
  | _ => false

theorem flat_of_isFlatBool {n : Name} (h : isFlatBool n = true) :
    FirTalos.Binary.ExternalNames.Flat n := by
  cases n with
  | str p s =>
    cases p with
    | anonymous => exact ⟨s, rfl⟩
    | _ => cases h
  | _ => cases h

theorem ne_of_flat {target n : Name} (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target)
    (hFlat : FirTalos.Binary.ExternalNames.Flat n) : n ≠ target :=
  fun hEq => hNotFlat (hEq ▸ hFlat)

theorem isSimple_ne {target : Name} (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target)
    (s : String) : Name.mkSimple s ≠ target :=
  ne_of_flat hNotFlat ⟨s, rfl⟩

def hasNonBlockNonCallBool (body : List Ins) : Bool :=
  body.any fun
    | .ret | .unreachable | .br _ | .ifElse _ _ | .loop _ _ | .localSet _ => true
    | _ => false

theorem safeFn_of_bool {target : Name} {f : FwFunction} (h : hasNonBlockNonCallBool f.body = true) :
    SafeFn target f := by
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.mp h
  refine .inl ⟨i, hi, ?_⟩
  cases i <;> simp [IsTerminalOrControl] at hb ⊢

theorem safeFn_of_all_bool {target : Name} {arr : Array FwFunction}
    (hAll : arr.toList.all (fun f => hasNonBlockNonCallBool f.body) = true) {g : FwFunction} (hg : g ∈ arr) :
    SafeFn target g :=
  safeFn_of_bool (List.all_eq_true.mp hAll g (Array.mem_toList_iff.mpr hg))

mutual
def callsOneAllFlatBool : Ins → Bool
  | .call (.declaration n) => isFlatBool n
  | .block _ b => callsAllFlatBool b
  | .loop _ b => callsAllFlatBool b
  | .ifElse a b => callsAllFlatBool a && callsAllFlatBool b
  | _ => true

def callsAllFlatBool : List Ins → Bool
  | [] => true
  | i :: is => callsOneAllFlatBool i && callsAllFlatBool is
end

mutual
theorem calls_of_flat_bool {target : Name} (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target) :
    ∀ (ins : List Ins), callsAllFlatBool ins = true → Calls (· ≠ target) ins (fun _ => True)
  | [], _ => by simp [Calls]
  | i :: is, hb => by
    simp only [callsAllFlatBool, Bool.and_eq_true] at hb
    rw [Calls]
    exact ⟨callsOne_of_flat_bool hNotFlat i hb.1, calls_of_flat_bool hNotFlat is hb.2⟩
termination_by ins => sizeOf ins

theorem callsOne_of_flat_bool {target : Name} (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target) :
    ∀ (i : Ins), callsOneAllFlatBool i = true → CallsOne (· ≠ target) i (fun _ => True)
  | i, hb => by
    cases i with
    | call t =>
      cases t with
      | declaration n =>
        simp only [callsOneAllFlatBool] at hb
        rw [CallsOne]
        exact ne_of_flat hNotFlat (flat_of_isFlatBool hb)
      | runtime _ => rw [CallsOne]; trivial
    | block _ b =>
      simp only [callsOneAllFlatBool] at hb
      rw [CallsOne]; exact calls_of_flat_bool hNotFlat b hb
    | loop _ b =>
      simp only [callsOneAllFlatBool] at hb
      rw [CallsOne]; exact calls_of_flat_bool hNotFlat b hb
    | ifElse a b =>
      simp only [callsOneAllFlatBool, Bool.and_eq_true] at hb
      rw [CallsOne]; exact ⟨calls_of_flat_bool hNotFlat a hb.1, calls_of_flat_bool hNotFlat b hb.2⟩
    | _ => simp [CallsOne]
termination_by i => sizeOf i
end

theorem rws_calls_of_flat_bool {target : Name} (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target)
    {rws : Array ResidentCallSite.Rewrite}
    (hAll : rws.toList.all (fun r => callsAllFlatBool r.body) = true) :
    ∀ r ∈ rws, Calls (· ≠ target) r.body (fun _ => True) := fun r hr =>
  calls_of_flat_bool hNotFlat r.body (List.all_eq_true.mp hAll r (Array.mem_toList_iff.mpr hr))

theorem safeFn_of_mapCalls_general {target : Name} {fExt : Name → Name} {fRun : RuntimeOp → Option Name}
    (hExt : ∀ n, n ≠ target → fExt n ≠ target)
    (hRun : ∀ op n, fRun op = some n → n ≠ target)
    {f : FwFunction} (h : SafeFn target f) :
    SafeFn target { f with body := f.body.map (Instruction.mapCalls fExt fRun) } := by
  have hNB : ∀ (ins : List Ins), HasNonBlockNonCall ins →
      HasNonBlockNonCall (ins.map (Instruction.mapCalls fExt fRun)) := by
    intro ins ⟨i, hi, htc⟩
    refine ⟨Instruction.mapCalls fExt fRun i, List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
    cases i <;> simp [Instruction.mapCalls, IsTerminalOrControl] at htc ⊢
  rcases h with h1 | h2
  · exact .inl (hNB f.body h1)
  · exact .inr (calls_mapCalls hExt hRun f.body h2)
where
  calls_mapCalls {fExt : Name → Name} {fRun : RuntimeOp → Option Name}
      (hExt : ∀ n, n ≠ target → fExt n ≠ target)
      (hRun : ∀ op n, fRun op = some n → n ≠ target) :
      ∀ (ins : List Ins), Calls (· ≠ target) ins (fun _ => True) →
        Calls (· ≠ target) (ins.map (Instruction.mapCalls fExt fRun)) (fun _ => True)
    | [], _ => by simp [Calls]
    | i :: rest, hc => by
      rw [Calls] at hc
      simp only [List.map_cons, Calls]
      refine ⟨?_, calls_mapCalls hExt hRun rest hc.2⟩
      cases i with
      | call t =>
        cases t with
        | declaration n =>
          rw [CallsOne] at hc
          simp only [Instruction.mapCalls, CallsOne]
          exact hExt n hc.1
        | runtime op =>
          simp only [Instruction.mapCalls]
          cases hG : fRun op with
          | none => simp [CallsOne]
          | some nm => simp only [CallsOne]; exact hRun op nm hG
      | block l b =>
        rw [CallsOne] at hc
        simp only [Instruction.mapCalls, CallsOne]
        exact calls_mapCalls hExt hRun b hc.1
      | loop l b =>
        rw [CallsOne] at hc
        simp only [Instruction.mapCalls, CallsOne]
        exact calls_mapCalls hExt hRun b hc.1
      | ifElse a b =>
        rw [CallsOne] at hc
        simp only [Instruction.mapCalls, CallsOne]
        exact ⟨calls_mapCalls hExt hRun a hc.1.1, calls_mapCalls hExt hRun b hc.1.2⟩
      | _ => simp [Instruction.mapCalls, CallsOne]
  termination_by ins => sizeOf ins

theorem safeFn_of_mapCalls_id_helper {target : Name} {fr : RuntimeOp → Option Name}
    (hFr : ∀ op nm, fr op = some nm → nm ≠ target)
    {f : FwFunction} (h : SafeFn target f) :
    SafeFn target { f with body := f.body.map (Instruction.mapCalls id fr) } :=
  safeFn_of_mapCalls_general (fun _ hNe => hNe) hFr h

theorem calls_of_mapCalls_all {target : Name} {fExt : Name → Name} {fRun : RuntimeOp → Option Name}
    (hExt : ∀ n, fExt n ≠ target)
    (hRun : ∀ op n, fRun op = some n → n ≠ target) :
    ∀ (ins : List Ins),
      Calls (· ≠ target) (ins.map (Instruction.mapCalls fExt fRun)) (fun _ => True)
  | [] => by simp [Calls]
  | i :: rest => by
    simp only [List.map_cons, Calls]
    refine ⟨?_, calls_of_mapCalls_all hExt hRun rest⟩
    cases i with
    | call t =>
      cases t with
      | declaration n => simp only [Instruction.mapCalls, CallsOne]; exact hExt n
      | runtime op =>
        simp only [Instruction.mapCalls]
        cases hG : fRun op with
        | none => simp [CallsOne]
        | some nm => simp only [CallsOne]; exact hRun op nm hG
    | block l b =>
      simp only [Instruction.mapCalls, CallsOne]
      exact calls_of_mapCalls_all hExt hRun b
    | loop l b =>
      simp only [Instruction.mapCalls, CallsOne]
      exact calls_of_mapCalls_all hExt hRun b
    | ifElse a b =>
      simp only [Instruction.mapCalls, CallsOne]
      exact ⟨calls_of_mapCalls_all hExt hRun a, calls_of_mapCalls_all hExt hRun b⟩
    | _ => simp [Instruction.mapCalls, CallsOne]
termination_by ins => sizeOf ins

theorem any_decl_eq_true_iff_hasExtImport (target : Name) (m : FwModule) :
    m.imports.any (·.declaration? == some target) = true ↔ HasExtImport target m := by
  constructor
  · intro h
    obtain ⟨imp, hMem, hEq⟩ := Array.any_eq_true'.mp h
    have hD : imp.declaration? = some target := beq_iff_eq.mp hEq
    cases hK : imp.key with
    | runtime _ => simp [Fir.Wasm.Import.declaration?, hK] at hD
    | external n =>
      simp only [Fir.Wasm.Import.declaration?, hK, Option.some.injEq] at hD
      subst hD; exact ⟨imp, hMem, hK⟩
  · rintro ⟨imp, hMem, hKey⟩
    exact Array.any_eq_true'.mpr ⟨imp, hMem, by simp [Fir.Wasm.Import.declaration?, hKey]⟩

theorem noExtImport_of_runtime_filter {target : Name} {m : FwModule}
    (hNo : m.imports.any (·.declaration? == some target) = false)
    (ops : Array RuntimeOp) :
    (ops.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (·.operation?.isNone)).any
      (·.declaration? == some target) = false := by
  cases h : (ops.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (·.operation?.isNone)).any
      (·.declaration? == some target) with
  | false => rfl
  | true =>
    obtain ⟨imp, hMem, hEq⟩ := Array.any_eq_true'.mp h
    rcases Array.mem_append.mp hMem with hRun | hFilt
    · obtain ⟨i, _, rfl⟩ := Array.mem_mapIdx.mp hRun
      simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.declaration?] at hEq
    · have hIn := (Array.mem_filter.mp hFilt).1
      have hT : m.imports.any (·.declaration? == some target) = true :=
        Array.any_eq_true'.mpr ⟨imp, hIn, hEq⟩
      rw [hT] at hNo; cases hNo

theorem noExtImport_of_decl_filter {target : Name} {m : FwModule}
    (hNo : m.imports.any (·.declaration? == some target) = false)
    (p : Fir.Wasm.Import → Bool) :
    (m.imports.filter p).any (·.declaration? == some target) = false := by
  cases h : (m.imports.filter p).any (·.declaration? == some target) with
  | false => rfl
  | true =>
    obtain ⟨imp, hMem, hEq⟩ := Array.any_eq_true'.mp h
    have hT : m.imports.any (·.declaration? == some target) = true :=
      Array.any_eq_true'.mpr ⟨imp, (Array.mem_filter.mp hMem).1, hEq⟩
    rw [hT] at hNo; cases hNo

/-! ## Section 2: `HasNonBlockNonCall` for Every Function at Linker Start -/


private theorem compileJump_hasNonBlockNonCall {ctx : Fir.Wasm.Context}
    {fvarId : FVarId} {args : Array (LCNF.Arg .impure)} {body : List Ins}
    (ok : Fir.Wasm.compileJump ctx fvarId args = .ok body) :
    HasNonBlockNonCall body := by
  unfold Fir.Wasm.compileJump at ok
  cases hJ : Fir.Wasm.findJoinPoint? ctx.joins fvarId with
  | none => simp [hJ] at ok
  | some decl =>
    simp only [hJ, Bind.bind, Except.bind] at ok
    split at ok
    · simp at ok
    · obtain ⟨_, _, ok⟩ := bind_ok ok
      cases ok
      exact ⟨.br fvarId, by simp, trivial⟩

private theorem compileCaseChainWithM_compileM_hasNonBlockNonCall
    (ctx : Fir.Wasm.Context) (mode : Fir.Wasm.CaseDiscriminatorMode) (discr : FVarId)
    (alts : List (LCNF.Alt .impure)) (fb : List Ins)
    (hFb : HasNonBlockNonCall fb)
    {res : List Ins}
    (ok : Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCodeCore ctx) mode discr alts fb = some (.ok res)) :
    HasNonBlockNonCall res := by
  induction alts with
  | nil =>
    simp only [Fir.Wasm.compileCaseChainWithM] at ok
    cases ok; exact hFb
  | cons alt rest ih =>
    cases alt with
    | default _ =>
      simp only [Fir.Wasm.compileCaseChainWithM] at ok
      exact ih ok
    | ctorAlt info code =>
      simp only [Fir.Wasm.compileCaseChainWithM] at ok
      cases hFit : Fir.Wasm.caseConstructorTagFits mode info with
      | false =>
        simp only [hFit, Bool.false_eq_true, ↓reduceIte] at ok
        cases ok
      | true =>
        simp only [hFit, ↓reduceIte] at ok
        obtain ⟨w1, _, ok⟩ := core_bind ok
        obtain ⟨w2, _, ok⟩ := core_bind ok
        change some (Except.ok _) = some (Except.ok res) at ok
        cases ok
        exact ⟨.ifElse w1 w2, by simp, trivial⟩
    | alt _ _ _ h => nomatch h

private theorem compileCodeCore_hasNonBlockNonCall (code : LCNF.Code .impure)
    {ctx : Fir.Wasm.Context} {body : List Ins}
    (ok : Fir.Wasm.compileCodeCore ctx code = some (.ok body)) :
    HasNonBlockNonCall body := by
  rw [Fir.Wasm.compileCodeCore.eq_def] at ok
  cases code with
  | «let» d k =>
    obtain ⟨v, _, ok⟩ := core_bind ok
    obtain ⟨r, _, ok⟩ := core_bind ok
    cases ok
    exact ⟨.localSet d.fvarId, by simp, trivial⟩
  | «fun» _ _ h => nomatch h
  | jp d k =>
    obtain ⟨e, _, ok⟩ := core_bind ok
    obtain ⟨b, hb, ok⟩ := core_bind ok
    cases ok
    have := fun_sizeOf d k
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall d.value hb
    exact ⟨i, List.mem_cons_of_mem _ hi, htc⟩
  | jmp fvarId args =>
    dsimp only at ok
    exact compileJump_hasNonBlockNonCall (Option.some.inj ok)
  | cases cs =>
    obtain ⟨fb, hf, ok⟩ := core_bind ok
    have hFb : HasNonBlockNonCall fb := by
      unfold Fir.Wasm.compileCaseFallbackWithM at hf
      split at hf
      · next d found =>
        have hMem := List.mem_of_find?_eq_some found
        have : sizeOf d < sizeOf (LCNF.Code.cases cs) :=
          Nat.lt_trans (by simp_wf) (alt_sizeOf hMem)
        exact compileCodeCore_hasNonBlockNonCall d hf
      · rename_i hNomatch; exact nomatch hNomatch
      · cases hf; exact ⟨.unreachable, by simp, trivial⟩
      · cases hf; exact ⟨.unreachable, by simp, trivial⟩
    exact compileCaseChainWithM_compileM_hasNonBlockNonCall ctx _ cs.discr cs.alts.toList fb hFb ok
  | «return» x =>
    obtain ⟨r, _, ok⟩ := core_bind ok
    cases ok
    exact ⟨.ret, by simp, trivial⟩
  | unreach _ =>
    cases ok
    exact ⟨.unreachable, by simp, trivial⟩
  | oset _ _ _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    exact ⟨i, by simp [hi], htc⟩
  | uset _ _ _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    exact ⟨i, by simp [hi], htc⟩
  | sset _ _ _ _ _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    exact ⟨i, by simp [hi], htc⟩
  | setTag _ _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    exact ⟨i, by simp [hi], htc⟩
  | inc _ _ _ pers k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    split at ok
    · cases ok; exact ⟨i, hi, htc⟩
    · obtain ⟨_, _, ok⟩ := core_bind ok
      cases ok; exact ⟨i, by simp [hi], htc⟩
  | dec _ _ _ pers _ k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    split at ok
    · cases ok; exact ⟨i, hi, htc⟩
    · obtain ⟨_, _, ok⟩ := core_bind ok
      cases ok; exact ⟨i, by simp [hi], htc⟩
  | del _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    exact ⟨i, by simp [hi], htc⟩
termination_by sizeOf code

private theorem lower_hasNonBlockNonCall {program : ImpureProgram} {m : FwModule}
    (ok : Fir.Wasm.lower program = .ok m) :
    ∀ f ∈ m.functions, HasNonBlockNonCall f.body := by
  have hDeclOne : ∀ d g,
      Fir.Wasm.lowerDeclWithClosureCandidates program (Fir.Wasm.cachedDeclarationNames program) none d =
        .ok (some g) →
      HasNonBlockNonCall g.body := by
    intro d g h1
    unfold Fir.Wasm.lowerDeclWithClosureCandidates at h1
    dsimp only at h1
    cases hV : d.value with
    | extern _ => rw [hV] at h1; cases h1
    | code code =>
      rw [hV] at h1
      dsimp only at h1
      obtain ⟨_, _, h1⟩ := bind_ok h1
      obtain ⟨_, _, h1⟩ := bind_ok h1
      obtain ⟨_, _, h1⟩ := bind_ok h1
      obtain ⟨body, hBody, h1⟩ := bind_ok h1
      have hCore := Fir.Wasm.finishCompileResult_eq_ok_iff.mp hBody
      have hNB := compileCodeCore_hasNonBlockNonCall code hCore
      cases hEff : Fir.Wasm.effectiveDeclarationResultKind? d with
      | some kind =>
        simp only [hEff] at h1; cases h1; exact hNB
      | none =>
        simp only [hEff] at h1
        cases hRk : Fir.Wasm.resultKinds d.type with
        | error _ => simp [hRk] at h1
        | ok _ => simp [hRk] at h1; cases h1; exact hNB
  have hFilterMap : ∀ (xs : List (LCNF.Decl .impure)) (ys : List FwFunction),
      xs.filterMapM (Fir.Wasm.lowerDeclWithClosureCandidates program
        (Fir.Wasm.cachedDeclarationNames program) none) = .ok ys →
      ∀ g ∈ ys, HasNonBlockNonCall g.body := by
    intro xs
    induction xs with
    | nil => intro ys h; cases h; intro _ hm; cases hm
    | cons d ds ih =>
      intro ys h
      rw [List.filterMapM_cons] at h
      obtain ⟨opt, h1, h⟩ := bind_ok h
      cases opt with
      | none => exact ih ys h
      | some g0 =>
        obtain ⟨rest, h2, h⟩ := bind_ok h
        cases h
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact hDeclOne d g h1
        · exact ih rest h2 g hg'
  unfold Fir.Wasm.lower Fir.Wasm.lowerWithClosureTargetFilter at ok
  obtain ⟨declared, hD, ok⟩ := bind_ok ok
  have hDecSafe : ∀ f ∈ declared, HasNonBlockNonCall f.body := by
    have hL : program.decls.toList.filterMapM
        (Fir.Wasm.lowerDeclWithClosureCandidates program
          (Fir.Wasm.cachedDeclarationNames program) none) = .ok declared.toList := by
      dsimp only [Option.map] at hD
      rw [← Array.toList_filterMapM, hD]; rfl
    exact fun f hf => hFilterMap _ _ hL f (Array.mem_toList_iff.mpr hf)
  have hPost : Post (fun o : FwModule => ∀ f ∈ o.functions, HasNonBlockNonCall f.body) ((do
      let applied := Fir.Wasm.applyFunctions program (Option.getD none program.decls) declared
      unless program.decls.all fun decl => (Fir.Wasm.applyArity? decl.name).isNone do
        throw (Fir.Wasm.CompileError.malformed "a declaration uses the name of a generated apply function")
      let functions := declared ++ applied
      let operations := Fir.Wasm.addDeclaredCacheOps
        (Fir.Wasm.cachedDeclarationNames program) declared (Fir.Wasm.collectRuntimeOps functions)
      unless operations.all RuntimeOp.abiWellFormed do
        throw (Fir.Wasm.CompileError.malformed "generated runtime operation violates the semantic ABI")
      let runtimeImports := operations.mapIdx Fir.Wasm.runtimeImport
      let externalImports ← program.decls.filterMapM fun decl =>
        match decl.value with
        | .extern _ => do
            match Fir.Wasm.externalImport decl with
            | .ok import_ => return some import_
            | .error error => throw (Fir.Wasm.CompileError.abi error)
        | .code _ => pure none
      let exports := declared.map (·.name)
      return {
        imports := runtimeImports ++ externalImports
        functions
        exports
        initializers := Fir.Wasm.cachedDeclarationNames program
        runtimeOperations := operations
        closureDispatch := Fir.Wasm.collectClosureDispatch operations
        closureDescriptors := Fir.Wasm.collectClosureDescriptors operations }) :
      Except Fir.Wasm.CompileError FwModule) := by
    post
    intro f hf
    rcases Array.mem_append.mp hf with hMemD | hMemA
    · exact hDecSafe f hMemD
    · unfold Fir.Wasm.applyFunctions at hMemA
      obtain ⟨i, _, rfl⟩ := Array.mem_map.mp hMemA
      exact ⟨.ret, by simp [Fir.Wasm.applyFunction], trivial⟩
  exact hPost m ok

private theorem tailCall_rewriteFunction_hasNonBlockNonCall {f : FwFunction}
    (h : HasNonBlockNonCall f.body) :
    HasNonBlockNonCall (TailCall.rewriteFunction f).1.body := by
  unfold TailCall.rewriteFunction
  split
  · exact h
  · refine ⟨_, List.mem_cons_self .., trivial⟩

private theorem binaryNames_instructions_hasNonBlockNonCall (ren : Name → Name) :
    ∀ (ins : List Ins), HasNonBlockNonCall ins → HasNonBlockNonCall (BinaryNames.instructions ren ins)
  | [], ⟨_, hi, _⟩ => nomatch hi
  | i :: rest, ⟨k, hk, htc⟩ => by
    rcases List.mem_cons.mp hk with rfl | hrest
    · cases k with
      | ret => exact ⟨.ret, by simp [BinaryNames.instructions], trivial⟩
      | unreachable => exact ⟨.unreachable, by simp [BinaryNames.instructions], trivial⟩
      | br l => exact ⟨.br l, by simp [BinaryNames.instructions], trivial⟩
      | localSet v =>
        exact ⟨.localSet (Fir.Wasm.Symbol.binaryLocalName v), by simp [BinaryNames.instructions], trivial⟩
      | loop l b =>
        exact ⟨.loop l (BinaryNames.instructions ren b), by simp [BinaryNames.instructions], trivial⟩
      | ifElse a b =>
        exact ⟨.ifElse (BinaryNames.instructions ren a) (BinaryNames.instructions ren b),
          by simp [BinaryNames.instructions], trivial⟩
      | _ => exact htc.elim
    · obtain ⟨x, hx, hxtc⟩ := binaryNames_instructions_hasNonBlockNonCall ren rest ⟨k, hrest, htc⟩
      cases i with
      | call t => cases t <;> exact ⟨x, by simp [BinaryNames.instructions, hx], hxtc⟩
      | _ => exact ⟨x, by simp [BinaryNames.instructions, hx], hxtc⟩

private theorem specializeCheckedDec_hasNonBlockNonCall (locals : Fir.Wasm.LocalKinds) :
    ∀ (ins : List Ins), HasNonBlockNonCall ins →
      HasNonBlockNonCall (specializeCheckedDecrementInstructions locals ins)
  | [], ⟨_, hi, _⟩ => nomatch hi
  | i :: rest, ⟨k, hk, htc⟩ => by
    unfold specializeCheckedDecrementInstructions
    split
    · rename_i hNil; cases hNil
    · rename_i v a of_ rest' hEq
      have hRest' : k ∈ rest' := by
        rw [hEq] at hk
        rcases List.mem_cons.mp hk with rfl | hk1
        · exact htc.elim
        · rcases List.mem_cons.mp hk1 with rfl | hk2
          · exact htc.elim
          · exact hk2
      have hSz : sizeOf rest' < sizeOf (i :: rest) := by rw [hEq]; simp_wf; omega
      obtain ⟨y, hy, hytc⟩ := specializeCheckedDec_hasNonBlockNonCall locals rest' ⟨k, hRest', htc⟩
      split
      · exact ⟨y, hy, hytc⟩
      · exact ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), hytc⟩
    · rename_i hd tl _ hEq
      injection hEq with hHd hTl; subst hHd; subst hTl
      rcases List.mem_cons.mp hk with rfl | hrest
      · cases k with
        | ret | unreachable | br _ | localSet _ =>
          exact ⟨_, List.mem_cons_self .., trivial⟩
        | loop l b =>
          exact ⟨.loop l (specializeCheckedDecrementInstructions locals b),
            List.mem_cons_self .., trivial⟩
        | ifElse a b =>
          exact ⟨.ifElse (specializeCheckedDecrementInstructions locals a)
            (specializeCheckedDecrementInstructions locals b),
            List.mem_cons_self .., trivial⟩
        | _ => exact htc.elim
      · obtain ⟨x, hx, hxtc⟩ := specializeCheckedDec_hasNonBlockNonCall locals rest ⟨k, hrest, htc⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, hxtc⟩
termination_by ins => sizeOf ins

private theorem installFunctions_hasNonBlockNonCall {m0 p : FwModule}
    {d : ResidentPanicReport.Descriptor}
    (h0 : ∀ f ∈ m0.functions, HasNonBlockNonCall f.body)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes } m0 = .ok (p, d)) :
    ∀ f ∈ p.functions, HasNonBlockNonCall f.body := by
  have hPanP : ∀ m1, (∀ f ∈ m1.functions, HasNonBlockNonCall f.body) →
      Post (fun o : FwModule => ∀ f ∈ o.functions, HasNonBlockNonCall f.body) (installPanic m1) := by
    intro m1 h1 o ho f hf
    obtain ⟨_, _, _, _, _, _, _, added, hFns, _, hAdded⟩ := installPanic_facts ho
    rw [hFns] at hf
    rcases Array.mem_append.mp hf with hOld | hNew
    · exact h1 f hOld
    · obtain ⟨_, _, _, hBuild⟩ := hAdded f hNew
      obtain ⟨_, _, _, _, _, hCases⟩ := buildPanicFunction_facts hBuild
      rcases hCases with ⟨rfl, _, _⟩ | ⟨dk, mk, rfl, _, _⟩ | ⟨rfl, _⟩
      · exact ⟨.ret, by simp [ResidentPanicReport.panicFunction, ResidentPanicReport.panicFunctionFor], trivial⟩
      · exact ⟨.ret, by simp [ResidentPanicReport.panicFunctionFor], trivial⟩
      · exact ⟨.unreachable, by simp [panicStubFor], trivial⟩
  have hValOut : ∀ (m2 : FwModule), (∀ f ∈ m2.functions, HasNonBlockNonCall f.body) →
      Post (fun o : FwModule => ∀ f ∈ o.functions, HasNonBlockNonCall f.body)
        (ResidentPanicReport.validateOutput m2) := by
    intro m2 h2 o ho
    unfold ResidentPanicReport.validateOutput at ho
    cases hV : Fir.Wasm.validateModule m2 with
    | error _ => simp [hV, Except.mapError, Except.map] at ho
    | ok _ =>
      simp only [hV, Except.mapError, Except.map, Except.ok.injEq] at ho
      subst ho; exact h2
  have hInst : Post (fun r : FwModule × ResidentPanicReport.Descriptor =>
      ∀ f ∈ r.1.functions, HasNonBlockNonCall f.body)
      (ResidentPanicReport.installFunctions { capacity := floorReportBytes } m0) := by
    unfold ResidentPanicReport.installFunctions
    refine Post.keep fun _ _ => ?_
    refine Post.ite (fun _ => ?_) (fun _ => Post.throwBind)
    refine Post.keep fun _ _ => ?_
    refine Post.keep fun desc _ => ?_
    refine Post.bind (fun o : FwModule => ∀ f ∈ o.functions, HasNonBlockNonCall f.body)
      (hPanP _ h0) (fun m1 h1 => ?_)
    refine Post.bind (fun o : FwModule => ∀ f ∈ o.functions, HasNonBlockNonCall f.body)
      (hValOut _ (fun f hf => by
        rcases Array.mem_append.mp hf with hOld | hNew
        · exact h1 f hOld
        · simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hNew
          rcases hNew with rfl | rfl
          · exact ⟨_, List.mem_append_left _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), trivial⟩
          · exact ⟨.ret, by simp [ResidentPanicReport.resetFunction], trivial⟩))
      (fun res h2 => Post.pure h2)
  exact hInst (p, d) install

private theorem routeOne_hasNonBlockNonCall {m0 out : FwModule} {x : Name}
    (h0 : ∀ f ∈ m0.functions, HasNonBlockNonCall f.body)
    (ok : routeOne m0 x = .ok out) :
    ∀ f ∈ out.functions, HasNonBlockNonCall f.body := by
  unfold routeOne at ok
  cases hSlot : m0.initializers.findIdx? (· == x) with
  | none => simp only [hSlot] at ok; cases ok; exact h0
  | some slot =>
    simp only [hSlot] at ok
    cases hIdx : m0.functions.findIdx? (·.name == x) with
    | none => simp only [hIdx] at ok; cases ok; exact h0
    | some idx =>
      have hLt : idx < m0.functions.size :=
        (Array.findIdx?_eq_some_iff_getElem.mp hIdx).1
      simp only [hIdx] at ok
      cases hRes : singletonResult? m0.functions[idx]!.results with
      | none => simp [hRes] at ok
      | some kind =>
        simp only [hRes] at ok
        split at ok
        · have hNew : ∀ out',
              out' = { m0 with
                functions := (m0.functions.set! idx
                  { m0.functions[idx]! with locals := #[], body := CachedExport.loadBody x slot kind (freshEvaluator m0 x) }).push
                  { m0.functions[idx]! with name := freshEvaluator m0 x } } →
              ∀ f ∈ out'.functions, HasNonBlockNonCall f.body := by
            rintro _ rfl f hf
            rcases Array.mem_push.mp hf with hSet | rfl
            · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hSet
              have hi' : i < m0.functions.size := by simpa using hi
              have hSetEq : ∀ (v : FwFunction) (h : i < (m0.functions.set! idx v).size),
                  (m0.functions.set! idx v)[i]'h = if idx = i then v else m0.functions[i]'hi' :=
                fun v h => by
                  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_left hLt,
                    Array.getElem_set]
              rw [hSetEq]
              by_cases hEq : idx = i
              · simp only [hEq, ↓reduceIte]
                exact ⟨.ret, by simp [CachedExport.loadBody], trivial⟩
              · simp only [hEq, ↓reduceIte]
                exact h0 _ (Array.getElem_mem hi')
            · dsimp only
              rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left hLt]
              exact h0 _ (Array.getElem_mem hLt)
          split at ok
          · split at ok
            · cases ok; exact h0
            · cases ok; exact hNew _ rfl
          · cases ok; exact hNew _ rfl
        · exact (Post.throw (P := fun _ => False) out ok).elim

private theorem front_hasNonBlockNonCall {policy : ResidentLinker.Policy} {p s : FwModule}
    (hP : ∀ f ∈ p.functions, HasNonBlockNonCall f.body)
    (front : Linker.Front policy p s) :
    ∀ f ∈ s.functions, HasNonBlockNonCall f.body := by
  obtain ⟨routed, hRoute, hTails, _⟩ := front
  have hRouted : ∀ f ∈ routed.functions, HasNonBlockNonCall f.body := by
    cases hExp : policy.publicExports with
    | none => simp only [hExp] at hRoute; subst hRoute; exact hP
    | some exps =>
      simp only [hExp] at hRoute
      have hFold : ∀ (xs : List Name) (m0 m1 : FwModule),
          (∀ f ∈ m0.functions, HasNonBlockNonCall f.body) →
          xs.foldlM routeOne m0 = .ok m1 →
          ∀ f ∈ m1.functions, HasNonBlockNonCall f.body := by
        intro xs
        induction xs with
        | nil => intro m0 m1 h0 h; cases h; exact h0
        | cons x xs ih =>
          intro m0 m1 h0 h
          rw [List.foldlM_cons] at h
          obtain ⟨mid, h1, h2⟩ := bind_ok h
          exact ih mid m1 (routeOne_hasNonBlockNonCall h0 h1) h2
      have hRList : exps.toList.foldlM routeOne p = .ok routed := by
        simpa [CachedExport.route, Array.foldlM_toList] using hRoute
      exact hFold exps.toList p routed hP hRList
  have hTyped : ∀ f ∈ (Linker.typed policy routed).functions,
      HasNonBlockNonCall f.body := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    rw [(FirTalos.Linker.refineLocals_keeps _ g).body, FirTalos.Linker.subst_keep]
    exact hRouted g hg
  have hSpec : ∀ f ∈ (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)
      else Linker.typed policy routed).functions,
      HasNonBlockNonCall f.body := by
    split
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
      exact specializeCheckedDec_hasNonBlockNonCall _ g.body (hTyped g hg)
    · exact hTyped
  rcases ResidentLinker.sourceTailCalls_ok hTails with rfl | rfl
  · exact hSpec
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    exact tailCall_rewriteFunction_hasNonBlockNonCall (hSpec g hg)

private theorem lowerWithTailCalls_hasNonBlockNonCall {program : ImpureProgram}
    {m : FwModule} (ok : lowerWithTailCalls program = .ok m) :
    ∀ f ∈ m.functions, HasNonBlockNonCall f.body := by
  unfold lowerWithTailCalls at ok
  obtain ⟨lowered, hL', ok⟩ := bind_ok ok
  have hL : Fir.Wasm.lower program = .ok lowered := mapError_ok hL'
  obtain ⟨tcRes, hTC, ok⟩ := bind_ok ok
  have hArtEq : tcRes.module = m := Except.ok.inj ok
  rw [← hArtEq]
  have hLowNB := lower_hasNonBlockNonCall hL
  have hFoldNB : ∀ (xs : List FwFunction) (acc : Array FwFunction × Nat),
      (∀ f ∈ acc.1, HasNonBlockNonCall f.body) →
      (∀ f ∈ xs, HasNonBlockNonCall f.body) →
      ∀ f ∈ (xs.foldl (fun (x : Array FwFunction × Nat) function =>
        let (rewritten, count) := TailCall.rewriteFunction function
        (x.1.push rewritten, x.2 + count)) acc).1,
        HasNonBlockNonCall f.body := by
    intro xs
    induction xs with
    | nil => intro acc hA _; exact hA
    | cons hd tl ih =>
      intro acc hA hXs
      refine ih _ (fun f hf => ?_) (fun f hf => hXs f (List.mem_cons_of_mem _ hf))
      rcases Array.mem_push.mp hf with hOld | rfl
      · exact hA f hOld
      · exact tailCall_rewriteFunction_hasNonBlockNonCall (hXs hd (List.mem_cons_self ..))
  have hP : Post (fun r : TailCall.Result => ∀ f ∈ r.module.functions, HasNonBlockNonCall f.body)
      (TailCall.eliminateDirectSelfCalls lowered true) := by
    unfold TailCall.eliminateDirectSelfCalls
    post
    all_goals
      rw [← Array.foldl_toList]
      exact hFoldNB lowered.functions.toList (#[], 0)
        (fun _ hm => by simp at hm) (fun f hf => hLowNB f (Array.mem_toList_iff.mp hf))
  exact hP tcRes hTC

theorem start_hasNonBlockNonCall {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {p s : FwModule} {d : ResidentPanicReport.Descriptor}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (prepare art.source) = .ok (p, d))
    (front : Linker.Front (Linker.artifactFrontPolicy art entries) p s) :
    ∀ f ∈ s.functions, HasNonBlockNonCall f.body := by
  have hSrc : ∀ f ∈ art.source.functions, HasNonBlockNonCall f.body :=
    lowerWithTailCalls_hasNonBlockNonCall (compileBinaryArtifact_source compiled)
  have hPrep : ∀ f ∈ (prepare art.source).functions, HasNonBlockNonCall f.body := by
    intro f hf
    rw [FirTalos.Renaming.prepare_eq] at hf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    exact binaryNames_instructions_hasNonBlockNonCall _ g.body (hSrc g hg)
  have hP : ∀ f ∈ p.functions, HasNonBlockNonCall f.body :=
    installFunctions_hasNonBlockNonCall hPrep install
  exact front_hasNonBlockNonCall hP front

/-! ## Section 3: Per-Step Preservation of `HasExtImport` and `NoCell` -/

/-- The 15 steps of `ResidentLinker.commonSteps` strictly preceding `.scalarBoxesAvailable`. -/
def PreScalarBoxStep (s : ResidentLinker.Step) : Prop :=
  s ∈ ([.getTag, .isShared, .getObjTagNatAvailable, .readProjections, .allocator,
        .closureProjections, .closureMatches, .constructors, .immediateNaturals,
        .partialApplications, .setters, .increments, .releases, .tagSetters,
        .cacheSets] : List ResidentLinker.Step)

theorem preScalarBoxStep_keeps_import {target : Name}
    (hNeTag : target ≠ ResidentRuntime.getObjTagNatDeclaration)
    {s : ResidentLinker.Step}
    (hPre : PreScalarBoxStep s) {m out : FwModule}
    (h : HasExtImport target m) (ok : applyStep false s m = .ok out) :
    HasExtImport target out := by
  simp only [PreScalarBoxStep, List.mem_cons, List.not_mem_nil, or_false] at hPre
  rcases hPre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold applyStep at ok; dsimp only at ok; exact runtimeOpWithRewrites_keeps_import h (transform_ok ok)
  · unfold applyStep at ok; dsimp only at ok; exact runtimeOp_keeps_import h (transform_ok ok)
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentRuntime.internalizeGetObjTagNat m false) := by
      unfold ResidentRuntime.internalizeGetObjTagNat validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      post
      · exact h
      · exact hasExtImport_of_decl_filter h fun imp hKey => by
          simp [Fir.Wasm.Import.declaration?, hKey, hNeTag]
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentRuntime.internalizeReadProjections m false) := by
      unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.pureBind ?_
        | refine Post.runtimeOpsUnchecked_of h rfl fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentAllocator.install m false) := by
      unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]; post; all_goals exact h
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hG : ∀ (b : Bool) (g), (if b then installClosureApplicationGlobals m else (m, g)).1.imports = m.imports :=
      fun b _ => by cases b <;> rfl
    have hP : Post (HasExtImport target) (ResidentRuntime.internalizeClosureProjections m false) := by
      unfold ResidentRuntime.internalizeClosureProjections validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.pureBind ?_
        | refine Post.runtimeOpsUnchecked_of h (hG _ _) fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentRuntime.internalizeClosureMatches m false) := by
      unfold ResidentRuntime.internalizeClosureMatches validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.pureBind ?_
        | refine Post.runtimeOpsUnchecked_of h rfl fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      · exact h
      · exact h1
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentConstructor.internalizeConstructors m false) := by
      unfold ResidentConstructor.internalizeConstructors; simp only [Bool.false_eq_true, ite_false]; post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentLiteral.internalizeImmediateNaturals m false) := by
      unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching
      simp only [Bool.false_eq_true, ite_false]; post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentClosureAllocation.internalizePartialApplications m false) := by
      unfold ResidentClosureAllocation.internalizePartialApplications; simp only [Bool.false_eq_true, ite_false]; post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentMutation.internalizeSetters m false) := by
      unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.mutBindings h fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentReferenceCount.internalizeIncrements m false) := by
      unfold ResidentReferenceCount.internalizeIncrements; simp only [Bool.false_eq_true, ite_false]; post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hSpec : HasExtImport target (ResidentRelease.specializeCheckedDecrements m) :=
      hasExtImport_of_runtime_filter h _
    have hP : Post (HasExtImport target) (ResidentRelease.internalizeReleases m false) := by
      unfold ResidentRelease.internalizeReleases; simp only [Bool.false_eq_true, ite_false]; post
      exact hasExtImport_of_runtime_filter hSpec _
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentMutation.internalizeTagSetters m false) := by
      unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.mutBindings h fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport target) (ResidentCache.internalizeCacheSets m false) := by
      unfold ResidentCache.internalizeCacheSets; simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.pureBind ?_
        | refine Post.cacheRewind_of h rfl fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_ | split
      all_goals first | exact h | exact h1 | exact hasExtImport_of_runtime_filter h _
    exact hP out ok'

private theorem runtimeUnchecked_preserves_noCell {target : Name} {op : RuntimeOp} {nm : Name}
    {fn : FwFunction} {m out : FwModule}
    (hNm : nm ≠ target) (hFn : SafeFn target fn)
    (h : NoCell target m) (ok : internalizeOperationUnchecked op nm fn m = .ok out) :
    NoCell target out := by
  have hMapSafe : ∀ g ∈ m.functions.map (rewriteRuntimeFunction op nm), SafeFn target g := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
    exact safeFn_of_mapCalls_id_helper (fun _ k heq => by
      split at heq
      · injection heq with hEq; exact hEq ▸ hNm
      · cases heq) (h.2 f hf)
  unfold internalizeOperationUnchecked at ok
  have hP : Post (NoCell target) ((do
      unless m.runtimeOperations.contains op do throw (ResidentRuntime.LinkError.missingOperation nm)
      if m.imports.any (·.declaration? == some nm) then throw (ResidentRuntime.LinkError.reservedDeclaration nm)
      let memory ← match m.memory with
        | none => pure ResidentRuntime.residentMemory
        | some memory =>
            unless memory == ResidentRuntime.residentMemory do throw ResidentRuntime.LinkError.incompatibleMemory
            pure memory
      let functions := m.functions.map (rewriteRuntimeFunction op nm)
      let functions ← match functions.find? (·.name == nm) with
        | none => pure (functions.push fn)
        | some existing =>
            unless existing == fn do throw (ResidentRuntime.LinkError.reservedDeclaration nm)
            pure functions
      let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
      let externalImports := m.imports.filter (·.operation?.isNone)
      let imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports
      return {
        m with
        imports
        functions
        exports := Fir.Wasm.addUnique m.exports nm
        runtimeOperations
        memory := some memory }) : Except ResidentRuntime.LinkError FwModule) := by
    cases hMem : m.memory <;> dsimp only
    all_goals
      refine Post.ite (fun _ => ?_) (fun _ => Post.throwBind)
      refine Post.ite (fun _ => Post.throwBind) (fun _ => ?_)
      first
      | refine Post.pureBind ?_
      | (refine Post.ite (fun _ => ?_) (fun _ => Post.throwBind); refine Post.pureBind ?_)
      cases (m.functions.map (rewriteRuntimeFunction op nm)).find? (·.name == nm)
      · refine Post.pureBind (Post.pure ⟨noExtImport_of_runtime_filter h.1 _, fun g hg => ?_⟩)
        rcases Array.mem_push.mp hg with hOld | rfl
        · exact hMapSafe g hOld
        · exact hFn
      · refine Post.ite (fun _ => Post.pureBind (Post.pure ⟨noExtImport_of_runtime_filter h.1 _, hMapSafe⟩))
          (fun _ => Post.throwBind)
  exact hP out ok

private theorem runtimeOpsUnchecked_preserves_noCell {target : Name} {bs : Array RuntimeBinding}
    {m out : FwModule}
    (hBs : ∀ b ∈ bs, RuntimeBinding.name b ≠ target ∧ SafeFn target (RuntimeBinding.function b))
    (h : NoCell target m) (ok : internalizeOperationsUnchecked bs m = .ok out) :
    NoCell target out := by
  have hNamesNe : ∀ op nm,
      (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
        fun names binding => names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding)).get? op = some nm →
      nm ≠ target := by
    rw [← Array.foldl_toList]
    have hFold : ∀ (xs : List RuntimeBinding) (acc : Std.HashMap RuntimeOp Name),
        (∀ op nm, acc.get? op = some nm → nm ≠ target) →
        (∀ b ∈ xs, RuntimeBinding.name b ≠ target) →
        ∀ op nm, (xs.foldl (fun names b => names.insert (RuntimeBinding.operation b) (RuntimeBinding.name b)) acc).get? op = some nm →
          nm ≠ target := by
      intro xs
      induction xs with
      | nil => intro acc hAcc _ op nm hG; exact hAcc op nm hG
      | cons b xs ih =>
        intro acc hAcc hX
        refine ih _ (fun op nm hG => ?_) (fun b' hb' => hX b' (List.mem_cons_of_mem _ hb'))
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
        split at hG
        · injection hG with hEq; subst hEq; exact hX b (List.mem_cons_self ..)
        · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc op nm hG
    exact hFold bs.toList _ (fun _ _ hG => by simp at hG)
      (fun b hb => (hBs b (Array.mem_toList_iff.mp hb)).1)
  have hMapSafe : ∀ g ∈ m.functions.map (fun function =>
      { function with
        body := function.body.map (rewriteRuntimeInstructionBatch
          (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
            fun names binding => names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding))) }),
      SafeFn target g := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
    exact safeFn_of_mapCalls_id_helper hNamesNe (h.2 f hf)
  have hForSafe : ∀ (acc : Array FwFunction × Std.HashMap Name FwFunction × Array FwFunction)
      (st : Array FwFunction × Std.HashMap Name FwFunction × Array FwFunction),
      (∀ g ∈ acc.1, SafeFn target g) →
      forIn (m := Except ResidentRuntime.LinkError) bs acc (fun binding r =>
        match r.2.1.get? (RuntimeBinding.name binding) with
        | none => pure (ForInStep.yield (r.1.push (RuntimeBinding.function binding),
            r.2.1.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding),
            r.2.2.push (RuntimeBinding.function binding)))
        | some existing => do
            unless existing == RuntimeBinding.function binding do
              throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name binding))
            pure (ForInStep.yield r)) = .ok st →
      ∀ g ∈ st.1, SafeFn target g := by
    intro acc st hAcc hFor
    refine FirTalos.Linker.forIn_inv
      (Inv := fun (s : Array FwFunction × Std.HashMap Name FwFunction × Array FwFunction) =>
        ∀ g ∈ s.1, SafeFn target g)
      (fun binding r =>
        match r.2.1.get? (RuntimeBinding.name binding) with
        | none => pure (ForInStep.yield (r.1.push (RuntimeBinding.function binding),
            r.2.1.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding),
            r.2.2.push (RuntimeBinding.function binding)))
        | some existing => do
            unless existing == RuntimeBinding.function binding do
              throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name binding))
            pure (ForInStep.yield r))
      bs.toList acc st (fun b hb s r hr hs => by
        cases hG : s.2.1.get? (RuntimeBinding.name b) with
        | none =>
          simp only [hG, pure, Except.pure, Except.ok.injEq] at hr
          subst hr
          refine ⟨_, rfl, fun g hg => ?_⟩
          rcases Array.mem_push.mp hg with hOld | rfl
          · exact hs g hOld
          · exact (hBs b (Array.mem_toList_iff.mp hb)).2
        | some ex =>
          simp only [hG, Bind.bind, Except.bind] at hr
          split at hr
          · simp only [pure, Except.pure, Except.ok.injEq] at hr
            subst hr; exact ⟨_, rfl, hs⟩
          · have hErr : (throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name b)) :
                Except ResidentRuntime.LinkError PUnit) =
                .error (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name b)) := rfl
            rw [hErr] at hr; cases hr)
      (by simpa [Array.forIn_toList] using hFor) hAcc
  unfold internalizeOperationsUnchecked at ok
  split at ok
  · cases ok; exact h
  · obtain ⟨_, _, ok⟩ := bind_ok ok
    cases hMem : m.memory with
    | none =>
      simp only [hMem] at ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      obtain ⟨st, hFor, ok⟩ := bind_ok ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      cases ok
      exact ⟨noExtImport_of_runtime_filter h.1 _, hForSafe _ st hMapSafe hFor⟩
    | some mem =>
      simp only [hMem] at ok
      split at ok
      · obtain ⟨_, _, ok⟩ := bind_ok ok
        obtain ⟨st, hFor, ok⟩ := bind_ok ok
        obtain ⟨_, _, ok⟩ := bind_ok ok
        cases ok
        exact ⟨noExtImport_of_runtime_filter h.1 _, hForSafe _ st hMapSafe hFor⟩
      · exact (Post.throw (P := fun _ => False) out ok).elim

private theorem mutBindings_preserves_noCell {target : Name} {bs : Array Binding} {m out : FwModule}
    (hBs : ∀ b ∈ bs, Binding.name b ≠ target ∧ SafeFn target (Binding.function b))
    (h : NoCell target m) (ok : internalizeBindings bs m = .ok out) :
    NoCell target out := by
  have hNamesNe : ∀ op nm,
      (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
        fun names b => names.insert (Binding.operation b) (Binding.name b)).get? op = some nm →
      nm ≠ target := by
    rw [← Array.foldl_toList]
    have hFold : ∀ (xs : List Binding) (acc : Std.HashMap RuntimeOp Name),
        (∀ op nm, acc.get? op = some nm → nm ≠ target) →
        (∀ b ∈ xs, Binding.name b ≠ target) →
        ∀ op nm, (xs.foldl (fun names b => names.insert (Binding.operation b) (Binding.name b)) acc).get? op = some nm →
          nm ≠ target := by
      intro xs
      induction xs with
      | nil => intro acc hAcc _ op nm hG; exact hAcc op nm hG
      | cons b xs ih =>
        intro acc hAcc hX
        refine ih _ (fun op nm hG => ?_) (fun b' hb' => hX b' (List.mem_cons_of_mem _ hb'))
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
        split at hG
        · injection hG with hEq; subst hEq; exact hX b (List.mem_cons_self ..)
        · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc op nm hG
    exact hFold bs.toList _ (fun _ _ hG => by simp at hG)
      (fun b hb => (hBs b (Array.mem_toList_iff.mp hb)).1)
  have hMapSafe : ∀ g ∈ m.functions.map (fun function =>
      { function with
        body := function.body.map (Instruction.mapCalls id
          (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
            fun names b => names.insert (Binding.operation b) (Binding.name b)).get?) }),
      SafeFn target g := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
    exact safeFn_of_mapCalls_id_helper hNamesNe (h.2 f hf)
  have hForSafe : ∀ (acc st : Array FwFunction),
      (∀ g ∈ acc, SafeFn target g) →
      forIn (m := Except ResidentMutation.LinkError) bs acc (fun b fns => do
        if fns.any (·.name == Binding.name b) then
          throw (ResidentMutation.LinkError.reservedDeclaration (Binding.name b))
        pure (ForInStep.yield (fns.push (Binding.function b)))) = .ok st →
      ∀ g ∈ st, SafeFn target g := by
    intro acc st hAcc hFor
    refine FirTalos.Linker.forIn_inv (Inv := fun s : Array FwFunction => ∀ g ∈ s, SafeFn target g)
      (fun b fns => do
        if fns.any (·.name == Binding.name b) then
          throw (ResidentMutation.LinkError.reservedDeclaration (Binding.name b))
        pure (ForInStep.yield (fns.push (Binding.function b))))
      bs.toList acc st (fun b hb s r hr hs => by
        dsimp only at hr
        split at hr
        · exact (Post.throwBind (P := fun _ => False) r hr).elim
        · simp only [pure, Except.pure, Except.ok.injEq] at hr
          subst hr
          refine ⟨_, rfl, fun g hg => ?_⟩
          rcases Array.mem_push.mp hg with hOld | rfl
          · exact hs g hOld
          · exact (hBs b (Array.mem_toList_iff.mp hb)).2)
      (by simpa [Array.forIn_toList] using hFor) hAcc
  unfold internalizeBindings at ok
  obtain ⟨st, hFor, ok⟩ := bind_ok ok
  cases ok
  exact ⟨noExtImport_of_runtime_filter h.1 _, hForSafe _ st hMapSafe hFor⟩

theorem arrayMapM_forall {α β ε : Type} {f : α → Except ε β} {P : β → Prop}
    {xs : Array α} {ys : Array β}
    (hEach : ∀ x ∈ xs, ∀ y, f x = .ok y → P y)
    (ok : xs.mapM f = .ok ys) : ∀ y ∈ ys, P y := by
  have hL : xs.toList.mapM f = .ok ys.toList := by
    rw [Array.mapM_eq_mapM_toList] at ok
    cases hM : xs.toList.mapM f with
    | error _ => rw [hM] at ok; simp [Functor.map, Except.map] at ok
    | ok zs =>
      rw [hM] at ok
      simp only [Functor.map, Except.map, Except.ok.injEq] at ok
      subst ok; rfl
  have hAux : ∀ (as : List α) (bs : List β), (∀ a ∈ as, ∀ b, f a = .ok b → P b) →
      as.mapM f = .ok bs → ∀ b ∈ bs, P b := by
    intro as
    induction as with
    | nil => intro bs _ h; cases h; intro _ hm; cases hm
    | cons a as ih =>
      intro bs hE h
      rw [List.mapM_cons] at h
      obtain ⟨b0, h1, h⟩ := bind_ok h
      obtain ⟨rest, h2, h⟩ := bind_ok h
      cases h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hE a (List.mem_cons_self ..) y h1
      · exact ih rest (fun x hx => hE x (List.mem_cons_of_mem _ hx)) h2 y hy'
  exact fun y hy => hAux _ _ (fun x hx => hEach x (Array.mem_toList_iff.mp hx)) hL y
    (Array.mem_toList_iff.mpr hy)

private theorem listMapM_forall {α β ε : Type} {f : α → Except ε β} {P : β → Prop}
    {xs : List α} {ys : List β}
    (hEach : ∀ x ∈ xs, ∀ y, f x = .ok y → P y)
    (ok : xs.mapM f = .ok ys) : ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil => cases ok; intro _ hm; cases hm
  | cons a as ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b0, h1, ok⟩ := bind_ok ok
    obtain ⟨rest, h2, ok⟩ := bind_ok ok
    cases ok
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hEach a (List.mem_cons_self ..) y h1
    · exact ih (fun x hx => hEach x (List.mem_cons_of_mem _ hx)) h2 y hy'

private theorem callSiteRewrite_preserves_hasNonBlockNonCall (rws : Array ResidentCallSite.Rewrite)
    (ins : List Ins) (h : HasNonBlockNonCall ins) :
    HasNonBlockNonCall (rewriteInstructions rws ins) := by
  obtain ⟨k, hk, htc⟩ := h
  induction ins with
  | nil => cases hk
  | cons hd tl iht =>
    rw [rewriteInstructions, List.flatMap_cons]
    rcases List.mem_cons.mp hk with rfl | hktl
    · cases k with
      | ret => exact ⟨.ret, by simp [rewriteInstruction], trivial⟩
      | unreachable => exact ⟨.unreachable, by simp [rewriteInstruction], trivial⟩
      | br l => exact ⟨.br l, by simp [rewriteInstruction], trivial⟩
      | localSet v => exact ⟨.localSet v, by simp [rewriteInstruction], trivial⟩
      | loop l b =>
        exact ⟨.loop l (rewriteInstructions rws b), by simp [rewriteInstruction], trivial⟩
      | ifElse a b =>
        exact ⟨.ifElse (rewriteInstructions rws a) (rewriteInstructions rws b),
          by simp [rewriteInstruction], trivial⟩
      | _ => exact htc.elim
    · obtain ⟨x, hx, hxb⟩ := iht hktl
      rw [rewriteInstructions] at hx
      exact ⟨x, List.mem_append_right _ hx, hxb⟩

mutual
private theorem callSiteRewrite_preserves_calls {target : Name} (rws : Array ResidentCallSite.Rewrite)
    (hRws : ∀ r ∈ rws, Calls (· ≠ target) r.body (fun _ => True)) :
    ∀ (ins : List Ins), Calls (· ≠ target) ins (fun _ => True) →
      Calls (· ≠ target) (rewriteInstructions rws ins) (fun _ => True)
  | [], _ => by simp [rewriteInstructions, Calls]
  | i :: is, hc => by
    rw [Calls] at hc
    rw [rewriteInstructions, List.flatMap_cons, calls_append_iff, ← rewriteInstructions]
    exact ⟨callSiteRewriteOne_preserves_calls rws hRws i hc.1,
      callSiteRewrite_preserves_calls rws hRws is hc.2⟩
termination_by ins => sizeOf ins

private theorem callSiteRewriteOne_preserves_calls {target : Name} (rws : Array ResidentCallSite.Rewrite)
    (hRws : ∀ r ∈ rws, Calls (· ≠ target) r.body (fun _ => True)) :
    ∀ (i : Ins), CallsOne (· ≠ target) i (fun _ => True) →
      Calls (· ≠ target) (rewriteInstruction rws i) (fun _ => True)
  | i, hc => by
    cases i with
    | call t =>
      simp only [rewriteInstruction]
      cases hF : rws.find? (·.target == t) with
      | none =>
        simp only [Calls, and_true]
        exact hc
      | some r =>
        exact hRws r (Array.mem_of_find?_eq_some hF)
    | block l b =>
      rw [CallsOne] at hc
      simp only [rewriteInstruction, Calls, CallsOne, and_true]
      exact callSiteRewrite_preserves_calls rws hRws b hc
    | loop l b =>
      rw [CallsOne] at hc
      simp only [rewriteInstruction, Calls, CallsOne, and_true]
      exact callSiteRewrite_preserves_calls rws hRws b hc
    | ifElse a b =>
      rw [CallsOne] at hc
      simp only [rewriteInstruction, Calls, CallsOne, and_true]
      exact ⟨callSiteRewrite_preserves_calls rws hRws a hc.1,
        callSiteRewrite_preserves_calls rws hRws b hc.2⟩
    | _ => simp [rewriteInstruction, Calls, CallsOne]
termination_by i => sizeOf i
end

private theorem specDec_preserves_calls {target : Name} (locals : Fir.Wasm.LocalKinds) :
    ∀ (ins : List Ins), Calls (· ≠ target) ins (fun _ => True) →
      Calls (· ≠ target) (specializeCheckedDecrementInstructions locals ins) (fun _ => True)
  | [], _ => by simp [specializeCheckedDecrementInstructions, Calls]
  | i :: rest, hc => by
    unfold specializeCheckedDecrementInstructions
    split
    · rename_i hNil; cases hNil
    · rename_i v a of_ rest' hEq
      rw [hEq, Calls] at hc
      have hRest' := hc.2
      rw [Calls] at hRest'
      have hSz : sizeOf rest' < sizeOf (i :: rest) := by rw [hEq]; simp_wf; omega
      split
      · exact specDec_preserves_calls locals rest' hRest'.2
      · simp only [Calls, CallsOne, true_and]
        exact specDec_preserves_calls locals rest' hRest'.2
    · rename_i hd tl _ hEq
      injection hEq with hHd hTl; subst hHd; subst hTl
      rw [Calls] at hc
      simp only [Calls]
      refine ⟨?_, specDec_preserves_calls locals rest hc.2⟩
      cases i with
      | block l b =>
        rw [CallsOne] at hc ⊢
        exact specDec_preserves_calls locals b hc.1
      | loop l b =>
        rw [CallsOne] at hc ⊢
        exact specDec_preserves_calls locals b hc.1
      | ifElse a b =>
        rw [CallsOne] at hc ⊢
        exact ⟨specDec_preserves_calls locals a hc.1.1, specDec_preserves_calls locals b hc.1.2⟩
      | _ => exact hc.1
termination_by ins => sizeOf ins

private theorem closureAllocRewrite_preserves_hasNonBlockNonCall
    (rws : Std.HashMap RuntimeOp ResidentClosureAllocation.RewriteBinding)
    (ins : List Ins) (h : HasNonBlockNonCall ins) :
    HasNonBlockNonCall (ResidentClosureAllocation.rewriteInstructions rws ins) := by
  obtain ⟨k, hk, htc⟩ := h
  induction ins with
  | nil => cases hk
  | cons hd tl iht =>
    rw [ResidentClosureAllocation.rewriteInstructions, List.flatMap_cons]
    rcases List.mem_cons.mp hk with rfl | hktl
    · cases k with
      | ret => exact ⟨.ret, by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | unreachable => exact ⟨.unreachable, by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | br l => exact ⟨.br l, by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | localSet v => exact ⟨.localSet v, by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | loop l b =>
        exact ⟨.loop l (ResidentClosureAllocation.rewriteInstructions rws b),
          by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | ifElse a b =>
        exact ⟨.ifElse (ResidentClosureAllocation.rewriteInstructions rws a)
          (ResidentClosureAllocation.rewriteInstructions rws b),
          by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | _ => exact htc.elim
    · obtain ⟨x, hx, hxb⟩ := iht hktl
      rw [ResidentClosureAllocation.rewriteInstructions] at hx
      exact ⟨x, List.mem_append_right _ hx, hxb⟩

mutual
private theorem closureAllocRewrite_preserves_calls {target : Name}
    (rws : Std.HashMap RuntimeOp ResidentClosureAllocation.RewriteBinding)
    (hRws : ∀ op b, rws.get? op = some b → ResidentClosureAllocation.RewriteBinding.name b ≠ target) :
    ∀ (ins : List Ins), Calls (· ≠ target) ins (fun _ => True) →
      Calls (· ≠ target) (ResidentClosureAllocation.rewriteInstructions rws ins) (fun _ => True)
  | [], _ => by simp [ResidentClosureAllocation.rewriteInstructions, Calls]
  | i :: is, hc => by
    rw [Calls] at hc
    rw [ResidentClosureAllocation.rewriteInstructions, List.flatMap_cons, calls_append_iff,
      ← ResidentClosureAllocation.rewriteInstructions]
    exact ⟨closureAllocRewriteOne_preserves_calls rws hRws i hc.1,
      closureAllocRewrite_preserves_calls rws hRws is hc.2⟩
termination_by ins => sizeOf ins

private theorem closureAllocRewriteOne_preserves_calls {target : Name}
    (rws : Std.HashMap RuntimeOp ResidentClosureAllocation.RewriteBinding)
    (hRws : ∀ op b, rws.get? op = some b → ResidentClosureAllocation.RewriteBinding.name b ≠ target) :
    ∀ (i : Ins), CallsOne (· ≠ target) i (fun _ => True) →
      Calls (· ≠ target) (ResidentClosureAllocation.rewriteInstruction rws i) (fun _ => True)
  | i, hc => by
    cases i with
    | call t =>
      cases t with
      | declaration n =>
        rw [CallsOne] at hc
        simp only [ResidentClosureAllocation.rewriteInstruction, Calls, CallsOne, and_true]
        exact hc
      | runtime op =>
        simp only [ResidentClosureAllocation.rewriteInstruction]
        cases hG : rws.get? op with
        | none => simp [Calls, CallsOne]
        | some b =>
          simp only [Calls, CallsOne, true_and, and_true]
          exact hRws op b hG
    | block l b =>
      rw [CallsOne] at hc
      simp only [ResidentClosureAllocation.rewriteInstruction, Calls, CallsOne, and_true]
      exact closureAllocRewrite_preserves_calls rws hRws b hc
    | loop l b =>
      rw [CallsOne] at hc
      simp only [ResidentClosureAllocation.rewriteInstruction, Calls, CallsOne, and_true]
      exact closureAllocRewrite_preserves_calls rws hRws b hc
    | ifElse a b =>
      rw [CallsOne] at hc
      simp only [ResidentClosureAllocation.rewriteInstruction, Calls, CallsOne, and_true]
      exact ⟨closureAllocRewrite_preserves_calls rws hRws a hc.1,
        closureAllocRewrite_preserves_calls rws hRws b hc.2⟩
    | _ => simp [ResidentClosureAllocation.rewriteInstruction, Calls, CallsOne]
termination_by i => sizeOf i
end

private theorem foldlM_names_ne {target : Name} {α : Type} {opOf : α → RuntimeOp} {nameOf : α → Name}
    (xs : Array α) (hNe : ∀ b ∈ xs, nameOf b ≠ target) :
    ∀ op nm, (xs.foldl (init := Std.HashMap.emptyWithCapacity xs.size)
      fun names b => names.insert (opOf b) (nameOf b)).get? op = some nm →
      nm ≠ target := by
  rw [← Array.foldl_toList]
  have hFold : ∀ (l : List α) (acc : Std.HashMap RuntimeOp Name),
      (∀ op nm, acc.get? op = some nm → nm ≠ target) →
      (∀ b ∈ l, nameOf b ≠ target) →
      ∀ op nm, (l.foldl (fun names b => names.insert (opOf b) (nameOf b)) acc).get? op = some nm →
        nm ≠ target := by
    intro l
    induction l with
    | nil => intro acc hAcc _ op nm hG; exact hAcc op nm hG
    | cons b bs ih =>
      intro acc hAcc hX
      refine ih _ (fun op nm hG => ?_) (fun b' hb' => hX b' (List.mem_cons_of_mem _ hb'))
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
      split at hG
      · injection hG with hEq; subst hEq; exact hX b (List.mem_cons_self ..)
      · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc op nm hG
  exact hFold xs.toList _ (fun _ _ hG => by simp at hG)
    (fun b hb => hNe b (Array.mem_toList_iff.mp hb))

theorem list_foldlM_push_safe {target : Name} {α ε : Type}
    {step : Array FwFunction → α → Except ε (Array FwFunction)}
    (xs : Array α) (init out : Array FwFunction)
    (hStep : ∀ acc b, b ∈ xs → ∀ mid, (∀ g ∈ acc, SafeFn target g) → step acc b = .ok mid →
      ∀ g ∈ mid, SafeFn target g)
    (hInit : ∀ g ∈ init, SafeFn target g)
    (ok : xs.foldlM step init = .ok out) :
    ∀ g ∈ out, SafeFn target g := by
  rw [← Array.foldlM_toList] at ok
  have hAux : ∀ (l : List α) (acc : Array FwFunction),
      (∀ b ∈ l, b ∈ xs) →
      (∀ g ∈ acc, SafeFn target g) → l.foldlM step acc = .ok out →
      ∀ g ∈ out, SafeFn target g := by
    intro l
    induction l with
    | nil => intro acc _ hA h; cases h; exact hA
    | cons b bs ih =>
      intro acc hMem hA h
      rw [List.foldlM_cons] at h
      obtain ⟨mid, h1, h2⟩ := bind_ok h
      exact ih mid (fun x hx => hMem x (List.mem_cons_of_mem _ hx))
        (hStep acc b (hMem b (List.mem_cons_self ..)) mid hA h1) h2
  exact hAux xs.toList init (fun b hb => Array.mem_toList_iff.mp hb) hInit ok

theorem callSiteRewriteModule_preserves_safe {target : Name} {rws : Array ResidentCallSite.Rewrite}
    {m : FwModule} {fns : Array FwFunction}
    (hRwsCalls : ∀ r ∈ rws, Calls (· ≠ target) r.body (fun _ => True))
    (hSafe : ∀ f ∈ m.functions, SafeFn target f)
    (hRw : ResidentCallSite.rewriteModuleFunctions rws m = .ok fns) :
    ∀ f ∈ fns, SafeFn target f := by
  unfold ResidentCallSite.rewriteModuleFunctions at hRw
  obtain ⟨_, _, hRw⟩ := bind_ok hRw
  refine arrayMapM_forall (fun f hf g hg => ?_) hRw
  unfold rewriteFunction at hg
  obtain ⟨f1, hRes, hg⟩ := bind_ok hg
  cases hg
  have hBodyEq : f1.body = f.body := by
    have hP : Post (fun g : FwFunction => g.body =
        (ResidentCallSite.refineFunctionLocals rws f).body)
        (ResidentCallSite.reserveLocals rws (ResidentCallSite.refineFunctionLocals rws f)) := by
      unfold ResidentCallSite.reserveLocals
      post
    exact (hP f1 hRes).trans ((FirTalos.Linker.refineLocals_keeps _ f).body.trans (FirTalos.Linker.subst_keep _))
  rcases hSafe f hf with hNB | hCalls
  · exact .inl (callSiteRewrite_preserves_hasNonBlockNonCall _ _ (hBodyEq ▸ hNB))
  · exact .inr (callSiteRewrite_preserves_calls _ hRwsCalls _ (hBodyEq ▸ hCalls))

theorem preScalarBoxStep_preserves_noCell {target : Name}
    (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target) {s : ResidentLinker.Step}
    (hPre : PreScalarBoxStep s) {m out : FwModule}
    (h : NoCell target m) (ok : applyStep false s m = .ok out) :
    NoCell target out := by
  simp only [PreScalarBoxStep, List.mem_cons, List.not_mem_nil, or_false] at hPre
  rcases hPre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `.getTag`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
      validateInput validateOutput at ok'
    simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure] at ok'
    obtain ⟨fns, hR, ok'⟩ := bind_ok ok'
    have hRwsCalls : ∀ r ∈ ResidentRuntime.callSiteRewrites,
        Calls (· ≠ target) r.body (fun _ => True) :=
      rws_calls_of_flat_bool hNotFlat (by decide +kernel)
    have hFns := callSiteRewriteModule_preserves_safe hRwsCalls h.2 (mapError_ok hR)
    let m1 : FwModule := {
      m with
      functions := fns
      runtimeOperations := Fir.Wasm.collectRuntimeOps fns }
    exact runtimeUnchecked_preserves_noCell (nm := ResidentRuntime.getTagName) (isSimple_ne hNotFlat _)
      (safeFn_of_ret (by simp [ResidentRuntime.getTagFunction]))
      (show NoCell target m1 from ⟨h.1, hFns⟩) ok'
  · -- `.isShared`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRuntime.internalizeIsShared internalizeOperation validateInput validateOutput at ok'
    simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure] at ok'
    exact runtimeUnchecked_preserves_noCell (nm := ResidentRuntime.isSharedName) (isSimple_ne hNotFlat _)
      (safeFn_of_ret (by simp [ResidentRuntime.isSharedFunction])) h ok'
  · -- `.getObjTagNatAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (NoCell target) (ResidentRuntime.internalizeGetObjTagNat m false) := by
      unfold ResidentRuntime.internalizeGetObjTagNat validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
           rcases Array.mem_push.mp hg with hOld | rfl
           · exact h.2 g hOld
           · exact safeFn_of_bool (by decide +kernel))
    exact hP out ok'
  · -- `.readProjections`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput at ok'
    simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure] at ok'
    obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
    have hBsSafe : ∀ b ∈ bs, RuntimeBinding.name b ≠ target ∧ SafeFn target (RuntimeBinding.function b) := by
      refine arrayMapM_forall (fun op _ b hb => ?_) hBs
      cases hNm : ResidentRuntime.readProjectionName? op with
      | none => simp [hNm] at hb
      | some nm =>
        simp only [hNm] at hb
        obtain ⟨fn, hFn, hb⟩ := bind_ok hb
        cases hb
        have hNmNe : nm ≠ target := by
          cases op with
          | objectProj idx res =>
            cases res <;> simp [ResidentRuntime.readProjectionName?] at hNm
            all_goals (obtain ⟨_, _, rfl⟩ := hNm; exact isSimple_ne hNotFlat _)
          | usizeProj idx =>
            simp [ResidentRuntime.readProjectionName?] at hNm
            subst hNm; exact isSimple_ne hNotFlat _
          | scalarProj w off res =>
            cases res <;> simp [ResidentRuntime.readProjectionName?] at hNm
            all_goals (obtain ⟨_, _, rfl⟩ := hNm; exact isSimple_ne hNotFlat _)
          | _ => simp [ResidentRuntime.readProjectionName?] at hNm
        have hFnSafe : SafeFn target fn := by
          have hWordSafe : ∀ n r o, SafeFn target (wordProjection n r o) := fun n r o =>
            safeFn_of_ret (by unfold wordProjection; exact List.mem_append_right _ (by simp))
          unfold readProjectionFunction at hFn
          cases hAcc : op.constructorAccess with
          | write _ | other => rw [hAcc] at hFn; cases hFn
          | read r =>
            rw [hAcc] at hFn
            cases r with
            | object idx res =>
              unfold objectProjectionFunction at hFn
              cases hNm' : ResidentRuntime.readProjectionName? (.objectProj idx res) with
              | none => simp [hNm'] at hFn
              | some nm' =>
                simp only [hNm'] at hFn
                obtain ⟨_, _, hFn⟩ := bind_ok hFn
                cases hFn; exact hWordSafe _ _ _
            | usize idx =>
              unfold usizeProjectionFunction at hFn
              cases hNm' : ResidentRuntime.readProjectionName? (.usizeProj idx) with
              | none => simp [hNm'] at hFn
              | some nm' =>
                simp only [hNm'] at hFn
                obtain ⟨_, _, hFn⟩ := bind_ok hFn
                cases hFn; exact hWordSafe _ _ _
            | scalar w off res =>
              unfold scalarProjectionFunction at hFn
              cases hNm' : ResidentRuntime.readProjectionName? (.scalarProj w off res) with
              | none => simp [hNm'] at hFn
              | some nm' =>
                simp only [hNm'] at hFn
                obtain ⟨_, _, hFn⟩ := bind_ok hFn
                cases hFn
                exact safeFn_of_ret (List.mem_append_right _ (by simp))
        exact ⟨hNmNe, hFnSafe⟩
    exact runtimeOpsUnchecked_preserves_noCell hBsSafe h ok'
  · -- `.allocator`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (NoCell target) (ResidentAllocator.install m false) := by
      unfold ResidentAllocator.install
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals
        refine ⟨h.1, fun g hg => ?_⟩
        rcases Array.mem_append.mp hg with hOld | hNew
        · exact h.2 g hOld
        · simp only [ResidentAllocator.functions, Array.mem_def, List.mem_cons,
            List.not_mem_nil, or_false] at hNew
          rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact safeFn_of_ret (by simp [ResidentAllocator.frontierFunction,
                ResidentAllocator.setFrontierFunction, ResidentAllocator.rewindFunction,
                ResidentAllocator.allocateFunction, ResidentAllocator.recycleFunction,
                ResidentAllocator.store8Function, ResidentAllocator.store16Function,
                ResidentAllocator.store32Function, ResidentAllocator.store64Function])
            | exact safeFn_of_unreach (by simp [ResidentAllocator.oomTrapFunction])
    exact hP out ok'
  · -- `.closureProjections`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRuntime.internalizeClosureProjections validateInput validateOutput at ok'
    simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure] at ok'
    obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
    have hPre0 : ∀ g, NoCell target (if m.runtimeOperations.any isClosureApplicationOperation
        then installClosureApplicationGlobals m else (m, g)).1 := fun _ => by
      split <;> exact h
    have hBsSafe : ∀ b ∈ bs, RuntimeBinding.name b ≠ target ∧ SafeFn target (RuntimeBinding.function b) := by
      refine arrayMapM_forall (fun op _ b hb => ?_) hBs
      cases hNm : ResidentRuntime.closureProjectionName? op with
      | none => simp [hNm] at hb
      | some nm =>
        simp only [hNm] at hb
        cases hCoord : ResidentRuntime.closureProjectionCoordinate? op with
        | none => simp [hCoord] at hb
        | some coord =>
          simp only [hCoord] at hb
          obtain ⟨fn, hFn, hb⟩ := bind_ok hb
          cases hb
          have hNmNe : nm ≠ target := by
            unfold ResidentRuntime.closureProjectionName? at hNm
            rw [hCoord] at hNm
            dsimp only [Bind.bind, Option.bind, pure] at hNm
            split at hNm
            · cases hNm
            · simp only [Option.some.injEq] at hNm
              subst hNm
              exact isSimple_ne hNotFlat _
          have hFnSafe : SafeFn target fn := by
            have hP : ∀ g r, Post (SafeFn target) (closureProjectionFunction g true coord.1 coord.2 r) := fun _ _ => by
              unfold closureProjectionFunction
              post
              all_goals exact safeFn_of_ret (by simp)
            exact hP _ _ fn hFn
          exact ⟨hNmNe, hFnSafe⟩
    exact runtimeOpsUnchecked_preserves_noCell hBsSafe (hPre0 _) ok'
  · -- `.closureMatches`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRuntime.internalizeClosureMatches validateInput validateOutput at ok'
    simp only [Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind] at ok'
    split at ok'
    · cases ok'; exact h
    · obtain ⟨globals, _, ok'⟩ := bind_ok ok'
      split at ok'
      · cases ok'
      · obtain ⟨appFn, hApp, ok'⟩ := bind_ok ok'
        have hAppSafe : SafeFn target appFn := by
          unfold takeClosureApplicationFunction at hApp
          obtain ⟨_, _, hApp⟩ := bind_ok hApp
          cases hApp; exact safeFn_of_ret (by simp)
        let m1 : FwModule := { m with
          functions := m.functions.push appFn
          runtimeOperations := Fir.Wasm.collectRuntimeOpsFrom m.runtimeOperations #[appFn] }
        have hM1 : NoCell target m1 := by
          refine ⟨h.1, fun g hg => ?_⟩
          rcases Array.mem_push.mp hg with hOld | rfl
          · exact h.2 g hOld
          · exact hAppSafe
        obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
        obtain ⟨res, hU, ok'⟩ := bind_ok ok'
        cases ok'
        have hBsSafe : ∀ b ∈ bs, RuntimeBinding.name b ≠ target ∧ SafeFn target (RuntimeBinding.function b) := by
          refine arrayMapM_forall (fun op _ b hb => ?_) hBs
          cases hNm : ResidentRuntime.closureMatchName? m.closureDispatch op with
          | none => simp [hNm] at hb; split at hb <;> cases hb
          | some nm =>
            simp only [hNm] at hb
            obtain ⟨fn, hFn, hb⟩ := bind_ok hb
            cases hb
            have hNmNe : nm ≠ target := by
              unfold ResidentRuntime.closureMatchName? at hNm
              simp only [Option.map_eq_some_iff] at hNm
              obtain ⟨_, _, rfl⟩ := hNm
              exact isSimple_ne hNotFlat _
            have hFnSafe : SafeFn target fn := by
              unfold closureMatchFunction at hFn
              cases hC : ResidentRuntime.closureMatchCoordinate? m.closureDispatch op with
              | none => simp [hC] at hFn; split at hFn <;> cases hFn
              | some coord =>
                simp only [hC] at hFn
                cases hN : ResidentRuntime.closureMatchName? m.closureDispatch op with
                | none => simp [hN] at hFn
                | some _ =>
                  simp only [hN] at hFn
                  obtain ⟨_, _, hFn⟩ := bind_ok hFn
                  obtain ⟨_, _, hFn⟩ := bind_ok hFn
                  obtain ⟨_, _, hFn⟩ := bind_ok hFn
                  cases hFn
                  exact safeFn_of_ret (by simp)
            exact ⟨hNmNe, hFnSafe⟩
        exact runtimeOpsUnchecked_preserves_noCell hBsSafe hM1 hU
  · -- `.constructors`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentConstructor.internalizeConstructors at ok'
    simp only [Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind] at ok'
    split at ok'
    · split at ok'
      · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
        obtain ⟨fns, hFns, ok'⟩ := bind_ok ok'
        cases ok'
        have hBsSafe : ∀ b ∈ bs, ResidentConstructor.Binding.name b ≠ target ∧
            SafeFn target (ResidentConstructor.Binding.function b) := by
          refine arrayMapM_forall (fun pair _ b hb => ?_) hBs
          split at hb
          · cases hb
          · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
            cases hb
            have hFnSafe : SafeFn target fn := by
              have hP : Post (SafeFn target) (ResidentConstructor.constructorFunction pair.2 pair.1) := by
                unfold ResidentConstructor.constructorFunction
                post
                all_goals exact safeFn_of_ret (by simp [ResidentConstructor.typedAddressResult])
              exact hP fn hFn
            exact ⟨isSimple_ne hNotFlat _, hFnSafe⟩
        have hNamesNe := foldlM_names_ne (opOf := ResidentConstructor.Binding.operation)
          (nameOf := ResidentConstructor.Binding.name) bs (fun b hb => (hBsSafe b hb).1)
        have hInitSafe : ∀ g ∈ m.functions.map (ResidentConstructor.rewriteFunction
            (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
              fun names binding => names.insert (ResidentConstructor.Binding.operation binding)
                (ResidentConstructor.Binding.name binding))),
            SafeFn target g := by
          intro g hg
          obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
          exact safeFn_of_mapCalls_id_helper hNamesNe (h.2 f hf)
        have hOutSafe : ∀ g ∈ fns, SafeFn target g := by
          refine list_foldlM_push_safe bs _ fns (fun acc b hb mid hAcc hSt => ?_) hInitSafe hFns
          unfold ResidentConstructor.installBinding at hSt
          split at hSt
          · cases hSt
          · simp only [pure, Except.pure, Except.ok.injEq] at hSt
            subst hSt
            intro g hg
            rcases Array.mem_push.mp hg with hOld | rfl
            · exact hAcc g hOld
            · exact (hBsSafe b hb).2
        exact ⟨noExtImport_of_runtime_filter h.1 _, hOutSafe⟩
      · cases ok'
    · cases ok'
  · -- `.immediateNaturals`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching at ok'
    simp only [Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind] at ok'
    split at ok'
    · split at ok'
      · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
        obtain ⟨fns, hFns, ok'⟩ := bind_ok ok'
        cases ok'
        have hBsSafe : ∀ b ∈ bs, ResidentLiteral.Binding.name b ≠ target ∧
            SafeFn target (ResidentLiteral.Binding.function b) := by
          refine arrayMapM_forall (fun pair _ b hb => ?_) hBs
          split at hb
          · cases hb
          · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
            cases hb
            have hNmNe : operationName pair.2 pair.1 ≠ target := by
              cases pair.1 <;> first | exact isSimple_ne hNotFlat _ | (rename_i l _; cases l <;> exact isSimple_ne hNotFlat _)
            have hFnSafe : SafeFn target fn := by
              have hP : Post (SafeFn target) (ResidentLiteral.literalFunction pair.2 pair.1) := by
                unfold ResidentLiteral.literalFunction naturalFunction stringFunction
                post
                all_goals exact safeFn_of_ret (by simp [ResidentLiteral.retagAddress])
              exact hP fn hFn
            exact ⟨hNmNe, hFnSafe⟩
        have hNamesNe := foldlM_names_ne (opOf := ResidentLiteral.Binding.operation)
          (nameOf := ResidentLiteral.Binding.name) bs (fun b hb => (hBsSafe b hb).1)
        have hInitSafe : ∀ g ∈ m.functions.map (ResidentLiteral.rewriteFunction
            (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
              fun names binding => names.insert (ResidentLiteral.Binding.operation binding)
                (ResidentLiteral.Binding.name binding))),
            SafeFn target g := by
          intro g hg
          obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
          exact safeFn_of_mapCalls_id_helper hNamesNe (h.2 f hf)
        have hOutSafe : ∀ g ∈ fns, SafeFn target g := by
          refine list_foldlM_push_safe bs _ fns (fun acc b hb mid hAcc hSt => ?_) hInitSafe hFns
          unfold ResidentLiteral.installBinding at hSt
          split at hSt
          · cases hSt
          · simp only [pure, Except.pure, Except.ok.injEq] at hSt
            subst hSt
            intro g hg
            rcases Array.mem_push.mp hg with hOld | rfl
            · exact hAcc g hOld
            · exact (hBsSafe b hb).2
        exact ⟨noExtImport_of_runtime_filter h.1 _, hOutSafe⟩
      · cases ok'
    · cases ok'
  · -- `.partialApplications`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentClosureAllocation.internalizePartialApplications at ok'
    simp only [Bool.false_eq_true, ite_false] at ok'
    split at ok'
    · split at ok'
      · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
        obtain ⟨rws, hRws, ok'⟩ := bind_ok ok'
        cases ok'
        have hBsSafe : ∀ b ∈ bs, ResidentClosureAllocation.Binding.name b ≠ target ∧
            SafeFn target (ResidentClosureAllocation.Binding.function b) := by
          refine indexed_names (fun idx key => ?_) hBs
          intro b hb
          split at hb
          · exact (Post.throwBind (P := fun _ => False) b hb).elim
          · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
            cases hb
            have hFnSafe : SafeFn target fn := by
              have hP : ∀ ds, Post (SafeFn target)
                  (ResidentClosureAllocation.partialApplicationFunctionForKey ds idx key) := fun _ => by
                cases key with
                | mk fields result =>
                  unfold ResidentClosureAllocation.partialApplicationFunctionForKey
                  post
                  exact safeFn_of_localSet (v := ResidentClosureAllocation.addressLocal) (by simp)
              exact hP _ fn hFn
            exact ⟨isSimple_ne hNotFlat _, hFnSafe⟩
        have : LawfulBEq ResidentClosureAllocation.HelperKey := {
          rfl := fun {a} => by
            cases a with | mk f r =>
              change (f == f && r == r) = true
              simp
          eq_of_beq := fun {a b} hEq => by
            cases a with | mk f1 r1 =>
            cases b with | mk f2 r2 =>
            change (f1 == f2 && r1 == r2) = true at hEq
            simp only [Bool.and_eq_true, beq_iff_eq] at hEq
            cases hEq.1; cases hEq.2; rfl }
        have hHelperNamesNe : ∀ key nm,
            (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
              fun names b => names.insert (ResidentClosureAllocation.Binding.key b)
                (ResidentClosureAllocation.Binding.name b)).get? key = some nm →
            nm ≠ target := by
          rw [← Array.foldl_toList]
          have hFold : ∀ (l : List ResidentClosureAllocation.Binding)
              (acc : Std.HashMap _ Name),
              (∀ k nm, acc.get? k = some nm → nm ≠ target) →
              (∀ b ∈ l, ResidentClosureAllocation.Binding.name b ≠ target) →
              ∀ k nm, (l.foldl (fun names b => names.insert (ResidentClosureAllocation.Binding.key b)
                (ResidentClosureAllocation.Binding.name b)) acc).get? k = some nm →
                nm ≠ target := by
            intro l
            induction l with
            | nil => intro acc hAcc _ k nm hG; exact hAcc k nm hG
            | cons b rest ih =>
              intro acc hAcc hX
              refine ih _ (fun k nm hG => ?_) (fun b' hb' => hX b' (List.mem_cons_of_mem _ hb'))
              rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
              split at hG
              · injection hG with hEq; subst hEq; exact hX b (List.mem_cons_self ..)
              · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc k nm hG
          exact hFold bs.toList _ (fun _ _ hG => by simp at hG)
            (fun b hb => (hBsSafe b (Array.mem_toList_iff.mp hb)).1)
        have hRwsNe : ∀ op b, rws.get? op = some b →
            ResidentClosureAllocation.RewriteBinding.name b ≠ target := by
          have hFoldInv : ∀ {α ε σ : Type} {Inv : σ → Prop} {f : σ → α → Except ε σ}
              {xs : Array α} {init res : σ},
              (∀ s x r, Inv s → f s x = .ok r → Inv r) →
              Inv init → xs.foldlM f init = .ok res → Inv res := by
            intro α ε σ Inv f xs init res hStep hInit hRun
            rw [← Array.foldlM_toList] at hRun
            generalize xs.toList = l at hRun
            induction l generalizing init with
            | nil => cases hRun; exact hInit
            | cons x xs ih =>
              rw [List.foldlM_cons] at hRun
              obtain ⟨mid, h1, h2⟩ := bind_ok hRun
              exact ih (hStep init x mid hInit h1) h2
          refine hFoldInv (Inv := fun acc : Std.HashMap RuntimeOp ResidentClosureAllocation.RewriteBinding =>
              ∀ op b, acc.get? op = some b →
                ResidentClosureAllocation.RewriteBinding.name b ≠ target)
            (fun acc op mid hAcc h1 => ?_) (fun _ _ hG => by simp at hG) hRws
          cases op with
          | partialApply targetName arity fixed fields result =>
            dsimp only at h1
            split at h1
            · split at h1
              · split at h1
                · split at h1
                  · rename_i nm hNm
                    obtain ⟨_, _, h1⟩ := bind_ok h1
                    obtain ⟨_, _, h1⟩ := bind_ok h1
                    cases h1
                    intro op' b' hG
                    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
                    split at hG
                    · injection hG with hEq; subst hEq
                      exact hHelperNamesNe _ nm hNm
                    · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc op' b' hG
                  · cases h1
                · cases h1
              · cases h1
            · cases h1
          | _ => exact (Post.throw (P := fun _ => False) mid h1).elim
        refine ⟨noExtImport_of_runtime_filter h.1 _, fun g hg => ?_⟩
        rcases Array.mem_append.mp hg with hOld | hNew
        · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
          rcases h.2 f hf with hNB | hCalls
          · exact .inl (closureAllocRewrite_preserves_hasNonBlockNonCall rws f.body hNB)
          · exact .inr (closureAllocRewrite_preserves_calls rws hRwsNe f.body hCalls)
        · obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp hNew
          exact (hBsSafe b hb).2
      · cases ok'
    · cases ok'
  · -- `.setters`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentMutation.internalizeSetters at ok'
    simp only [Bool.false_eq_true, ite_false, bind_pure] at ok'
    split at ok'
    · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
      have hBsSafe : ∀ b ∈ bs, Binding.name b ≠ target ∧ SafeFn target (Binding.function b) := by
        refine arrayMapM_forall (fun pair _ b hb => ?_) hBs
        split at hb
        · exact (Post.throwBind (P := fun _ => False) b hb).elim
        · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
          cases hb
          have hFnSafe : SafeFn target fn := by
            have hRawPrefix : HasNonBlockNonCall rawAddressPrefix := by
              have hb : hasNonBlockNonCallBool rawAddressPrefix = true := by decide +kernel
              obtain ⟨i, hi, hti⟩ := List.any_eq_true.mp hb
              refine ⟨i, hi, ?_⟩
              cases i <;> simp [IsTerminalOrControl] at hti ⊢
            have hP : Post (SafeFn target) (ResidentMutation.setterFunction pair.2 pair.1) := by
              unfold ResidentMutation.setterFunction objectSetFunction scalarSetFunction usizeSetFunction
              post
              all_goals
                obtain ⟨i, hi, hti⟩ := hRawPrefix
                exact .inl ⟨i, List.mem_append_left _ hi, hti⟩
            exact hP fn hFn
          exact ⟨isSimple_ne hNotFlat _, hFnSafe⟩
      exact mutBindings_preserves_noCell hBsSafe h ok'
    · cases ok'
  · -- `.increments`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentReferenceCount.internalizeIncrements at ok'
    simp only [Bool.false_eq_true, ite_false] at ok'
    split at ok'
    · split at ok'
      · exact (Post.throwBind (P := fun _ => False) out ok').elim
      · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
        obtain ⟨fns, hFor, ok'⟩ := bind_ok ok'
        cases ok'
        have hBsSafe : ∀ b ∈ bs, ResidentReferenceCount.Binding.name b ≠ target ∧
            SafeFn target (ResidentReferenceCount.Binding.function b) := by
          refine arrayMapM_forall (fun pair _ b hb => ?_) hBs
          split at hb
          · exact (Post.throwBind (P := fun _ => False) b hb).elim
          · cases hOp : pair.1 with
            | inc amount check =>
              simp only [hOp] at hb
              obtain ⟨fn, hFn, hb⟩ := bind_ok hb
              cases hb
              unfold ResidentReferenceCount.incrementFunction at hFn
              simp only [pure, Except.pure, Except.ok.injEq] at hFn
              subst hFn
              exact ⟨isSimple_ne hNotFlat _, .inl ⟨_,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
                trivial⟩⟩
            | _ => simp [hOp] at hb
        have hNamesNe := foldlM_names_ne (opOf := ResidentReferenceCount.Binding.operation)
          (nameOf := ResidentReferenceCount.Binding.name) bs (fun b hb => (hBsSafe b hb).1)
        have hInitSafe : ∀ g ∈ (m.functions.push incrementOnceFunction).map (fun function =>
            { function with body := function.body.map (ResidentReferenceCount.rewriteInstruction
                (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
                  fun names binding => names.insert (ResidentReferenceCount.Binding.operation binding)
                    (ResidentReferenceCount.Binding.name binding))) }),
            SafeFn target g := by
          intro g hg
          obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
          have hFSafe : SafeFn target f := by
            rcases Array.mem_push.mp hf with hM | rfl
            · exact h.2 f hM
            · exact safeFn_of_bool (by decide +kernel)
          exact safeFn_of_mapCalls_id_helper hNamesNe hFSafe
        have hForSafe : ∀ g ∈ fns, SafeFn target g :=
          FirTalos.Linker.forIn_inv (Inv := fun s : Array FwFunction => ∀ g ∈ s, SafeFn target g)
            (fun binding fns => do
              if fns.any (·.name == ResidentReferenceCount.Binding.name binding) then
                throw (ResidentReferenceCount.LinkError.reservedDeclaration (ResidentReferenceCount.Binding.name binding))
              pure (ForInStep.yield (fns.push (ResidentReferenceCount.Binding.function binding))))
            bs.toList _ fns (fun b hb s r hr hs => by
              dsimp only at hr
              split at hr
              · exact (Post.throwBind (P := fun _ => False) r hr).elim
              · simp only [pure, Except.pure, Except.ok.injEq] at hr
                subst hr
                refine ⟨_, rfl, fun g hg => ?_⟩
                rcases Array.mem_push.mp hg with hOld | rfl
                · exact hs g hOld
                · exact (hBsSafe b (Array.mem_toList_iff.mp hb)).2)
            (by simpa [Array.forIn_toList] using hFor) hInitSafe
        exact ⟨noExtImport_of_runtime_filter h.1 _, hForSafe⟩
    · cases ok'
  · -- `.releases`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRelease.internalizeReleases at ok'
    simp only [Bool.false_eq_true, ite_false] at ok'
    split at ok'
    · split at ok'
      · exact (Post.throwBind (P := fun _ => False) out ok').elim
      · obtain ⟨decFn, hDec, ok'⟩ := bind_ok ok'
        obtain ⟨wraps, hWrap, ok'⟩ := bind_ok ok'
        cases ok'
        have hSpecSafe : ∀ f ∈ (ResidentRelease.specializeCheckedDecrements m).functions,
            SafeFn target f := by
          intro f hf
          obtain ⟨f0, hf0, rfl⟩ := Array.mem_map.mp hf
          rcases h.2 f0 hf0 with hNB | hCalls
          · exact .inl (specializeCheckedDec_hasNonBlockNonCall _ f0.body hNB)
          · exact .inr (specDec_preserves_calls _ f0.body hCalls)
        have hDecSafe : SafeFn target decFn := by
          unfold ResidentRelease.decrementOnceFunction at hDec
          split at hDec
          · exact (Post.throwBind (P := fun _ => False) decFn hDec).elim
          · obtain ⟨body, hBody, hDec⟩ := bind_ok hDec
            cases hDec
            unfold ResidentRelease.decrementOnceBody at hBody
            obtain ⟨_, _, hBody⟩ := bind_ok hBody
            cases hBody
            exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), trivial⟩
        have hWrapsSafe : ∀ w ∈ wraps, SafeFn target w := by
          refine listMapM_forall (fun pair _ w hw => ?_) hWrap
          unfold operationFunction at hw
          cases hOp : pair.1 with
          | dec amount check _ =>
            simp only [hOp] at hw
            unfold decrementWrapper at hw
            obtain ⟨_, _, hw⟩ := bind_ok hw
            cases hw; exact safeFn_of_ret (by simp)
          | delete =>
            simp only [hOp, pure, Except.pure, Except.ok.injEq] at hw
            subst hw
            exact .inl ⟨_, List.mem_append_right _ (List.mem_cons_self ..), trivial⟩
          | _ => simp [hOp] at hw
        have hSpecImp : (ResidentRelease.specializeCheckedDecrements m).imports.any
            (·.declaration? == some target) = false :=
          noExtImport_of_runtime_filter h.1 _
        refine ⟨noExtImport_of_runtime_filter hSpecImp _, fun g hg => ?_⟩
        rcases Array.mem_append.mp hg with h1 | hW
        · rcases Array.mem_append.mp h1 with hOld | hTwo
          · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
            refine safeFn_of_mapCalls_id_helper (fun _ nm hFind => ?_) (hSpecSafe f hf)
            simp only [Option.map_eq_some_iff] at hFind
            obtain ⟨pr, hF, rfl⟩ := hFind
            have hM := List.mem_of_find?_eq_some hF
            obtain ⟨_, _, hEq⟩ := List.mem_map.mp hM
            rw [← hEq]; exact isSimple_ne hNotFlat _
          · simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hTwo
            rcases hTwo with rfl | rfl
            · exact safeFn_of_bool (by decide +kernel)
            · exact hDecSafe
        · exact hWrapsSafe g (Array.mem_toList_iff.mpr hW)
    · cases ok'
  · -- `.tagSetters`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentMutation.internalizeTagSetters at ok'
    simp only [Bool.false_eq_true, ite_false, bind_pure] at ok'
    split at ok'
    · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
      have hBsSafe : ∀ b ∈ bs, Binding.name b ≠ target ∧ SafeFn target (Binding.function b) := by
        refine arrayMapM_forall (fun pair _ b hb => ?_) hBs
        split at hb
        · exact (Post.throwBind (P := fun _ => False) b hb).elim
        · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
          cases hb
          have hFnSafe : SafeFn target fn := by
            have hRawPrefix : HasNonBlockNonCall rawAddressPrefix := by
              have hb : hasNonBlockNonCallBool rawAddressPrefix = true := by decide +kernel
              obtain ⟨i, hi, hti⟩ := List.any_eq_true.mp hb
              refine ⟨i, hi, ?_⟩
              cases i <;> simp [IsTerminalOrControl] at hti ⊢
            have hP : Post (SafeFn target) (ResidentMutation.tagSetterFunction pair.2 pair.1) := by
              unfold ResidentMutation.tagSetterFunction
              post
              obtain ⟨i, hi, hti⟩ := hRawPrefix
              exact .inl ⟨i, List.mem_append_left _ hi, hti⟩
            exact hP fn hFn
          exact ⟨isSimple_ne hNotFlat _, hFnSafe⟩
      exact mutBindings_preserves_noCell hBsSafe h ok'
    · cases ok'
  · -- `.cacheSets`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentCache.internalizeCacheSets at ok'
    simp only [Bool.false_eq_true, ite_false] at ok'
    cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
    | false => simp only [hMem, Bool.false_eq_true, ↓reduceIte] at ok'; cases ok'
    | true =>
      simp only [hMem, ↓reduceIte] at ok'
      split at ok'
      · cases ok'; exact h
      · split at ok'
        · exact (Post.throwBind (P := fun _ => False) out ok').elim
        · split at ok'
          · exact (Post.throwBind (P := fun _ => False) out ok').elim
          · obtain ⟨wraps, hWrap, ok'⟩ := bind_ok ok'
            have hWrapsSafe : ∀ w ∈ wraps, SafeFn target w := by
              refine listMapM_forall (fun pair _ w hw => ?_) hWrap
              unfold cacheSetFunction at hw
              cases hOp : pair.1 with
              | cacheSet nm val =>
                simp only [hOp] at hw
                split at hw
                · cases hw
                  exact safeFn_of_ret (List.mem_append_right _ (by simp))
                · exact (Post.throwBind (P := fun _ => False) w hw).elim
              | _ =>
                simp only [hOp] at hw
                split at hw
                · cases hw
                · exact (Post.throwBind (P := fun _ => False) w hw).elim
            have hFinishCache : ∀ (rws : List (RuntimeOp × Name)) (exps : Array Name)
                (globs : Array Fir.Wasm.GlobalDecl) (pers : Array FwFunction),
                (∀ pr ∈ rws, pr.2 ≠ target) →
                (∀ p0 ∈ pers, SafeFn target p0) →
                (let functions := (m.functions.map (ResidentCache.rewriteFunction rws)) ++ pers ++ wraps.toArray
                 let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
                 let result : FwModule := {
                   m with
                   imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (·.operation?.isNone)
                   functions
                   exports := exps
                   runtimeOperations
                   globals := globs }
                 match (if ((m.runtimeOperations.filter ResidentCache.isCacheSet).any (retainedObjectCache m)) = true
                     then some (m.cacheGlobalCount + m.globals.size) else none) with
                 | some idx => installCacheAwareRewind result idx
                 | none => Except.ok result) = .ok out →
                NoCell target out := by
              intro rws exps globs pers hRwsNe hPersSafe hFin
              let functions := (m.functions.map (ResidentCache.rewriteFunction rws)) ++ pers ++ wraps.toArray
              let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
              let result : FwModule := {
                m with
                imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (·.operation?.isNone)
                functions
                exports := exps
                runtimeOperations
                globals := globs }
              have hMidSafe : NoCell target result := by
                refine ⟨noExtImport_of_runtime_filter h.1 _, fun g hg => ?_⟩
                rcases Array.mem_append.mp hg with h1 | hW
                · rcases Array.mem_append.mp h1 with hOld | hP
                  · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
                    exact safeFn_of_mapCalls_id_helper (fun _ nm hFind => by
                      simp only [Option.map_eq_some_iff] at hFind
                      obtain ⟨pr, hF, rfl⟩ := hFind
                      exact hRwsNe pr (List.mem_of_find?_eq_some hF)) (h.2 f hf)
                  · exact hPersSafe g hP
                · exact hWrapsSafe g (Array.mem_toList_iff.mpr hW)
              cases hFl : (if ((m.runtimeOperations.filter ResidentCache.isCacheSet).any (retainedObjectCache m)) = true
                  then some (m.cacheGlobalCount + m.globals.size) else none) with
              | none =>
                simp only [hFl] at hFin; cases hFin; exact hMidSafe
              | some idx =>
                simp only [hFl] at hFin
                have hRew : Post (NoCell target) (installCacheAwareRewind result idx) := by
                  unfold installCacheAwareRewind
                  post
                  refine ⟨hMidSafe.1, fun g hg => ?_⟩
                  obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
                  split
                  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), trivial⟩
                  · exact hMidSafe.2 f hf
                exact hRew out hFin
            have hRwsNe : ∀ pr ∈ ((m.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map
                fun x => (x.1, ResidentCache.cacheSetName x.2)), pr.2 ≠ target := by
              intro pr hPr
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hPr
              exact isSimple_ne hNotFlat _
            split at ok'
            · obtain ⟨mp, hMP, ok'⟩ := bind_ok ok'
              have hMPSafe : SafeFn target mp := by
                have hP : Post (SafeFn target) (markPersistentFunction m.closureDescriptors) := by
                  unfold markPersistentFunction
                  post
                  exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), trivial⟩
                exact hP mp hMP
              simp only [pure_bind, bind_pure] at ok'
              exact hFinishCache _ _ _ #[mp] hRwsNe (fun p0 hp0 => by
                simp only [Array.mem_def, List.mem_singleton] at hp0; subst hp0; exact hMPSafe) ok'
            · simp only [pure_bind, bind_pure] at ok'
              exact hFinishCache _ _ _ #[] hRwsNe (fun _ hm => by simp at hm) ok'


/-- `ResidentScalarBox.internalizeOperations` preserves `NoCell target` for any non-flat `target`. -/
theorem scalarBoxOps_preserves_noCell {target : Name}
    (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target)
    {m out : FwModule} {ops : Array RuntimeOp} (h : NoCell target m)
    (ok : ResidentScalarBox.internalizeOperations m ops false = .ok out) :
    NoCell target out := by
  have hImpOut : ∀ (rtOps : Array RuntimeOp),
      (rtOps.mapIdx Fir.Wasm.runtimeImport ++
        m.imports.filter fun import_ =>
          import_.operation?.isNone &&
            !(m.imports.any (·.declaration? == some `UInt32.decEq) &&
              import_.declaration? == some `UInt32.decEq)).any
        (·.declaration? == some target) = false := by
    intro rtOps
    cases hAny : (rtOps.mapIdx Fir.Wasm.runtimeImport ++
        m.imports.filter fun import_ =>
          import_.operation?.isNone &&
            !(m.imports.any (·.declaration? == some `UInt32.decEq) &&
              import_.declaration? == some `UInt32.decEq)).any
        (·.declaration? == some target) with
    | false => rfl
    | true =>
      obtain ⟨imp, hMem, hEq⟩ := Array.any_eq_true'.mp hAny
      rcases Array.mem_append.mp hMem with hRun | hFilt
      · obtain ⟨i, _, rfl⟩ := Array.mem_mapIdx.mp hRun
        simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.declaration?] at hEq
      · have hInM := (Array.mem_filter.mp hFilt).1
        have hT : m.imports.any (·.declaration? == some target) = true :=
          Array.any_eq_true'.mpr ⟨imp, hInM, hEq⟩
        have hNo := h.1; rw [hT] at hNo; cases hNo
  have hFoldSafe : ∀ (bindings : Array ResidentScalarBox.Binding) (fns : Array FwFunction),
      (∀ b ∈ bindings, ResidentScalarBox.Binding.name b ≠ target ∧
        SafeFn target (ResidentScalarBox.Binding.function b)) →
      bindings.foldlM (init := m.functions.map fun function =>
        { function with body := function.body.map (ResidentScalarBox.rewriteInstruction bindings) })
        ResidentScalarBox.installBinding = .ok fns →
      ∀ g ∈ (if m.imports.any (·.declaration? == some `UInt32.decEq)
          then fns.push ResidentScalarBox.uint32DecEqFunction else fns),
        SafeFn target g := by
    intro bindings fns hBsSafe hFold
    have hInitSafe : ∀ g ∈ m.functions.map (fun function =>
        { function with body := function.body.map (ResidentScalarBox.rewriteInstruction bindings) }),
        SafeFn target g := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
      refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun op nm hG => ?_) (h.2 f hf)
      · by_cases hC : ResidentScalarBox.externalDeclarations.contains nm
        · simp only [hC, ↓reduceIte]
          exact isSimple_ne hNotFlat _
        · simp only [hC, Bool.false_eq_true, ↓reduceIte]
          exact hNe
      · cases hF : bindings.find? (fun b => ResidentScalarBox.Binding.operation b == op) with
        | none => simp [hF] at hG
        | some b =>
          simp only [hF, Option.map_some, Option.some.injEq] at hG
          subst hG; exact (hBsSafe b (Array.mem_of_find?_eq_some hF)).1
    have hFnsSafe : ∀ g ∈ fns, SafeFn target g := by
      refine list_foldlM_push_safe bindings _ fns (fun acc b hb mid hAcc hSt => ?_) hInitSafe hFold
      unfold ResidentScalarBox.installBinding at hSt
      cases hF : acc.find? (·.name == ResidentScalarBox.Binding.name b) with
      | none =>
        simp only [hF, pure, Except.pure, Except.ok.injEq] at hSt
        subst hSt
        intro g hg
        rcases Array.mem_push.mp hg with hOld | rfl
        · exact hAcc g hOld
        · exact (hBsSafe b hb).2
      | some ex =>
        simp only [hF, Bind.bind, Except.bind] at hSt
        split at hSt
        · simp only [pure, Except.pure, Except.ok.injEq] at hSt
          subst hSt; exact hAcc
        · have hErr : (throw (ResidentScalarBox.LinkError.reservedDeclaration
              (ResidentScalarBox.Binding.name b)) :
              Except ResidentScalarBox.LinkError PUnit) =
              .error (ResidentScalarBox.LinkError.reservedDeclaration
              (ResidentScalarBox.Binding.name b)) := rfl
          rw [hErr] at hSt; cases hSt
    intro g hg
    split at hg
    · rcases Array.mem_push.mp hg with hOld | rfl
      · exact hFnsSafe g hOld
      · exact safeFn_of_bool (by decide +kernel)
    · exact hFnsSafe g hg
  have hP : Post (NoCell target) (ResidentScalarBox.internalizeOperations m ops false) := by
    unfold ResidentScalarBox.internalizeOperations
    simp only [Bool.false_eq_true, ite_false]
    have hAfterPres : Post (NoCell target) ((do
        let bindings ← ops.mapM fun operation => do
          let some name := ResidentScalarBox.runtimeName? operation |
            throw ResidentScalarBox.LinkError.unsupportedOperation
          if m.imports.any (·.declaration? == some name) then
            throw (ResidentScalarBox.LinkError.reservedDeclaration name)
          let fn ← ResidentScalarBox.runtimeFunction operation
          return ResidentScalarBox.Binding.mk operation name fn
        let functions := m.functions.map fun function =>
          { function with body := function.body.map (ResidentScalarBox.rewriteInstruction bindings) }
        let functions ← bindings.foldlM (init := functions) ResidentScalarBox.installBinding
        let presentExternal := m.imports.any (·.declaration? == some `UInt32.decEq)
        let functions := if presentExternal then functions.push ResidentScalarBox.uint32DecEqFunction
          else functions
        let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
        let externalImports := m.imports.filter fun import_ =>
          import_.operation?.isNone &&
            !(presentExternal && import_.declaration? == some `UInt32.decEq)
        let exports := bindings.foldl
          (fun exports binding => Fir.Wasm.addUnique exports (ResidentScalarBox.Binding.name binding))
          m.exports
        let exports := if presentExternal then
          Fir.Wasm.addUnique exports ResidentScalarBox.uint32DecEqName
        else exports
        pure ({
          m with
          functions
          runtimeOperations
          imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports
          exports } : FwModule)) : Except ResidentScalarBox.LinkError FwModule) := by
      refine Post.bind (fun bs : Array ResidentScalarBox.Binding =>
          ∀ b ∈ bs, ResidentScalarBox.Binding.name b ≠ target ∧
            SafeFn target (ResidentScalarBox.Binding.function b))
        (fun bs hBs => by
          refine arrayMapM_forall (fun op _ b hb => ?_) hBs
          cases hNm : ResidentScalarBox.runtimeName? op with
          | none => simp [hNm] at hb
          | some nm =>
            simp only [hNm] at hb
            split at hb
            · exact (Post.throwBind (P := fun _ => False) b hb).elim
            · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
              cases hb
              cases op with
              | box k r =>
                cases k <;> cases r <;> simp [ResidentScalarBox.runtimeName?, ResidentScalarBox.runtimeFunction] at hNm hFn
                all_goals (subst hNm; cases hFn; exact ⟨ne_of_flat hNotFlat (flat_of_isFlatBool (by decide +kernel)), safeFn_of_bool (by decide +kernel)⟩)
              | unbox k =>
                cases k <;> simp [ResidentScalarBox.runtimeName?, ResidentScalarBox.runtimeFunction] at hNm hFn
                all_goals (subst hNm; cases hFn; exact ⟨ne_of_flat hNotFlat (flat_of_isFlatBool (by decide +kernel)), safeFn_of_bool (by decide +kernel)⟩)
              | _ => simp [ResidentScalarBox.runtimeName?] at hNm)
        (fun bs hBsSafe => ?_)
      refine Post.bind (fun fns : Array FwFunction =>
          bs.foldlM (init := m.functions.map fun function =>
            { function with body := function.body.map (ResidentScalarBox.rewriteInstruction bs) })
            ResidentScalarBox.installBinding = .ok fns)
        (fun _ hFold => hFold)
        (fun fns hFold => Post.pure ⟨hImpOut _, hFoldSafe bs fns hBsSafe hFold⟩)
    refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
    refine Post.ite (fun _ =>
      Post.ite (fun _ => Post.throw) (fun _ =>
        Post.ite (fun _ => Post.ite (fun _ => hAfterPres) (fun _ => Post.throw))
          (fun _ => Post.throw)))
      (fun _ => hAfterPres)
  exact hP out ok

/-- `.scalarBoxesAvailable` preserves `NoCell target` for any non-flat declaration `target`. -/
theorem scalarBoxesAvailable_preserves_noCell {target : Name}
    (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target)
    {m out : FwModule} (h : NoCell target m)
    (ok : applyStep false .scalarBoxesAvailable m = .ok out) :
    NoCell target out := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := transform_ok ok
  unfold ResidentScalarBox.internalizeAvailable at ok'
  exact scalarBoxOps_preserves_noCell hNotFlat h ok'

/-- Steps strictly between `.scalarBoxesAvailable` and `.stringOperationsAvailable` in `fullPolicySteps`. -/
def BetweenScalarAndString (s : ResidentLinker.Step) : Prop :=
  s ∈ ([.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
        .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
        .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable] :
        List ResidentLinker.Step)

open private trustedCalls from Fir.Wasm.Emit.ResidentByteArray in
theorem betweenScalarAndString_preserves_noCell {target : Name}
    (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target) {s : ResidentLinker.Step}
    (hBet : BetweenScalarAndString s) {m out : FwModule}
    (h : NoCell target m) (ok : applyStep false s m = .ok out) :
    NoCell target out := by
  simp only [BetweenScalarAndString, List.mem_cons, List.not_mem_nil, or_false] at hBet
  rcases hBet with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `.numericAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (NoCell target) (ResidentNumeric.internalizeAvailable m false) := by
      unfold ResidentNumeric.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      post
      refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
      rcases Array.mem_append.mp hg with h1 | hExt
      · rcases Array.mem_append.mp h1 with hOld | hInt
        · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
          refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h.2 f hf)
          split
          · exact isSimple_ne hNotFlat _
          · exact hNe
        · exact safeFn_of_all_bool (by decide +kernel) hInt
      · exact safeFn_of_all_bool (by decide +kernel) hExt
    exact hP out ok'
  · -- `.bigNumeric`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRwsCalls := rws_calls_of_flat_bool hNotFlat (rws := ResidentBigNumeric.internalCallSiteRewrites) (by decide +kernel)
    have hP : Post (NoCell target) (ResidentBigNumeric.internalize m false) := by
      unfold ResidentBigNumeric.internalize
      simp only [Bool.false_eq_true, ite_false]
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.keep fun _ _ => ?_
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.keep fun _ _ => ?_
      refine Post.bind (fun fns : Array FwFunction => ∀ f ∈ fns, SafeFn target f)
        (fun fns hRw => callSiteRewriteModule_preserves_safe hRwsCalls h.2 (mapError_ok hRw))
        (fun fns hFns => Post.pure ?_)
      refine ⟨h.1, fun g hg => ?_⟩
      rcases Array.mem_append.mp hg with h1 | hExt
      · rcases Array.mem_append.mp h1 with hOld | hInt
        · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
          unfold ResidentBigNumeric.rewriteFunction ResidentBigNumeric.rewriteInstruction
          refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (hFns f hf)
          cases hG : ResidentBigNumeric.replacementNames.get? nm with
          | none => simpa [hG] using hNe
          | some nm' =>
            simp only [Option.getD_some]
            have hReplNe : ∀ (xs : List Name) (acc : Std.HashMap Name Name),
                (∀ k v, acc.get? k = some v → v ≠ target) →
                ∀ k v, (xs.foldl (fun names d =>
                  names.insert (ResidentNumeric.externalName d) (ResidentBigNumeric.externalName d))
                  acc).get? k = some v → v ≠ target := by
              intro xs
              induction xs with
              | nil => intro acc hAcc k v h; exact hAcc k v h
              | cons d ds ih =>
                intro acc hAcc
                refine ih _ (fun k v h => ?_)
                rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h
                split at h
                · injection h with hEq; subst hEq; exact isSimple_ne hNotFlat _
                · rw [← Std.HashMap.get?_eq_getElem?] at h; exact hAcc k v h
            unfold ResidentBigNumeric.replacementNames at hG
            rw [← Array.foldl_toList] at hG
            exact hReplNe _ _ (fun _ _ h0 => by simp at h0) nm nm' hG
        · exact safeFn_of_all_bool (by decide +kernel) hInt
      · exact safeFn_of_all_bool (by decide +kernel) hExt
    exact hP out ok'
  · -- `.natArithmeticAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRwsCalls := rws_calls_of_flat_bool hNotFlat (rws := ResidentNatArithmetic.callSiteRewrites) (by decide +kernel)
    have hP : Post (NoCell target) (ResidentNatArithmetic.internalizeAvailable m false) := by
      unfold ResidentNatArithmetic.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.ite (fun _ => Post.pure h) (fun _ => ?_)
      refine Post.keep fun _ _ => ?_
      refine Post.keep fun _ _ => ?_
      refine Post.keep fun _ _ => ?_
      refine Post.bind (fun fns : Array FwFunction => ∀ f ∈ fns, SafeFn target f)
        (fun fns hRw => callSiteRewriteModule_preserves_safe
          (fun r hr => hRwsCalls r (Array.mem_filter.mp hr).1) h.2 (mapError_ok hRw))
        (fun fns hFns => Post.pure ?_)
      refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
      rcases Array.mem_append.mp hg with h1 | hExt
      · rcases Array.mem_append.mp h1 with hOld | hInt
        · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
          refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (hFns f hf)
          split
          · exact isSimple_ne hNotFlat _
          · exact hNe
        · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hInt).1
      · have hMemIte : ∀ {c : Prop} [Decidable c] {a b : Array FwFunction},
            g ∈ (if c then a else b) → g ∈ a ∨ g ∈ b := fun {c _ a b} hm => by
          split at hm; exact .inl hm; exact .inr hm
        rcases hMemIte hExt with hP1 | hP2
        · rcases Array.mem_push.mp hP1 with hExt1 | rfl
          · rcases hMemIte hExt1 with hM1 | hM2
            · rcases Array.mem_push.mp hM1 with hExt2 | rfl
              · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hExt2).1
              · exact safeFn_of_bool (by decide +kernel)
            · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hM2).1
          · exact safeFn_of_bool (by decide +kernel)
        · rcases hMemIte hP2 with hM1 | hM2
          · rcases Array.mem_push.mp hM1 with hExt2 | rfl
            · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hExt2).1
            · exact safeFn_of_bool (by decide +kernel)
          · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hM2).1
    exact hP out ok'
  · -- `.fixedWidthAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (NoCell target) (ResidentFixedWidth.internalizeAvailable m false) := by
      unfold ResidentFixedWidth.internalizeAvailable ResidentFixedWidth.internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
           rcases Array.mem_append.mp hg with hOld | hNew
           · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
             refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h.2 f hf)
             split
             · exact isSimple_ne hNotFlat _
             · exact hNe
           · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hNew).1)
    exact hP out ok'
  · -- `.floatAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRunOne : ∀ (m0 : FwModule) (op : RuntimeOp), NoCell target m0 →
        Post (NoCell target) (ResidentFloat.internalizeRuntimeOne m0 op) := by
      intro m0 op h0
      unfold ResidentFloat.internalizeRuntimeOne
      intro r hr
      cases hNm : ResidentFloat.runtimeName? op with
      | none => simp [hNm] at hr
      | some nm =>
        simp only [hNm] at hr
        split at hr
        · cases hr
        · obtain ⟨fn, hFn, hr⟩ := bind_ok hr
          cases hr
          have hNmNe : nm ≠ target := by
            cases op with
            | box k r =>
              cases k <;> cases r <;> simp [ResidentFloat.runtimeName?] at hNm
              all_goals (subst hNm; exact isSimple_ne hNotFlat _)
            | unbox k =>
              cases k <;> simp [ResidentFloat.runtimeName?] at hNm
              all_goals (subst hNm; exact isSimple_ne hNotFlat _)
            | scalarProj w o r =>
              cases r <;> simp [ResidentFloat.runtimeName?] at hNm
              subst hNm; exact isSimple_ne hNotFlat _
            | _ => simp [ResidentFloat.runtimeName?] at hNm
          have hFnSafe : SafeFn target fn := by
            cases op with
            | box k r =>
              cases k <;> cases r <;> simp [ResidentFloat.runtimeFunction] at hFn
              all_goals (cases hFn; exact safeFn_of_bool (by decide +kernel))
            | unbox k =>
              cases k <;> simp [ResidentFloat.runtimeFunction] at hFn
              all_goals (cases hFn; exact safeFn_of_bool (by decide +kernel))
            | scalarProj w o r =>
              cases r <;> simp [ResidentFloat.runtimeFunction] at hFn
              have hP : Post (SafeFn target) (ResidentFloat.scalarProjectionFunction w o) := by
                unfold ResidentFloat.scalarProjectionFunction; post; exact safeFn_of_ret (by simp)
              exact hP fn hFn
            | _ => simp [ResidentFloat.runtimeFunction] at hFn
          refine ⟨noExtImport_of_runtime_filter h0.1 _, fun g hg => ?_⟩
          rcases Array.mem_push.mp hg with hOld | rfl
          · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
            exact safeFn_of_mapCalls_id_helper (fun _ k heq => by
              split at heq
              · injection heq with hEq; exact hEq ▸ hNmNe
              · cases heq) (h0.2 f hf)
          · exact hFnSafe
    have hRunAll : ∀ (m0 : FwModule), NoCell target m0 →
        Post (NoCell target) (ResidentFloat.internalizeRuntime m0) := by
      intro m0 h0 r hr
      unfold ResidentFloat.internalizeRuntime at hr
      rw [← Array.foldlM_toList] at hr
      have hAux : ∀ (l : List RuntimeOp) (acc : FwModule), NoCell target acc →
          l.foldlM ResidentFloat.internalizeRuntimeOne acc = .ok r → NoCell target r := by
        intro l
        induction l with
        | nil => intro acc hA hOk; cases hOk; exact hA
        | cons op ops ih =>
          intro acc hA hOk
          rw [List.foldlM_cons] at hOk
          obtain ⟨mid, h1, h2⟩ := bind_ok hOk
          exact ih mid (hRunOne acc op hA mid h1) h2
      exact hAux _ m0 h0 hr
    have hP : Post (NoCell target) (ResidentFloat.internalizeAvailable m false) := by
      unfold ResidentFloat.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind
        | refine Post.bind (NoCell target) (hRunAll m h) (fun m1 h1 => ?_)
        | refine Post.keep fun _ _ => ?_
      all_goals first
        | exact h
        | (refine ⟨noExtImport_of_decl_filter h1.1 _, fun g hg => ?_⟩
           rcases Array.mem_append.mp hg with hOld | hNew
           · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
             refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h1.2 f hf)
             split
             · exact isSimple_ne hNotFlat _
             · exact hNe
           · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hNew).1)
    exact hP out ok'
  · -- `.arraysTrustedAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRwsCalls := rws_calls_of_flat_bool hNotFlat (rws := ResidentArray.trustedCallSiteRewrites) (by decide +kernel)
    have hP : Post (NoCell target) (ResidentArray.internalizeAvailableTrusted m false) := by
      unfold ResidentArray.internalizeAvailableTrusted ResidentArray.internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.keep fun _ _ => ?_
      refine Post.keep fun _ _ => ?_
      refine Post.keep fun _ _ => ?_
      refine Post.keep fun _ _ => ?_
      refine Post.bind (fun fns : Array FwFunction => ∀ f ∈ fns, SafeFn target f)
        (fun fns hRw => callSiteRewriteModule_preserves_safe
          (fun r hr => hRwsCalls r (Array.mem_filter.mp hr).1) h.2 (mapError_ok hRw))
        (fun fns hFns => Post.pure (by
          refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
          rcases Array.mem_append.mp hg with hOld | hNew
          · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
            refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (hFns f hf)
            split
            · exact isSimple_ne hNotFlat _
            · exact hNe
          · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hNew).1))
    exact hP out ok'
  · -- `.byteArraysTrustedAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact h
    · have hSel : ∀ m1 decs, NoCell target m1 →
          Post (NoCell target) (ResidentByteArray.internalizeSelected m1 decs trustedCalls false) := by
        intro m1 decs h1
        unfold ResidentByteArray.internalizeSelected
        simp only [Bool.false_eq_true, ite_false]
        post
        all_goals (
          refine ⟨noExtImport_of_decl_filter h1.1 _, fun g hg => ?_⟩
          rcases Array.mem_append.mp hg with hOld | hNew
          · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
            refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h1.2 f hf)
            split
            · exact isSimple_ne hNotFlat _
            · exact hNe
          · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hNew).1)
      split at ok'
      · obtain ⟨m1, hM1, ok'⟩ := bind_ok ok'
        cases hM1
        exact hSel m _ h out ok'
      · obtain ⟨m1, hM1, ok'⟩ := bind_ok ok'
        exact hSel m1 _ (scalarBoxOps_preserves_noCell hNotFlat h (mapError_ok hM1)) out ok'
  · -- `.natModAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (NoCell target) (ResidentNatMod.internalizeAvailable m false) := by
      unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
           rcases Array.mem_push.mp hg with hOld | rfl
           · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
             refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h.2 f hf)
             split
             · exact isSimple_ne hNotFlat _
             · exact hNe
           · exact safeFn_of_bool (by decide +kernel))
    exact hP out ok'
  · -- `.natShiftAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRwsCalls := rws_calls_of_flat_bool hNotFlat (rws := ResidentNatShift.callSiteRewrites) (by decide +kernel)
    have hNatShiftAfter : ∀ (b1 b2 : Bool) (fns : Array FwFunction),
        (∀ f ∈ fns, SafeFn target f) →
        ∀ g ∈ (let linked := fns.map fun candidate =>
                 { candidate with body := candidate.body.map (ResidentNatShift.rewriteInstruction b1 b2) }
               let fns1 := if b1 then linked.push ResidentNatShift.function else linked
               if b2 then fns1.push ResidentNatShift.log2Function else fns1),
          SafeFn target g := by
      intro b1 b2 fns hFns g hg
      have hLinked : ∀ f ∈ fns.map (fun candidate =>
          { candidate with body := candidate.body.map (ResidentNatShift.rewriteInstruction b1 b2) }),
          SafeFn target f := by
        intro f hf
        obtain ⟨f0, hf0, rfl⟩ := Array.mem_map.mp hf
        refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (hFns f0 hf0)
        split
        · exact isSimple_ne hNotFlat _
        · split
          · exact isSimple_ne hNotFlat _
          · exact hNe
      dsimp only at hg
      split at hg
      · rcases Array.mem_push.mp hg with h1 | rfl
        · split at h1
          · rcases Array.mem_push.mp h1 with hL | rfl
            · exact hLinked g hL
            · exact safeFn_of_bool (by decide +kernel)
          · exact hLinked g h1
        · exact safeFn_of_bool (by decide +kernel)
      · split at hg
        · rcases Array.mem_push.mp hg with hL | rfl
          · exact hLinked g hL
          · exact safeFn_of_bool (by decide +kernel)
        · exact hLinked g hg
    have hP : Post (NoCell target) (ResidentNatShift.internalizeAvailable m false) := by
      unfold ResidentNatShift.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      repeat' first
        | with_reducible refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | with_reducible exact Post.throwBind
        | refine Post.bind (fun fns : Array FwFunction => ∀ f ∈ fns, SafeFn target f)
            (fun fns hRw => callSiteRewriteModule_preserves_safe
              (fun r hr => by
                by_cases hN : (m.imports.any fun x => x.declaration? == some ResidentNatShift.declaration) = true
                · simp [hN] at hr; exact hRwsCalls r hr
                · simp [hN] at hr) h.2 (mapError_ok hRw))
            (fun fns hFns => Post.pure ⟨noExtImport_of_decl_filter h.1 _, hNatShiftAfter _ _ fns hFns⟩)
        | with_reducible refine Post.keep fun _ _ => ?_
        | with_reducible exact Post.pure h
    exact hP out ok'
  · -- `.platformAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (NoCell target) (ResidentPlatform.internalizeAvailable m false) := by
      unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
           rcases Array.mem_push.mp hg with hOld | rfl
           · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
             refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h.2 f hf)
             split
             · exact isSimple_ne hNotFlat _
             · exact hNe
           · exact safeFn_of_bool (by decide +kernel))
    exact hP out ok'
  · -- `.usizeAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRwsCalls := rws_calls_of_flat_bool hNotFlat (rws := ResidentUSize.callSiteRewrites) (by decide +kernel)
    have hP : Post (NoCell target) (ResidentUSize.internalizeAvailable m false) := by
      unfold ResidentUSize.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      repeat' first
        | with_reducible refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | with_reducible exact Post.throwBind
        | refine Post.bind (fun fns : Array FwFunction => ∀ f ∈ fns, SafeFn target f)
            (fun fns hRw => callSiteRewriteModule_preserves_safe
              (fun r hr => hRwsCalls r (Array.mem_filter.mp hr).1) h.2 (mapError_ok hRw))
            (fun fns hFns => Post.pure (by
              refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
              rcases Array.mem_append.mp hg with hOld | hNew
              · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
                refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (hFns f hf)
                split
                · exact isSimple_ne hNotFlat _
                · exact hNe
              · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hNew).1))
        | with_reducible refine Post.keep fun _ _ => ?_
    exact hP out ok'

/-! ## Section 4: Policy Step Ordering & Unified Pre-String Preservation -/
def fullPolicySteps : List ResidentLinker.Step :=
  ResidentLinker.commonSteps.toList ++ ResidentLinker.closedApplicationFamilySteps.toList

def stepOrder : ResidentLinker.Step → Nat
  | .getTag => 0
  | .isShared => 1
  | .getObjTagNatAvailable => 2
  | .readProjections => 3
  | .allocator => 4
  | .closureProjections => 5
  | .closureMatches => 6
  | .constructors => 7
  | .immediateNaturals => 8
  | .partialApplications => 9
  | .setters => 10
  | .increments => 11
  | .releases => 12
  | .tagSetters => 13
  | .cacheSets => 14
  | .scalarBoxesAvailable => 15
  | .numericAvailable => 16
  | .bigNumeric => 17
  | .natArithmeticAvailable => 18
  | .fixedWidthAvailable => 19
  | .floatAvailable => 20
  | .arraysTrustedAvailable => 21
  | .byteArraysTrustedAvailable => 22
  | .natModAvailable => 23
  | .natShiftAvailable => 24
  | .platformAvailable => 25
  | .usizeAvailable => 26
  | .stringOperationsAvailable => 27
  | .hashAvailable => 28
  | .nameAvailable => 29
  | .stringLiterals => 30
  | .fallbacksAvailable => 31
  | .directSelfTailCallsAvailable => 32
  | _ => 100

theorem fullPolicySteps_order_strict :
    fullPolicySteps.map stepOrder = List.range 33 := rfl

theorem sublist_order_lt {s t : ResidentLinker.Step} {ss : List ResidentLinker.Step}
    (hSub : (s :: ss).Sublist fullPolicySteps) (hIn : t ∈ ss) :
    stepOrder s < stepOrder t := by
  have hMap : (stepOrder s :: ss.map stepOrder).Sublist (List.range 33) := by
    rw [← fullPolicySteps_order_strict]
    exact hSub.map stepOrder
  have hInM : stepOrder t ∈ ss.map stepOrder := List.mem_map.mpr ⟨t, hIn, rfl⟩
  have hAux : ∀ {l : List Nat} {x y : Nat} {ys : List Nat},
      l.Pairwise (· < ·) → (x :: ys).Sublist l → y ∈ ys → x < y := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hs; cases hs
    | cons a as ih =>
      intro x y ys hPw hs hy
      obtain ⟨hLt, hPwAs⟩ := List.pairwise_cons.mp hPw
      cases hs with
      | cons _ hs' => exact ih hPwAs hs' hy
      | cons_cons _ hs' => exact hLt y (hs'.subset hy)
  exact hAux (List.pairwise_lt_range) hMap hInM

theorem preScalarBoxStep_of_order_lt {s : ResidentLinker.Step}
    (hIn : s ∈ fullPolicySteps) (hLt : stepOrder s < 15) : PreScalarBoxStep s := by
  change s ∈ ([.getTag, .isShared, .getObjTagNatAvailable, .readProjections, .allocator,
      .closureProjections, .closureMatches, .constructors, .immediateNaturals,
      .partialApplications, .setters, .increments, .releases, .tagSetters,
      .cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
      .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
      .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
      .natShiftAvailable, .platformAvailable, .usizeAvailable,
      .stringOperationsAvailable, .hashAvailable, .nameAvailable,
      .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] :
      List ResidentLinker.Step) at hIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
  rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (simp [PreScalarBoxStep]; done) | (dsimp only [stepOrder] at hLt; omega)

theorem beforeString_cases_of_order_lt {s : ResidentLinker.Step}
    (hIn : s ∈ fullPolicySteps) (hLt : stepOrder s < 27) :
    PreScalarBoxStep s ∨ s = .scalarBoxesAvailable ∨ BetweenScalarAndString s := by
  change s ∈ ([.getTag, .isShared, .getObjTagNatAvailable, .readProjections, .allocator,
      .closureProjections, .closureMatches, .constructors, .immediateNaturals,
      .partialApplications, .setters, .increments, .releases, .tagSetters,
      .cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
      .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
      .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
      .natShiftAvailable, .platformAvailable, .usizeAvailable,
      .stringOperationsAvailable, .hashAvailable, .nameAvailable,
      .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] :
      List ResidentLinker.Step) at hIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
  rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (left; simp [PreScalarBoxStep]; done)
    | (right; left; rfl)
    | (right; right; simp [BetweenScalarAndString]; done)
    | (dsimp only [stepOrder] at hLt; omega)

theorem preScalarBoxStep_of_sublist_mem {s : ResidentLinker.Step}
    {ss : List ResidentLinker.Step}
    (hSub : (s :: ss).Sublist fullPolicySteps)
    (hIn : ResidentLinker.Step.scalarBoxesAvailable ∈ ss) :
    PreScalarBoxStep s :=
  preScalarBoxStep_of_order_lt (hSub.subset (List.mem_cons_self ..))
    (sublist_order_lt hSub hIn)

theorem no_step_after_tail {s : ResidentLinker.Step} {ss : List ResidentLinker.Step}
    (hSub : (s :: ss).Sublist fullPolicySteps) (hTail : isTailCallStep s = true) :
    ∀ t ∈ ss, False := by
  intro t ht
  have hLt := sublist_order_lt hSub ht
  have hIn := hSub.subset (List.mem_cons_self ..)
  have hInT := hSub.subset (List.mem_cons_of_mem _ ht)
  have hLeT : stepOrder t < 33 := by
    have hM : stepOrder t ∈ List.range 33 := by
      rw [← fullPolicySteps_order_strict]; exact List.mem_map.mpr ⟨t, hInT, rfl⟩
    exact List.mem_range.mp hM
  have hS32 : stepOrder s = 32 := by
    change s ∈ ([.getTag, .isShared, .getObjTagNatAvailable, .readProjections, .allocator,
        .closureProjections, .closureMatches, .constructors, .immediateNaturals,
        .partialApplications, .setters, .increments, .releases, .tagSetters,
        .cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
        .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
        .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
        .natShiftAvailable, .platformAvailable, .usizeAvailable,
        .stringOperationsAvailable, .hashAvailable, .nameAvailable,
        .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] :
        List ResidentLinker.Step) at hIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (simp [isTailCallStep] at hTail)
  omega


/-- Every step of `fullPolicySteps` strictly preceding `.stringOperationsAvailable` (`stepOrder s < 27`)
preserves `NoCell target` for any non-flat external declaration `target`. -/
theorem beforeStringStep_preserves_noCell {target : Name}
    (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target)
    {s : ResidentLinker.Step} (hIn : s ∈ fullPolicySteps) (hLt : stepOrder s < 27)
    {m out : FwModule} (h : NoCell target m) (ok : applyStep false s m = .ok out) :
    NoCell target out := by
  rcases beforeString_cases_of_order_lt hIn hLt with hPre | rfl | hBet
  · exact preScalarBoxStep_preserves_noCell hNotFlat hPre h ok
  · exact scalarBoxesAvailable_preserves_noCell hNotFlat h ok
  · exact betweenScalarAndString_preserves_noCell hNotFlat hBet h ok

/-! ## Section 5: Probe Modules, Multi-Step Chains, and Persistent Rewrite Plans -/
theorem probeModule_preserves_noCell {target : Name} {m : FwModule} (h : NoCell target m) :
    NoCell target (probeModule m) := by
  refine ⟨h.1, fun g hg => ?_⟩
  rcases Array.mem_push.mp hg with hSkel | rfl
  · obtain ⟨f, _, rfl⟩ := Array.mem_map.mp hSkel
    exact .inr (by simp [Calls])
  · right
    have hWalk : ∀ (xs : List (CallTarget × Nat)),
        (∀ p ∈ xs, p.1 ≠ .declaration target) →
        Calls (· ≠ target)
          (xs.map fun (t, i) => Instruction.block (rewriteProbeLabel i) [.call t]) (fun _ => True) := by
      intro xs
      induction xs with
      | nil => intro _; simp [Calls]
      | cons p ps ih =>
        intro hNe
        simp only [List.map_cons, Calls, CallsOne, and_true]
        refine ⟨?_, ih fun q hq => hNe q (List.mem_cons_of_mem _ hq)⟩
        cases hT : p.1 with
        | runtime _ => simp [CallsOne]
        | declaration nm =>
          simp only [CallsOne]
          intro hEq
          exact hNe p (List.mem_cons_self ..) (by rw [hT, hEq])
    refine hWalk _ fun p hp => ?_
    have hMem : p.1 ∈ (planTargets m).toList := by
      have : ∀ {α : Type} (l : List α) (k : Nat) (q : α × Nat),
          q ∈ l.zipIdx k → q.1 ∈ l := by
        intro α l
        induction l with
        | nil => intro _ _ hq; simp at hq
        | cons a as iha =>
          intro k q hq
          simp only [List.zipIdx_cons, List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (iha (k + 1) q hq')
      exact this _ 0 p hp
    intro hEq
    rw [hEq] at hMem
    have hArr : CallTarget.declaration target ∈ planTargets m :=
      Array.mem_toList_iff.mp hMem
    unfold planTargets at hArr
    rcases Array.mem_append.mp hArr with hRun | hDecl
    · obtain ⟨_, _, hc⟩ := Array.mem_map.mp hRun; cases hc
    · obtain ⟨nm, hFilt, hDecEq⟩ := Array.mem_map.mp hDecl
      injection hDecEq with hNm; subst nm
      have hFM := (Array.mem_filter.mp hFilt).1
      obtain ⟨imp, hImp, hDeclOpt⟩ := Array.mem_filterMap.mp hFM
      have hTrue : m.imports.any (·.declaration? == some target) = true :=
        Array.any_eq_true'.mpr ⟨imp, hImp, by simp [hDeclOpt]⟩
      have hFalse := h.1
      rw [hTrue] at hFalse
      exact Bool.false_ne_true hFalse.symm

private theorem rewriteInstructionsBatch_preserves_hasNonBlockNonCall (plan : RewritePlan) :
    ∀ (ins : List Ins), HasNonBlockNonCall ins →
      HasNonBlockNonCall (rewriteInstructionsBatch plan ins) := by
  intro ins ⟨k, hk, htc⟩
  induction ins with
  | nil => cases hk
  | cons hd tl ih =>
    rw [rewriteInstructionsBatch, List.flatMap_cons]
    rcases List.mem_cons.mp hk with rfl | htl
    · cases k with
      | ret => exact ⟨.ret, by simp [rewriteInstructionBatch], trivial⟩
      | unreachable => exact ⟨.unreachable, by simp [rewriteInstructionBatch], trivial⟩
      | br l => exact ⟨.br l, by simp [rewriteInstructionBatch], trivial⟩
      | localSet v => exact ⟨.localSet v, by simp [rewriteInstructionBatch], trivial⟩
      | loop l b =>
        exact ⟨.loop l (rewriteInstructionsBatch plan b), by simp [rewriteInstructionBatch], trivial⟩
      | ifElse a b =>
        exact ⟨.ifElse (rewriteInstructionsBatch plan a) (rewriteInstructionsBatch plan b),
          by simp [rewriteInstructionBatch], trivial⟩
      | _ => exact htc.elim
    · obtain ⟨x, hx, hxb⟩ := ih htl
      rw [rewriteInstructionsBatch] at hx
      exact ⟨x, List.mem_append_right _ hx, hxb⟩

mutual
private theorem rewriteInstructionsBatch_preserves_calls {target : Name} (plan : RewritePlan)
    (hPlan : ∀ t, t ≠ .declaration target →
      Calls (· ≠ target) (FirTalos.Linker.planCode plan t) (fun _ => True)) :
    ∀ (ins : List Ins), Calls (· ≠ target) ins (fun _ => True) →
      Calls (· ≠ target) (rewriteInstructionsBatch plan ins) (fun _ => True)
  | [], _ => by simp [rewriteInstructionsBatch, Calls]
  | i :: is, hc => by
    rw [Calls] at hc
    rw [rewriteInstructionsBatch, List.flatMap_cons, calls_append_iff, ← rewriteInstructionsBatch]
    exact ⟨rewriteInstructionBatchOne_preserves_calls plan hPlan i hc.1,
      rewriteInstructionsBatch_preserves_calls plan hPlan is hc.2⟩
termination_by ins => sizeOf ins

private theorem rewriteInstructionBatchOne_preserves_calls {target : Name} (plan : RewritePlan)
    (hPlan : ∀ t, t ≠ .declaration target →
      Calls (· ≠ target) (FirTalos.Linker.planCode plan t) (fun _ => True)) :
    ∀ (i : Ins), CallsOne (· ≠ target) i (fun _ => True) →
      Calls (· ≠ target) (rewriteInstructionBatch plan i) (fun _ => True)
  | i, hc => by
    cases i with
    | call t =>
      have hNe : t ≠ .declaration target := by
        cases t with
        | runtime _ => intro h; cases h
        | declaration n => rw [CallsOne] at hc; intro h; exact hc (CallTarget.declaration.inj h)
      exact hPlan t hNe
    | block l b =>
      rw [CallsOne] at hc
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact rewriteInstructionsBatch_preserves_calls plan hPlan b hc
    | loop l b =>
      rw [CallsOne] at hc
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact rewriteInstructionsBatch_preserves_calls plan hPlan b hc
    | ifElse a b =>
      rw [CallsOne] at hc
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact ⟨rewriteInstructionsBatch_preserves_calls plan hPlan a hc.1,
        rewriteInstructionsBatch_preserves_calls plan hPlan b hc.2⟩
    | _ => simp [rewriteInstructionBatch, Calls, CallsOne]
termination_by i => sizeOf i
end

mutual
private theorem rewriteInstructionsBatch_calls_all {target : Name} (plan : RewritePlan)
    (hPlan : ∀ t, Calls (· ≠ target) (FirTalos.Linker.planCode plan t) (fun _ => True)) :
    ∀ (ins : List Ins),
      Calls (· ≠ target) (rewriteInstructionsBatch plan ins) (fun _ => True)
  | [] => by simp [rewriteInstructionsBatch, Calls]
  | i :: is => by
    rw [rewriteInstructionsBatch, List.flatMap_cons, calls_append_iff, ← rewriteInstructionsBatch]
    exact ⟨rewriteInstructionBatchOne_calls_all plan hPlan i,
      rewriteInstructionsBatch_calls_all plan hPlan is⟩
termination_by ins => sizeOf ins

private theorem rewriteInstructionBatchOne_calls_all {target : Name} (plan : RewritePlan)
    (hPlan : ∀ t, Calls (· ≠ target) (FirTalos.Linker.planCode plan t) (fun _ => True)) :
    ∀ (i : Ins),
      Calls (· ≠ target) (rewriteInstructionBatch plan i) (fun _ => True)
  | .call t => hPlan t
  | .block l b => by
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact rewriteInstructionsBatch_calls_all plan hPlan b
  | .loop l b => by
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact rewriteInstructionsBatch_calls_all plan hPlan b
  | .ifElse a b => by
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact ⟨rewriteInstructionsBatch_calls_all plan hPlan a,
        rewriteInstructionsBatch_calls_all plan hPlan b⟩
  | i => by
      cases i <;> first
        | exact hPlan _
        | (simp only [rewriteInstructionBatch, Calls, CallsOne, and_true];
           exact rewriteInstructionsBatch_calls_all plan hPlan _)
        | (simp only [rewriteInstructionBatch, Calls, CallsOne, and_true];
           exact ⟨rewriteInstructionsBatch_calls_all plan hPlan _,
             rewriteInstructionsBatch_calls_all plan hPlan _⟩)
        | simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
termination_by i => sizeOf i
end


theorem probeModule_preserves_import {target : Name} {m : FwModule}
    (h : HasExtImport target m) :
    HasExtImport target (probeModule m) := h

theorem applySteps_preserves_import {target : Name} {P : ResidentLinker.Step → Prop}
    (hKeep : ∀ {s}, P s → ∀ {m out}, HasExtImport target m → applyStep false s m = .ok out →
      HasExtImport target out)
    {steps : List ResidentLinker.Step} (hP : ∀ s ∈ steps, P s) {m out : FwModule}
    (h : HasExtImport target m) (ok : applySteps false steps m = .ok out) :
    HasExtImport target out := by
  induction steps generalizing m with
  | nil => rw [applySteps] at ok; cases ok; exact h
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := bind_ok ok
    exact ih (fun t ht => hP t (List.mem_cons_of_mem _ ht))
      (hKeep (hP s (List.mem_cons_self ..)) h h1) h2

theorem applySteps_preserves_noCell {target : Name} {P : ResidentLinker.Step → Prop}
    (hPres : ∀ {s}, P s → ∀ {m out}, NoCell target m → applyStep false s m = .ok out →
      NoCell target out)
    {steps : List ResidentLinker.Step} (hP : ∀ s ∈ steps, P s)
    {m out : FwModule} (h : NoCell target m) (ok : applySteps false steps m = .ok out) :
    NoCell target out := by
  induction steps generalizing m with
  | nil => rw [applySteps] at ok; cases ok; exact h
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := bind_ok ok
    exact ih (fun t ht => hP t (List.mem_cons_of_mem _ ht))
      (hPres (hP s (List.mem_cons_self ..)) h h1) h2

theorem applySteps_produces_noCell {target : Name} {ownerStep : ResidentLinker.Step}
    {P : ResidentLinker.Step → Prop}
    (hPres : ∀ {s}, P s → ∀ {m out}, NoCell target m → applyStep false s m = .ok out →
      NoCell target out)
    (hProd : ∀ {m out}, applyStep false ownerStep m = .ok out → NoCell target out)
    {steps : List ResidentLinker.Step} (hP : ∀ s ∈ steps, P s)
    (hHasOwner : ownerStep ∈ steps)
    {m out : FwModule} (ok : applySteps false steps m = .ok out) :
    NoCell target out := by
  induction steps generalizing m with
  | nil => cases hHasOwner
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := bind_ok ok
    rcases List.mem_cons.mp hHasOwner with rfl | hInTail
    · exact applySteps_preserves_noCell hPres (fun t ht => hP t (List.mem_cons_of_mem _ ht))
        (hProd h1) h2
    · exact ih (fun t ht => hP t (List.mem_cons_of_mem _ ht)) hInTail h2

theorem applyPersistentPlan_preserves_import {target : Name} {P : ResidentLinker.Step → Prop}
    (hKeep : ∀ {s}, P s → ∀ {m out}, HasExtImport target m → applyStep false s m = .ok out →
      HasExtImport target out)
    {xs : Array ResidentLinker.Step} (hP : ∀ s ∈ xs.toList, P s) {m out : FwModule}
    (h : HasExtImport target m) (ok : applyPersistentPlan xs m = .ok out) :
    HasExtImport target out := by
  unfold applyPersistentPlan at ok
  split at ok
  · cases ok; exact h
  · extract_lets exts targets probe skeletons prefixSize empty sites k₁ at ok
    split at ok
    · cases ok
    · simp only [k₁] at ok
      obtain ⟨p, hp, ok⟩ := bind_ok ok
      have hp' : applySteps false xs.toList (probeModule m) = .ok p := hp
      have hP' : HasExtImport target p :=
        applySteps_preserves_import hKeep hP (probeModule_preserves_import h) hp'
      refine (show Post (HasExtImport target) _ from ?_) out ok
      post
      exact hasExtImport_of_runtime_filter hP' _

private theorem applyPersistentPlan_probe_planCalls {target : Name} {xs : Array ResidentLinker.Step}
    (hLight : ∀ s ∈ xs.toList, isTailCallStep s = false)
    {m out p : FwModule} {plan : RewritePlan}
    (r : PlanResult xs m out p plan) (hP : NoCell target p) :
    ∀ t, t ≠ .declaration target →
      Calls (· ≠ target) (FirTalos.Linker.planCode plan t) (fun _ => True) := by
  intro t hNe
  rcases r.code t with hId | ⟨i, l, _, hBodyAt⟩
  · rw [hId]
    cases t with
    | runtime _ => simp [Calls, CallsOne]
    | declaration nm =>
      simp only [Calls, CallsOne, and_true]
      intro hEq; exact hNe (congrArg CallTarget.declaration hEq)
  · have hLt : m.functions.size < p.functions.size := by have := r.size; omega
    have hProbeMem : p.functions[m.functions.size]! ∈ p.functions := by
      simp [hLt]
    have hProbeSafe := hP.2 _ hProbeMem
    have hCellsProbe : Cells (p.functions[m.functions.size]!) := by
      have hStepTr := steps_track (W := fun _ => False) xs.toList
        (fun s hs => ⟨hLight s hs, fun _ x => x.elim⟩) (probeModule m) p r.steps
      have hAt0 : (probeModule m).functions[m.functions.size]? = some {
          name := rewriteProbeName, params := #[], results := #[], locals := #[]
          body := (planTargets m).toList.zipIdx.map fun (t, i) =>
            Instruction.block (rewriteProbeLabel i) [.call t] } := by
        unfold probeModule
        simpa [Array.size_map] using Array.getElem?_push_size (xs := m.functions.map _)
      obtain ⟨g, hAtG, hLink⟩ := hStepTr m.functions.size _ hAt0
      have hCells0 : Cells {
          name := rewriteProbeName, params := #[], results := #[], locals := #[]
          body := (planTargets m).toList.zipIdx.map fun (t, i) =>
            Instruction.block (rewriteProbeLabel i) [.call t] } :=
        ⟨by show rewriteProbeName ≠ _; decide +kernel, fun ins hins => by
          obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hins
          exact ⟨_, _, rfl⟩⟩
      have hEqG : p.functions[m.functions.size]! = g := by
        rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left hLt]
        have h1 : p.functions[m.functions.size]? = some p.functions[m.functions.size] :=
          Array.getElem?_eq_getElem hLt
        exact Option.some.inj (h1.symm.trans hAtG)
      rw [hEqG]
      exact (hLink.cells hCells0).cells
    rcases hProbeSafe with ⟨ins, hins, htc⟩ | hCalls
    · obtain ⟨l', b', rfl⟩ := hCellsProbe.blocks ins hins
      exact htc.elim
    · have hMemB : Instruction.block l (FirTalos.Linker.planCode plan t) ∈
          (p.functions[m.functions.size]!).body := List.mem_of_getElem? hBodyAt
      have hWalk : ∀ (ys : List Ins), Calls (· ≠ target) ys (fun _ => True) →
          ∀ y ∈ ys, CallsOne (· ≠ target) y (fun _ => True) := by
        intro ys
        induction ys with
        | nil => intro _ _ hm; cases hm
        | cons hd tl ih =>
          intro hc y hm
          rw [Calls] at hc
          rcases List.mem_cons.mp hm with rfl | htl
          · exact hc.1
          · exact ih hc.2 y htl
      have hOne := hWalk _ hCalls _ hMemB
      rw [CallsOne] at hOne
      exact hOne

theorem applyPersistentPlan_preserves_noCell {target : Name} {P : ResidentLinker.Step → Prop}
    (hPres : ∀ {s}, P s → ∀ {m out}, NoCell target m → applyStep false s m = .ok out →
      NoCell target out)
    {xs : Array ResidentLinker.Step}
    (hStep : ∀ s ∈ xs.toList, P s)
    (hLight : ∀ s ∈ xs.toList, isTailCallStep s = false)
    {m out : FwModule} (h : NoCell target m) (ok : applyPersistentPlan xs m = .ok out) :
    NoCell target out := by
  rcases persistentPlan xs m out ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact h
  · have hP : NoCell target p :=
      applySteps_preserves_noCell hPres hStep (probeModule_preserves_noCell h) r.steps
    have hImpOut : out.imports.any (·.declaration? == some target) = false := by
      unfold applyPersistentPlan at ok
      split at ok
      · cases ok; exact h.1
      · extract_lets exts targets probe skeletons prefixSize empty sites k₁ at ok
        split at ok
        · cases ok
        · simp only [k₁] at ok
          obtain ⟨p', hp', ok⟩ := bind_ok ok
          have hP' : NoCell target p' :=
            applySteps_preserves_noCell hPres hStep (probeModule_preserves_noCell h) hp'
          refine (show Post (fun o : FwModule =>
              o.imports.any (·.declaration? == some target) = false) _ from ?_) out ok
          post
          exact noExtImport_of_runtime_filter hP'.1 _
    have hPlanCalls := applyPersistentPlan_probe_planCalls hLight r hP
    obtain ⟨fs, hMapM, hSplit⟩ := r.functions
    refine ⟨hImpOut, fun g hg => ?_⟩
    rw [hSplit] at hg
    rcases Array.mem_append.mp hg with hFs | hExt
    · have hFsSafe : ∀ f ∈ fs, SafeFn target f := by
        refine arrayMapM_forall (fun f hf g' hg' => ?_) hMapM
        unfold rewriteFunctionBatch at hg'
        obtain ⟨f1, hRes, hg'⟩ := bind_ok hg'
        have hBodyEq : f1.body = f.body := by
          have hP' : Post (fun g0 : FwFunction => g0.body =
              (ResidentCallSite.refineFunctionLocals (RewritePlan.callSiteRewrites plan) f).body)
              (ResidentCallSite.reserveLocals (RewritePlan.callSiteRewrites plan)
                (ResidentCallSite.refineFunctionLocals (RewritePlan.callSiteRewrites plan) f)) := by
            unfold ResidentCallSite.reserveLocals; post
          exact (hP' f1 (mapError_ok hRes)).trans
            ((FirTalos.Linker.refineLocals_keeps _ f).body.trans (FirTalos.Linker.subst_keep _))
        have hSafe1 : SafeFn target f1 := by
          rcases h.2 f hf with hNB | hC
          · exact .inl (hBodyEq ▸ hNB)
          · exact .inr (hBodyEq ▸ hC)
        split at hg'
        · cases hg'; exact hSafe1
        · cases hg'
          rcases h.2 f hf with hNB | hCalls
          · exact .inl (rewriteInstructionsBatch_preserves_hasNonBlockNonCall plan f1.body (hBodyEq ▸ hNB))
          · exact .inr (rewriteInstructionsBatch_preserves_calls plan hPlanCalls f1.body (hBodyEq ▸ hCalls))
      exact hFsSafe g hFs
    · obtain ⟨i, hi, rfl⟩ := Array.mem_extract_iff_getElem.mp hExt
      exact hP.2 _ (Array.getElem_mem _)

theorem applyPersistentPlan_produces_noCell {target : Name} {ownerStep : ResidentLinker.Step}
    {P : ResidentLinker.Step → Prop}
    (hPres : ∀ {s}, P s → ∀ {m out}, NoCell target m → applyStep false s m = .ok out →
      NoCell target out)
    (hProd : ∀ {m out}, applyStep false ownerStep m = .ok out → NoCell target out)
    {xs : Array ResidentLinker.Step}
    (hStep : ∀ s ∈ xs.toList, P s)
    (hLight : ∀ s ∈ xs.toList, isTailCallStep s = false)
    (hHasOwner : ownerStep ∈ xs.toList)
    {m out : FwModule} (h : HasExtImport target m)
    (hNoDef : ∀ f ∈ m.functions, f.name ≠ target)
    (ok : applyPersistentPlan xs m = .ok out) :
    NoCell target out := by
  unfold applyPersistentPlan at ok
  split at ok
  · rename_i hEmp
    rw [Array.isEmpty_iff.mp hEmp] at hHasOwner; cases hHasOwner
  · extract_lets exts targets probe skeletons prefixSize empty sites k₁ at ok
    split at ok
    · cases ok
    · simp only [k₁] at ok
      obtain ⟨p, hp, ok⟩ := bind_ok ok
      have sk : skeletons.size = m.functions.size := by simp [skeletons]
      split at ok
      case isFalse => cases ok
      next large =>
      obtain ⟨_, _, ok⟩ := bind_ok ok
      split at ok
      case isFalse => cases ok
      next shape =>
      obtain ⟨table, hLoop, ok⟩ := bind_ok ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      obtain ⟨fs, hMapM, ok⟩ := bind_ok ok
      cases ok
      have hP : NoCell target p :=
        applySteps_produces_noCell hPres hProd hStep hHasOwner hp
      have hImpOut : ((Fir.Wasm.collectRuntimeOps (fs ++ p.functions.extract prefixSize)).mapIdx
          Fir.Wasm.runtimeImport ++ p.imports.filter (·.operation?.isNone)).any
          (·.declaration? == some target) = false :=
        noExtImport_of_runtime_filter hP.1 _
      have hLt : skeletons.size < p.functions.size := by simp only [prefixSize] at large; omega
      have hProbeMem : p.functions[skeletons.size]! ∈ p.functions := by
        simp [hLt]
      have hCellsProbe : Cells (p.functions[skeletons.size]!) := by
        have hStepTr := steps_track (W := fun _ => False) xs.toList
          (fun s hs => ⟨hLight s hs, fun _ x => x.elim⟩) (probeModule m) p hp
        have hAt0 : (probeModule m).functions[skeletons.size]? = some {
            name := rewriteProbeName, params := #[], results := #[], locals := #[]
            body := (planTargets m).toList.zipIdx.map fun (t, i) =>
              Instruction.block (rewriteProbeLabel i) [.call t] } := by
          unfold probeModule
          simpa [sk, Array.size_map] using Array.getElem?_push_size (xs := m.functions.map _)
        obtain ⟨g, hAtG, hLink⟩ := hStepTr skeletons.size _ hAt0
        have hCells0 : Cells {
            name := rewriteProbeName, params := #[], results := #[], locals := #[]
            body := (planTargets m).toList.zipIdx.map fun (t, i) =>
              Instruction.block (rewriteProbeLabel i) [.call t] } :=
          ⟨by show rewriteProbeName ≠ _; decide +kernel, fun ins hins => by
            obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hins
            exact ⟨_, _, rfl⟩⟩
        have hEqG : p.functions[skeletons.size]! = g := by
          rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left hLt]
          have h1 : p.functions[skeletons.size]? = some p.functions[skeletons.size] :=
            Array.getElem?_eq_getElem hLt
          exact Option.some.inj (h1.symm.trans hAtG)
        rw [hEqG]
        exact (hLink.cells hCells0).cells
      have hProbeCalls : Calls (· ≠ target) (p.functions[skeletons.size]!).body (fun _ => True) := by
        rcases hP.2 _ hProbeMem with ⟨ins, hins, htc⟩ | hCalls
        · obtain ⟨l', b', rfl⟩ := hCellsProbe.blocks ins hins
          exact htc.elim
        · exact hCalls
      have hWalkProbe : ∀ {l : FVarId} {body : List Ins},
          Fir.Wasm.Instruction.block l body ∈ (p.functions[skeletons.size]!).body →
          Calls (· ≠ target) body (fun _ => True) := by
        intro l body hMem
        have hWalk : ∀ (ys : List Ins), Calls (· ≠ target) ys (fun _ => True) →
            ∀ y ∈ ys, CallsOne (· ≠ target) y (fun _ => True) := by
          intro ys
          induction ys with
          | nil => intro _ _ hm; cases hm
          | cons hd tl ih =>
            intro hc y hm
            rw [Calls] at hc
            rcases List.mem_cons.mp hm with rfl | htl
            · exact hc.1
            · exact ih hc.2 y htl
        have hOne := hWalk _ hProbeCalls _ hMem
        rw [CallsOne] at hOne
        exact hOne
      have hLenEq : (p.functions[skeletons.size]!).body.length = targets.size := by
        simp only [Bool.and_eq_true] at shape
        exact beq_iff_eq.mp shape.2
      obtain ⟨imp, hImpMem, hImpKey⟩ := h
      have hInTargets : CallTarget.declaration target ∈ targets := by
        change CallTarget.declaration target ∈ planTargets m
        unfold planTargets
        refine Array.mem_append_right _ ?_
        refine Array.mem_map.mpr ⟨target, ?_, rfl⟩
        refine Array.mem_filter.mpr ⟨?_, ?_⟩
        · exact Array.mem_filterMap.mpr ⟨imp, hImpMem, by simp [Fir.Wasm.Import.declaration?, hImpKey]⟩
        · rw [Bool.not_eq_true', Array.any_eq_false']
          intro f hf hEq; exact hNoDef f hf (beq_iff_eq.mp hEq)
      have hTableInv :
          (∀ t body, table.get? t = some body → Calls (· ≠ target) body (fun _ => True)) ∧
          (∃ body, table.get? (.declaration target) = some body) := by
        rw [← Array.forIn_toList] at hLoop
        have hInv := FirTalos.Linker.forIn_inv
          (Inv := fun (acc : Std.HashMap CallTarget (List Ins)) =>
            ∀ t body, acc.get? t = some body → Calls (· ≠ target) body (fun _ => True))
          _ _ empty table (fun ⟨⟨t, ins⟩, idx⟩ hMem acc r hStep1 hAcc => by
            have hAt := Array.mem_zipIdx_iff_getElem?.mp (Array.mem_toList_iff.mp hMem)
            have hZip := Array.getElem?_zip_eq_some.mp hAt
            have hInsMem : ins ∈ (p.functions[skeletons.size]!).body := by
              have hArrMem : ins ∈ (p.functions[skeletons.size]!).body.toArray :=
                Array.mem_of_getElem? hZip.2
              exact List.mem_toArray.mp hArrMem
            dsimp only at hStep1
            cases ins with
            | block l body =>
              dsimp only at hStep1
              split at hStep1
              · have hBodyCalls := hWalkProbe hInsMem
                have hAccIns : ∀ t' b', (acc.insert t body).get? t' = some b' →
                    Calls (· ≠ target) b' (fun _ => True) := by
                  intro t' b' hG
                  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
                  split at hG
                  · injection hG with hEq; subst hEq; exact hBodyCalls
                  · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc t' b' hG
                cases body with
                | nil =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hStep1
                  cases hStep1; exact ⟨_, rfl, hAccIns⟩
                | cons hd tl =>
                  cases hd with
                  | call callee =>
                    cases tl with
                    | nil =>
                      cases hEqC : (callee == t) with
                      | true =>
                        simp only [hEqC, ↓reduceIte] at hStep1
                        cases hStep1; exact ⟨_, rfl, hAcc⟩
                      | false =>
                        simp only [hEqC, Bool.false_eq_true, ↓reduceIte] at hStep1
                        cases hStep1; exact ⟨_, rfl, hAccIns⟩
                    | cons _ _ =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hStep1
                      cases hStep1; exact ⟨_, rfl, hAccIns⟩
                  | _ =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hStep1
                    cases hStep1; exact ⟨_, rfl, hAccIns⟩
              · cases hStep1
            | _ => cases hStep1) hLoop (fun _ _ hG => by simp [empty] at hG)
        have hEx : ∃ body, table.get? (.declaration target) = some body := by
          have hVisit : ∀ {step : ((CallTarget × Ins) × Nat) → Std.HashMap CallTarget (List Ins) →
                Except Source.CompileError (ForInStep (Std.HashMap CallTarget (List Ins)))}
              (zs : List ((CallTarget × Ins) × Nat))
              (acc : Std.HashMap CallTarget (List Ins)),
              (∀ x ∈ zs, ∀ (s0 : Std.HashMap CallTarget (List Ins)) r,
                step x s0 = .ok r →
                ∃ s1, r = ForInStep.yield s1 ∧
                  ((∃ b, s0.get? (.declaration target) = some b) ∨ x.1.1 = .declaration target →
                    ∃ b, s1.get? (.declaration target) = some b)) →
              forIn (m := Except Source.CompileError) zs acc step = .ok table →
              (∃ body, acc.get? (.declaration target) = some body) ∨
                (∃ x ∈ zs, x.1.1 = .declaration target) →
              ∃ body, table.get? (.declaration target) = some body := by
            intro step zs
            induction zs with
            | nil => intro acc _ hOk hOr; cases hOk; exact hOr.elim id (fun ⟨_, hm, _⟩ => nomatch hm)
            | cons hd tl ih =>
              intro acc hStepAll hOk hOr
              rw [List.forIn_cons] at hOk
              obtain ⟨stepRes, h1, h2⟩ := bind_ok hOk
              obtain ⟨s1, rfl, hAdv⟩ := hStepAll hd (List.mem_cons_self ..) acc stepRes h1
              refine ih s1 (fun x hx => hStepAll x (List.mem_cons_of_mem _ hx)) h2 ?_
              rcases hOr with hOld | ⟨x, hx, hxEq⟩
              · exact .inl (hAdv (.inl hOld))
              · rcases List.mem_cons.mp hx with rfl | hxtl
                · exact .inl (hAdv (.inr hxEq))
                · exact .inr ⟨x, hxtl, hxEq⟩
          refine hVisit _ empty ?_ hLoop (.inr ?_)
          · rintro ⟨⟨t, ins⟩, idx⟩ hMem acc r h1
            have hAt := Array.mem_zipIdx_iff_getElem?.mp (Array.mem_toList_iff.mp hMem)
            have hZip := Array.getElem?_zip_eq_some.mp hAt
            have hInsMem : ins ∈ (p.functions[skeletons.size]!).body :=
              List.mem_toArray.mp (Array.mem_of_getElem? hZip.2)
            dsimp only at h1
            cases ins with
            | block l body =>
              dsimp only at h1
              split at h1
              · have hBodyCalls := hWalkProbe hInsMem
                have hInsOk : (∃ b, acc.get? (.declaration target) = some b) ∨
                    t = .declaration target →
                    ∃ b, (acc.insert t body).get? (.declaration target) = some b := by
                  intro hOr
                  by_cases hTEq : t = .declaration target
                  · subst hTEq; refine ⟨body, ?_⟩
                    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]; simp
                  · rcases hOr with ⟨b0, hb0⟩ | hEq
                    · refine ⟨b0, ?_⟩
                      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
                      simp [beq_iff_eq, hTEq, ← Std.HashMap.get?_eq_getElem?, hb0]
                    · exact absurd hEq hTEq
                cases body with
                | nil =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h1
                  cases h1; exact ⟨_, rfl, hInsOk⟩
                | cons hdB tlB =>
                  cases hdB with
                  | call callee =>
                    cases tlB with
                    | nil =>
                      cases hEqC : (callee == t) with
                      | true =>
                        simp only [hEqC, ↓reduceIte] at h1
                        cases h1
                        refine ⟨acc, rfl, fun hOr => hOr.elim id fun hTEq => ?_⟩
                        subst hTEq
                        have hCEq : callee = .declaration target := beq_iff_eq.mp hEqC
                        subst hCEq
                        simp [Calls, CallsOne] at hBodyCalls
                      | false =>
                        simp only [hEqC, Bool.false_eq_true, ↓reduceIte] at h1
                        cases h1; exact ⟨_, rfl, hInsOk⟩
                    | cons _ _ =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h1
                      cases h1; exact ⟨_, rfl, hInsOk⟩
                  | _ =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h1
                    cases h1; exact ⟨_, rfl, hInsOk⟩
              · exact (Post.throwBind (P := fun _ => False) r h1).elim
            | _ => exact (Post.throwBind (P := fun _ => False) r h1).elim
          · obtain ⟨i, hi, hAtI⟩ := Array.mem_iff_getElem.mp hInTargets
            have hiB : i < (p.functions[skeletons.size]!).body.toArray.size := by simpa [hLenEq] using hi
            refine ⟨((targets[i], (p.functions[skeletons.size]!).body.toArray[i]), i), ?_, hAtI⟩
            rw [Array.mem_toList_iff, Array.mem_zipIdx_iff_getElem?, Array.getElem?_zip_eq_some]
            exact ⟨Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hiB⟩
        exact ⟨hInv, hEx⟩
      have hPlanCallsAll : ∀ t, Calls (· ≠ target)
          (FirTalos.Linker.planCode (RewritePlan.mk table sites) t)
          (fun _ => True) := by
        intro t
        unfold FirTalos.Linker.planCode rewriteInstructionBatch
        dsimp only
        cases hG : table.get? t with
        | some body =>
          have hEqD : table.getD t [.call t] = body := by
            rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hG]; rfl
          rw [hEqD]; exact hTableInv.1 t body hG
        | none =>
          have hEqD : table.getD t [.call t] = [.call t] := by
            rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hG]; rfl
          rw [hEqD]
          cases t with
          | runtime _ => simp [Calls, CallsOne]
          | declaration nm =>
            simp only [Calls, CallsOne, and_true]
            intro hEq; subst hEq
            obtain ⟨b0, hb0⟩ := hTableInv.2
            rw [hb0] at hG; cases hG
      refine ⟨hImpOut, fun g hg => ?_⟩
      rcases Array.mem_append.mp hg with hFs | hExt
      · have hFsSafe : ∀ f ∈ fs, SafeFn target f := by
          refine arrayMapM_forall (fun f hf g' hg' => ?_) hMapM
          unfold rewriteFunctionBatch at hg'
          obtain ⟨f1, _, hg'⟩ := bind_ok hg'
          split at hg'
          · rename_i hEmpRws
            obtain ⟨b0, hb0⟩ := hTableInv.2
            have hFalse : table.isEmpty = false := by
              rw [Std.HashMap.isEmpty_eq_false_iff_exists_mem]
              exact ⟨.declaration target,
                Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.HashMap.get?_eq_getElem?, hb0]; rfl)⟩
            rw [hFalse] at hEmpRws; cases hEmpRws
          · cases hg'
            exact .inr (rewriteInstructionsBatch_calls_all (RewritePlan.mk table sites) hPlanCallsAll f1.body)
        exact hFsSafe g hFs
      · obtain ⟨i, hi, rfl⟩ := Array.mem_extract_iff_getElem.mp hExt
        exact hP.2 _ (Array.getElem_mem _)

theorem growth_preserves_noDef {target : Name}
    (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target)
    {a b : Array FwFunction}
    (hG : FirTalos.Binary.ExternalNames.Growth a b) (hNo : ∀ f ∈ a, f.name ≠ target) :
    ∀ g ∈ b, g.name ≠ target := by
  intro g hg hEq
  rcases hG g hg with ⟨f, hf, hNm⟩ | hFlat
  · exact hNo f hf (hNm.symm.trans hEq)
  · exact hNotFlat (hEq ▸ hFlat)

theorem probeModule_preserves_noDef {target : Name}
    (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target)
    {m : FwModule} (hNo : ∀ f ∈ m.functions, f.name ≠ target) :
    ∀ g ∈ (probeModule m).functions, g.name ≠ target := by
  intro g hg
  rcases Array.mem_push.mp hg with hSkel | rfl
  · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hSkel
    exact hNo f hf
  · exact isSimple_ne hNotFlat _

/-! ## Section 6: Generic `PlanInvariant`, Start Lemma, and Vacuous `StepAt` -/

/-- Generic `PlanInvariant` payload for an external declaration `target` installed by `ownerStep`:
while `ownerStep` is pending, either `target` is imported (with no local definition of that name)
or `NoCell target m` holds; once `ownerStep` has passed while any step in `afterSteps` is still
pending, `NoCell target m` holds unconditionally. -/
def Names (target : Name) (ownerStep : ResidentLinker.Step)
    (afterSteps : List ResidentLinker.Step) : StepInv := fun _ ss m =>
  ss.Sublist fullPolicySteps ∧
  (∀ s ∈ ss, FirTalos.Binary.ExternalNames.StepGrows s) ∧
  (ownerStep ∈ ss →
    (HasExtImport target m ∧ ∀ f ∈ m.functions, f.name ≠ target) ∨
    NoCell target m) ∧
  (ownerStep ∉ ss → (∃ t ∈ afterSteps, t ∈ ss) → NoCell target m)

theorem namesInvariant {target : Name}
    (hNotFlat : ¬ FirTalos.Binary.ExternalNames.Flat target)
    (ownerStep : ResidentLinker.Step) (afterSteps : List ResidentLinker.Step) (cutoff : Nat)
    (hAfterLt : ∀ t ∈ afterSteps, stepOrder t ≤ cutoff)
    (hOwnerLt : stepOrder ownerStep ≤ cutoff)
    (hBeforeKeep : ∀ {s}, s ∈ fullPolicySteps → stepOrder s < stepOrder ownerStep →
      ∀ {m out}, HasExtImport target m → applyStep false s m = .ok out → HasExtImport target out)
    (hOwnerProd : ∀ {m out}, applyStep false ownerStep m = .ok out → NoCell target out)
    (hPres : ∀ {s}, s ∈ fullPolicySteps → stepOrder s < cutoff →
      ∀ {m out}, NoCell target m → applyStep false s m = .ok out → NoCell target out)
    (source : FwModule) :
    PlanInvariant (Names target ownerStep afterSteps source) where
  probe {ss m} h := by
    refine ⟨h.1, h.2.1, fun hIn => ?_, fun hNotIn hAfter => probeModule_preserves_noCell (h.2.2.2 hNotIn hAfter)⟩
    rcases h.2.2.1 hIn with ⟨hImp, hNoDef⟩ | hNo
    · exact .inl ⟨hImp, probeModule_preserves_noDef hNotFlat hNoDef⟩
    · exact .inr (probeModule_preserves_noCell hNo)
  step {s ss m out} _ h ok := by
    refine ⟨List.Sublist.trans (List.sublist_cons_self s ss) h.1,
      fun t ht => h.2.1 t (List.mem_cons_of_mem s ht), fun hIn => ?_, fun hNotIn hAfter => ?_⟩
    · have hInFull : s ∈ fullPolicySteps := h.1.subset (List.mem_cons_self ..)
      have hLtOwner : stepOrder s < stepOrder ownerStep := sublist_order_lt h.1 hIn
      rcases h.2.2.1 (List.mem_cons_of_mem s hIn) with ⟨hImp, hNoDef⟩ | hNo
      · exact .inl ⟨hBeforeKeep hInFull hLtOwner hImp ok,
          growth_preserves_noDef hNotFlat (h.2.1 s (List.mem_cons_self ..) m out ok) hNoDef⟩
      · exact .inr (hPres hInFull (Nat.lt_of_lt_of_le hLtOwner hOwnerLt) hNo ok)
    · by_cases hOwn : s = ownerStep
      · subst hOwn; exact hOwnerProd ok
      · have hNotIn' : ownerStep ∉ s :: ss := by
          intro hM; rcases List.mem_cons.mp hM with rfl | hT
          · exact hOwn rfl
          · exact hNotIn hT
        obtain ⟨t, htA, htSS⟩ := hAfter
        have hNo := h.2.2.2 hNotIn' ⟨t, htA, List.mem_cons_of_mem s htSS⟩
        have hLtCut : stepOrder s < cutoff :=
          Nat.lt_of_lt_of_le (sublist_order_lt h.1 htSS) (hAfterLt t htA)
        exact hPres (h.1.subset (List.mem_cons_self ..)) hLtCut hNo ok
  tails {s ss m} _ hTail h := by
    refine ⟨List.Sublist.trans (List.sublist_cons_self s ss) h.1,
      fun t ht => h.2.1 t (List.mem_cons_of_mem s ht),
      fun hIn => (no_step_after_tail h.1 hTail _ hIn).elim,
      fun _ ⟨t, _, htSS⟩ => (no_step_after_tail h.1 hTail t htSS).elim⟩
  plan {xs ss m out} hLight h ok := by
    have hSubOfMem : ∀ {s}, s ∈ xs.toList → (s :: ss).Sublist fullPolicySteps := by
      intro s hs
      obtain ⟨pre1, pre2, hEq⟩ := List.append_of_mem hs
      exact List.Sublist.trans (by
        rw [hEq, List.append_assoc, List.cons_append]
        exact List.Sublist.trans (List.sublist_append_right pre1 (s :: ss))
          (List.Sublist.append_left (List.Sublist.cons_cons s (List.sublist_append_right pre2 ss)) pre1)) h.1
    refine ⟨List.Sublist.trans (List.sublist_append_right xs.toList ss) h.1,
      fun t ht => h.2.1 t (List.mem_append_right xs.toList ht), fun hIn => ?_, fun hNotIn hAfter => ?_⟩
    · have hBefore : ∀ s ∈ xs.toList, s ∈ fullPolicySteps ∧ stepOrder s < stepOrder ownerStep := fun s hs =>
        have hSub1 := hSubOfMem hs
        ⟨hSub1.subset (List.mem_cons_self ..), sublist_order_lt hSub1 hIn⟩
      rcases h.2.2.1 (List.mem_append_right xs.toList hIn) with ⟨hImp, hNoDef⟩ | hNo
      · have hGr := batch (fun s hs => h.2.1 s (List.mem_append_left ss (Array.mem_toList_iff.mpr hs))) ok
        exact .inl ⟨applyPersistentPlan_preserves_import
            (P := fun s => s ∈ fullPolicySteps ∧ stepOrder s < stepOrder ownerStep)
            (fun hp => hBeforeKeep hp.1 hp.2) hBefore hImp ok,
          growth_preserves_noDef hNotFlat hGr hNoDef⟩
      · exact .inr (applyPersistentPlan_preserves_noCell
          (P := fun s => s ∈ fullPolicySteps ∧ stepOrder s < cutoff)
          (fun hp => hPres hp.1 hp.2)
          (fun s hs => ⟨(hBefore s hs).1, Nat.lt_of_lt_of_le (hBefore s hs).2 hOwnerLt⟩)
          (fun s hs => hLight s (Array.mem_toList_iff.mp hs)) hNo ok)
    · obtain ⟨t, htA, htSS⟩ := hAfter
      have hStep : ∀ s ∈ xs.toList, s ∈ fullPolicySteps ∧ stepOrder s < cutoff := fun s hs =>
        have hSub1 := hSubOfMem hs
        ⟨hSub1.subset (List.mem_cons_self ..),
         Nat.lt_of_lt_of_le (sublist_order_lt hSub1 htSS) (hAfterLt t htA)⟩
      by_cases hInXs : ownerStep ∈ xs.toList
      · rcases h.2.2.1 (List.mem_append_left ss hInXs) with ⟨hImp, hNoDef⟩ | hNo
        · exact applyPersistentPlan_produces_noCell
            (P := fun s => s ∈ fullPolicySteps ∧ stepOrder s < cutoff)
            (fun hp => hPres hp.1 hp.2) hOwnerProd hStep
            (fun s hs => hLight s (Array.mem_toList_iff.mp hs)) hInXs hImp hNoDef ok
        · exact applyPersistentPlan_preserves_noCell
            (P := fun s => s ∈ fullPolicySteps ∧ stepOrder s < cutoff)
            (fun hp => hPres hp.1 hp.2) hStep
            (fun s hs => hLight s (Array.mem_toList_iff.mp hs)) hNo ok
      · have hNotInAll : ownerStep ∉ xs.toList ++ ss := by
          intro hM; rcases List.mem_append.mp hM with h1 | h2
          · exact hInXs h1
          · exact hNotIn h2
        exact applyPersistentPlan_preserves_noCell
          (P := fun s => s ∈ fullPolicySteps ∧ stepOrder s < cutoff)
          (fun hp => hPres hp.1 hp.2) hStep
          (fun s hs => hLight s (Array.mem_toList_iff.mp hs))
          (h.2.2.2 hNotInAll ⟨t, htA, List.mem_append_right xs.toList htSS⟩) ok

theorem names_start {target : Name} {ownerStep : ResidentLinker.Step}
    {afterSteps : List ResidentLinker.Step}
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {p s : FwModule} {d : ResidentPanicReport.Descriptor}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (prepare art.source) = .ok (p, d))
    (front : Linker.Front (Linker.artifactFrontPolicy art entries) p s)
    (hHasOwner : ownerStep ∈ (Linker.artifactFrontPolicy art entries).steps.toList) :
    Names target ownerStep afterSteps (prepare art.source)
      (Linker.artifactFrontPolicy art entries).steps.toList s := by
  refine ⟨?_, FirTalos.Binary.ExternalNames.closed_steps art entries, ?_, fun hNot => (hNot hHasOwner).elim⟩
  · change (ResidentLinker.availableCommonSteps (prepare _) ++
        ResidentLinker.closedApplicationFamilySteps).toList.Sublist
        (ResidentLinker.commonSteps.toList ++ ResidentLinker.closedApplicationFamilySteps.toList)
    rw [Array.toList_append]
    refine List.Sublist.append ?_ (List.Sublist.refl _)
    simp [ResidentLinker.availableCommonSteps]
  · intro _
    cases hImp : s.imports.any (·.declaration? == some target) with
    | true =>
      have hExt := (any_decl_eq_true_iff_hasExtImport target s).mp hImp
      obtain ⟨imp, hImpMem, hImpKey⟩ := hExt
      have hInExt : target ∈ FirTalos.Renaming.externals s :=
        FirTalos.Renaming.mem_externals.mpr ⟨imp, hImpMem, by simp [Fir.Wasm.Import.declaration?, hImpKey]⟩
      have hNoDef : ∀ f ∈ s.functions, f.name ≠ target := by
        obtain ⟨_, _, _, hVal⟩ := front
        rintro f hf hNm
        exact (List.nodup_append.mp (FirTalos.Renaming.valid_names hVal).2.1).2.2 _ hInExt _
          (List.mem_map_of_mem (f := Fir.Wasm.Function.name) (Array.mem_toList_iff.mpr hf)) hNm.symm
      exact .inl ⟨⟨imp, hImpMem, hImpKey⟩, hNoDef⟩
    | false =>
      exact .inr ⟨hImp, fun f hf => .inl (start_hasNonBlockNonCall compiled install front f hf)⟩

/-- If `NoCell target m`, then any light step trivially satisfies `StepAt make (.declaration target)`. -/
theorem stepAt_of_noCell {target : Name} {make : List Ins → List FwFunction → Prop}
    {s : ResidentLinker.Step} {m out : FwModule}
    (light : isTailCallStep s = false) (hNo : NoCell target m)
    (run : applyStep false s m = .ok out) :
    StepAt make (.declaration target) m out := by
  have hTr := step_track (W := fun _ => False) light (fun _ x => x.elim) m out run
  refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
  obtain ⟨g, there, _⟩ := hTr i f at_
  exact ⟨g, there, fun j l hAt =>
    (safeFn_no_cell (hNo.2 f (Array.mem_of_getElem? at_)) cells hAt).elim⟩

end FirTalos.Binary.PlanNamesAbsent

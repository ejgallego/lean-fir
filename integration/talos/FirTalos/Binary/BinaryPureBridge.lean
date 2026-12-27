import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.BinaryModel
import FirTalos.Binary.BinaryNamesTyping
import FirTalos.HostedScalarModule
import FirTalos.Resident.FreeListsCode
import FirTalos.Binary.LinkerAllocator

/-!
# Tier 3 binary pure-body bridge

Connects call-free symbolic functions (covering direct returns, scalar literal
chains, and scalar `UInt8` cases) through production `compileBinaryArtifact`
(`BinaryNames.prepare` + `ResidentPanicReport.link` + `Fir.Wasm.Emit.encode`)
directly to decoded-Wasm `binaryModel.Behaves`:

1. **Linker body preservation**: Every call-free non-helper function in a
   closed, runtime-op-free, initializer-free module survives
   `BinaryNames.prepare` and `ResidentPanicReport.link` with its exact
   `params`, `locals`, `results`, and `body` unchanged.
2. **Memory and frontier preservation**: On any compiled binary of such a
   module, `binaryInitialStore` clears the panic-report header
   (`readPanicReports = .ok (#[], false)`), synchronizes `fir_heap_set_frontier`
   to `init.state.mem.heapCursor`, and `readMemoryState` recovers a
   `MemoryState` preserving `binaryHeapRel art` and `init.state.mem.heapCursor`.
3. **Pure-run behavior bridge**: Any `Wasm.run` execution on
   `CompiledTransport.translated art.linked rows` returning
   `[physicalOfLane c.toLaneValue]` without mutating `store` uniquely
   determines `binaryModel.Behaves tgt art exp init`.
-/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

namespace FirTalos.Binary.BinaryPureBridge

open Lean
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode
  FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryModel
  FirTalos.Binary.CompiledAbi FirTalos.Binary.HelperExports
open FirTalos.Resident.Reuse (FreeLists AtFrontier)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)

/-! ## 1. Call-free and runtime-call-free symbolic instructions -/

/-- A symbolic Wasm instruction containing no function or runtime calls. -/
def CallFreeInst : Fir.Wasm.Instruction → Prop
  | .call _ => False
  | .block _ body | .loop _ body => ∀ i ∈ body, CallFreeInst i
  | .ifElse t e => (∀ i ∈ t, CallFreeInst i) ∧ (∀ i ∈ e, CallFreeInst i)
  | _ => True
termination_by i => sizeOf i

def CallFree (is : List Fir.Wasm.Instruction) : Prop :=
  ∀ i ∈ is, CallFreeInst i

/-- A symbolic Wasm instruction containing no `.call (.runtime _)` calls. -/
def NoRuntimeCallInst : Fir.Wasm.Instruction → Prop
  | .call (.runtime _) => False
  | .block _ body | .loop _ body => ∀ i ∈ body, NoRuntimeCallInst i
  | .ifElse t e => (∀ i ∈ t, NoRuntimeCallInst i) ∧ (∀ i ∈ e, NoRuntimeCallInst i)
  | _ => True
termination_by i => sizeOf i

def NoRuntimeCall (is : List Fir.Wasm.Instruction) : Prop :=
  ∀ i ∈ is, NoRuntimeCallInst i

theorem CallFreeInst.noRuntime : ∀ {i : Fir.Wasm.Instruction},
    CallFreeInst i → NoRuntimeCallInst i := by
  intro i h
  cases i with
  | call _ => exact False.elim (by simp [CallFreeInst.eq_def] at h)
  | block _ body | loop _ body =>
    rw [CallFreeInst.eq_def] at h
    rw [NoRuntimeCallInst.eq_def]
    intro j hj
    exact CallFreeInst.noRuntime (h j hj)
  | ifElse t e =>
    rw [CallFreeInst.eq_def] at h
    rw [NoRuntimeCallInst.eq_def]
    exact ⟨fun j hj => CallFreeInst.noRuntime (h.1 j hj),
      fun j hj => CallFreeInst.noRuntime (h.2 j hj)⟩
  | _ => rw [NoRuntimeCallInst.eq_def]; trivial
termination_by i => sizeOf i

theorem CallFree.noRuntime {is : List Fir.Wasm.Instruction} (h : CallFree is) :
    NoRuntimeCall is :=
  fun i hi => (h i hi).noRuntime

mutual

/-- Structural decidable check for `NoRuntimeCallInst`. -/
def noRuntimeCallInstBool : Fir.Wasm.Instruction → Bool
  | .call (.runtime _) => false
  | .block _ body | .loop _ body => noRuntimeCallListBool body
  | .ifElse t e => noRuntimeCallListBool t && noRuntimeCallListBool e
  | _ => true

def noRuntimeCallListBool : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: rest => noRuntimeCallInstBool i && noRuntimeCallListBool rest

end

mutual

theorem noRuntimeCallInst_of_bool {i : Fir.Wasm.Instruction}
    (h : noRuntimeCallInstBool i = true) : NoRuntimeCallInst i := by
  cases i with
  | call t =>
    cases t with
    | runtime _ => cases h
    | declaration _ => rw [NoRuntimeCallInst.eq_def]; trivial
  | block _ body | loop _ body =>
    rw [NoRuntimeCallInst.eq_def]
    exact noRuntimeCall_of_listBool h
  | ifElse t e =>
    rw [NoRuntimeCallInst.eq_def]
    obtain ⟨ht, he⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨noRuntimeCall_of_listBool ht, noRuntimeCall_of_listBool he⟩
  | _ => rw [NoRuntimeCallInst.eq_def]; trivial
termination_by sizeOf i

theorem noRuntimeCall_of_listBool {is : List Fir.Wasm.Instruction}
    (h : noRuntimeCallListBool is = true) : NoRuntimeCall is := by
  cases is with
  | nil => intro i hi; cases hi
  | cons i rest =>
    rw [noRuntimeCallListBool.eq_def] at h
    obtain ⟨hi, hrest⟩ := Bool.and_eq_true_iff.mp h
    intro j hj
    rcases List.mem_cons.mp hj with hEq | hj
    · rw [hEq]; exact noRuntimeCallInst_of_bool hi
    · exact noRuntimeCall_of_listBool hrest j hj
termination_by sizeOf is

end

mutual

private theorem collectRuntimeOps_of_noRuntimeCallInst
    {i : Fir.Wasm.Instruction} (h : NoRuntimeCallInst i)
    (acc : Array RuntimeOp × Std.HashSet RuntimeOp) :
    collectRuntimeOpsFrom.collectInstruction acc i = acc := by
  cases i with
  | call t =>
    cases t with
    | runtime _ => simp [NoRuntimeCallInst.eq_def] at h
    | declaration _ => rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
  | block _ body | loop _ body =>
    rw [NoRuntimeCallInst.eq_def] at h
    rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
    exact foldl_collectRuntimeOps_of_noRuntimeCall h acc
  | ifElse t e =>
    rw [NoRuntimeCallInst.eq_def] at h
    rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
    dsimp only
    rw [foldl_collectRuntimeOps_of_noRuntimeCall h.1, foldl_collectRuntimeOps_of_noRuntimeCall h.2]
  | _ => rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
termination_by sizeOf i

theorem foldl_collectRuntimeOps_of_noRuntimeCall {is : List Fir.Wasm.Instruction}
    (h : NoRuntimeCall is) (acc : Array RuntimeOp × Std.HashSet RuntimeOp) :
    is.foldl collectRuntimeOpsFrom.collectInstruction acc = acc := by
  cases is with
  | nil => rfl
  | cons i rest =>
    rw [List.foldl_cons, collectRuntimeOps_of_noRuntimeCallInst (h i (by simp))]
    exact foldl_collectRuntimeOps_of_noRuntimeCall (fun j hj => h j (by simp [hj])) acc
termination_by sizeOf is

end

open private stable_fold route_empty from FirTalos.HostedScalarModule

theorem collectRuntimeOps_eq_empty_of_noRuntime {fs : Array Fir.Wasm.Function}
    (h : ∀ f ∈ fs, NoRuntimeCall f.body) : collectRuntimeOps fs = #[] := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [stable_fold (step := fun acc fn => fn.body.foldl
    collectRuntimeOpsFrom.collectInstruction acc) _
    (fun fn mem => foldl_collectRuntimeOps_of_noRuntimeCall (h fn mem) _)]

/-! ## 2. Exact preservation through `BinaryNames.prepare` and resident passes -/

open private BinaryNames.instructions BinaryNames.rewrite from Fir.Wasm.Emit.BinaryNames
open private instructionCalls refinedResultLocals refineFunctionLocalsOnce assignedLocals readsAsObject
  RefinementState RefinementState.function RefinementState.facts RefinementState.mk
  from Fir.Wasm.Emit.ResidentCallSite
open private rewriteFunctionBatch rewriteInstructionsBatch rewriteInstructionBatch
  applyPersistentPlan applyStepsPlanned applyStep applySteps transform helperTailCalls sourceTailCalls isTailCallStep
  requiresMaterializedBodies checkPostconditions RewritePlan
  RewritePlan.callRewrites RewritePlan.callSiteRewrites
  availableCallSiteRewrites rewriteProbeName rewriteProbeLabel
  ResidentLinker.addUnique
  from Fir.Wasm.Emit.ResidentLinker
open private specializeCheckedDecrementInstructions from Fir.Wasm.Emit.ResidentRelease
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall
open private remapFunction remapInstruction remapGlobalIndex from Fir.Wasm.Emit.ResidentDeadCode
open private installPanic boundedRewind allocatorGlobals? AllocatorGlobals
  AllocatorGlobals.frontier AllocatorGlobals.persistentFloor heapStartGlobal
  requireField appendRecord pageBytes from Fir.Wasm.Emit.ResidentPanicReport
open private ResidentPanicReport.u32 from Fir.Wasm.Emit.ResidentPanicReport
open private incrementOnceFunction from Fir.Wasm.Emit.ResidentReferenceCount
open private installClosureApplicationGlobals validateInput validateOutput
  internalizeOperationsUnchecked from Fir.Wasm.Emit.ResidentRuntime
open private installCacheAwareRewind from Fir.Wasm.Emit.ResidentCache
open private internalizeMatching from Fir.Wasm.Emit.ResidentLiteral
open private trapWhenTrue requireAligned pagesForEnd u32
  address current requiredPages currentPages from Fir.Wasm.Emit.ResidentAllocator
open private boundOk from FirTalos.HostedAdapterCoverage
open private list_mapM_getElem? from FirTalos.HostedBackend
open private declarationNames_nodup from Fir.Wasm.Validate
open private find_named simple_toString from FirTalos.Binary.CompiledDecode
open private ResidentPanicReport.validateInput from Fir.Wasm.Emit.ResidentPanicReport
open private residentReportLink_exports_eq from FirTalos.Binary.CompilerExports

private def renCallFreeFn (f : Fir.Wasm.Function) (nm : Name) : Fir.Wasm.Function :=
  { f with
    name := nm
    params := f.params.map fun p => (Fir.Wasm.Symbol.binaryLocalName p.1, p.2)
    locals := f.locals.map fun l => (Fir.Wasm.Symbol.binaryLocalName l.1, l.2)
    body := BinaryNames.instructions id f.body }

private theorem binaryNames_instructions_of_callFree (rename : Name → Name) :
    ∀ {is : List Fir.Wasm.Instruction}, CallFree is →
      BinaryNames.instructions rename is = BinaryNames.instructions id is := by
  intro is h
  cases is with
  | nil => rw [BinaryNames.instructions.eq_def, BinaryNames.instructions.eq_def]
  | cons i rest =>
    have hi := h i (by simp)
    have hrest : CallFree rest := fun j hj => h j (by simp [hj])
    have ihRest := binaryNames_instructions_of_callFree rename hrest
    cases i with
    | call _ => simp [CallFreeInst.eq_def] at hi
    | localGet _ | localGetObject _ | localSet _ =>
      rw [BinaryNames.instructions.eq_def, BinaryNames.instructions.eq_def]
      simp only [ihRest]
    | block label body =>
      rw [CallFreeInst.eq_def] at hi
      rw [BinaryNames.instructions.eq_def, BinaryNames.instructions.eq_def]
      simp only [binaryNames_instructions_of_callFree rename hi, ihRest]
    | loop label body =>
      rw [CallFreeInst.eq_def] at hi
      rw [BinaryNames.instructions.eq_def, BinaryNames.instructions.eq_def]
      simp only [binaryNames_instructions_of_callFree rename hi, ihRest]
    | ifElse t e =>
      rw [CallFreeInst.eq_def] at hi
      rw [BinaryNames.instructions.eq_def, BinaryNames.instructions.eq_def]
      simp only [binaryNames_instructions_of_callFree rename hi.1,
        binaryNames_instructions_of_callFree rename hi.2, ihRest]
    | _ =>
      rw [BinaryNames.instructions.eq_def, BinaryNames.instructions.eq_def]
      simp only [ihRest]
termination_by is => sizeOf is

private theorem callFree_binaryNames_instructions (rename : Name → Name) :
    ∀ {is : List Fir.Wasm.Instruction}, CallFree is →
      CallFree (BinaryNames.instructions rename is) := by
  intro is h
  cases is with
  | nil =>
    rw [BinaryNames.instructions.eq_def]; intro j hj; cases hj
  | cons i rest =>
    have hi := h i (by simp)
    have hrest : CallFree rest := fun j hj => h j (by simp [hj])
    have ihRest := callFree_binaryNames_instructions rename hrest
    cases i with
    | call _ => simp [CallFreeInst.eq_def] at hi
    | localGet _ | localGetObject _ | localSet _ =>
      rw [BinaryNames.instructions.eq_def]
      intro j hj; rcases List.mem_cons.mp hj with rfl | hj
      · rw [CallFreeInst.eq_def]; trivial
      · exact ihRest j hj
    | block label body =>
      rw [CallFreeInst.eq_def] at hi
      rw [BinaryNames.instructions.eq_def]
      intro j hj; rcases List.mem_cons.mp hj with rfl | hj
      · rw [CallFreeInst.eq_def]; exact callFree_binaryNames_instructions rename hi
      · exact ihRest j hj
    | loop label body =>
      rw [CallFreeInst.eq_def] at hi
      rw [BinaryNames.instructions.eq_def]
      intro j hj; rcases List.mem_cons.mp hj with rfl | hj
      · rw [CallFreeInst.eq_def]; exact callFree_binaryNames_instructions rename hi
      · exact ihRest j hj
    | ifElse t e =>
      rw [CallFreeInst.eq_def] at hi
      rw [BinaryNames.instructions.eq_def]
      intro j hj; rcases List.mem_cons.mp hj with rfl | hj
      · rw [CallFreeInst.eq_def]
        exact ⟨callFree_binaryNames_instructions rename hi.1,
               callFree_binaryNames_instructions rename hi.2⟩
      · exact ihRest j hj
    | _ =>
      rw [BinaryNames.instructions.eq_def]
      intro j hj; rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact ihRest j hj
termination_by is => sizeOf is

private theorem except_toOption_bind {ε α β : Type} (x : Except ε α) (f : α → Except ε β) :
    (x >>= f).toOption = x.toOption.bind (fun a => (f a).toOption) := by
  cases x <;> rfl

private theorem instructions_renCallFreeFn (m : Fir.Wasm.Module) (f : Fir.Wasm.Function) (nm : Name)
    (L : FirTalos.LabelContext) :
    ∀ {is : List Fir.Wasm.Instruction}, CallFree is →
      (FirTalos.instructions m (renCallFreeFn f nm) L (BinaryNames.instructions id is)).toOption =
        (FirTalos.instructions m { f with name := nm } L is).toOption := by
  intro is h
  cases is with
  | nil =>
    change (FirTalos.instructions m (renCallFreeFn f nm) L (FirTalos.Renaming.renCode id [])).toOption = _
    rw [FirTalos.Renaming.renCode_nil, FirTalos.instructions, FirTalos.instructions]
  | cons i rest =>
    have hi := h i (by simp)
    have hrest : CallFree rest := fun j hj => h j (by simp [hj])
    have ihRest := instructions_renCallFreeFn m f nm L hrest
    have hLoc : (renCallFreeFn f nm).params.toList ++ (renCallFreeFn f nm).locals.toList =
        (f.params.toList ++ f.locals.toList).map fun p => (Fir.Wasm.Symbol.binaryLocalName p.1, p.2) := by
      simp [renCallFreeFn, Array.toList_map, List.map_append]
    have step : ∀ (i' : Fir.Wasm.Instruction),
        BinaryNames.instructions id (i :: rest) = i' :: BinaryNames.instructions id rest →
        (FirTalos.instruction m (renCallFreeFn f nm) L i').toOption =
          (FirTalos.instruction m { f with name := nm } L i).toOption →
        (FirTalos.instructions m (renCallFreeFn f nm) L (BinaryNames.instructions id (i :: rest))).toOption =
          (FirTalos.instructions m { f with name := nm } L (i :: rest)).toOption := by
      intro i' hEq hOne
      rw [hEq, FirTalos.instructions, FirTalos.instructions]
      simp only [except_toOption_bind, hOne, ihRest]
    cases i with
    | call _ => simp [CallFreeInst.eq_def] at hi
    | localGet v =>
      refine step (.localGet (Fir.Wasm.Symbol.binaryLocalName v))
        (FirTalos.Renaming.renCode_cons id (.localGet v) rest) ?_
      simp only [FirTalos.instruction, hLoc, FirTalos.Renaming.findFVar?_ren]
      cases FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v <;> rfl
    | localGetObject v =>
      refine step (.localGetObject (Fir.Wasm.Symbol.binaryLocalName v))
        (FirTalos.Renaming.renCode_cons id (.localGetObject v) rest) ?_
      simp only [FirTalos.instruction, hLoc, FirTalos.Renaming.findFVar?_ren]
      cases FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v <;> rfl
    | localSet v =>
      refine step (.localSet (Fir.Wasm.Symbol.binaryLocalName v))
        (FirTalos.Renaming.renCode_cons id (.localSet v) rest) ?_
      simp only [FirTalos.instruction, hLoc, FirTalos.Renaming.findFVar?_ren]
      cases FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v <;> rfl
    | block label body =>
      rw [CallFreeInst.eq_def] at hi
      refine step (.block label (BinaryNames.instructions id body))
        (FirTalos.Renaming.renCode_cons id (.block label body) rest) ?_
      simp only [FirTalos.instruction, except_toOption_bind,
        instructions_renCallFreeFn m f nm (some label :: L) hi]
    | loop label body =>
      rw [CallFreeInst.eq_def] at hi
      refine step (.loop label (BinaryNames.instructions id body))
        (FirTalos.Renaming.renCode_cons id (.loop label body) rest) ?_
      simp only [FirTalos.instruction, except_toOption_bind,
        instructions_renCallFreeFn m f nm (some label :: L) hi]
    | ifElse t e =>
      rw [CallFreeInst.eq_def] at hi
      refine step (.ifElse (BinaryNames.instructions id t) (BinaryNames.instructions id e))
        (FirTalos.Renaming.renCode_cons id (.ifElse t e) rest) ?_
      simp only [FirTalos.instruction, except_toOption_bind,
        instructions_renCallFreeFn m f nm (none :: L) hi.1,
        instructions_renCallFreeFn m f nm (none :: L) hi.2]
    | _ =>
      refine step _ (FirTalos.Renaming.renCode_cons id _ rest) ?_
      simp only [FirTalos.Renaming.renInstr, FirTalos.instruction, renCallFreeFn]
termination_by is => sizeOf is

private theorem callees_of_callFree : ∀ c, CallFree c → FirTalos.Renaming.callees c = [] := by
  intro c hc
  cases c with
  | nil => rw [FirTalos.Renaming.callees.eq_def]
  | cons i rest =>
    have hi := hc i (by simp)
    have hr := callees_of_callFree rest (fun j hj => hc j (by simp [hj]))
    cases i with
    | call _ => simp [CallFreeInst.eq_def] at hi
    | block _ b | loop _ b =>
      rw [CallFreeInst.eq_def] at hi
      simp [FirTalos.Renaming.callees, callees_of_callFree b hi, hr]
    | ifElse a b =>
      rw [CallFreeInst.eq_def] at hi
      simp [FirTalos.Renaming.callees, callees_of_callFree a hi.1, callees_of_callFree b hi.2, hr]
    | _ => simp [FirTalos.Renaming.callees, hr]
termination_by c => sizeOf c

private theorem function_renCallFreeFn_of_callFree (m : Fir.Wasm.Module)
    (f : Fir.Wasm.Function) (nm : Name) (hcf : CallFree f.body) {wf : Wasm.Function} :
    FirTalos.function m (renCallFreeFn f nm) = .ok wf ↔
      FirTalos.function m { f with name := nm } = .ok wf := by
  have hAlike : FirTalos.Renaming.Alike id (fun _ => False)
      { module := m, function := { f with name := nm }, locals := (f.params ++ f.locals).toList }
      { module := m, function := renCallFreeFn f nm,
        locals := ((renCallFreeFn f nm).params ++ (renCallFreeFn f nm).locals).toList } := by
    refine ⟨fun _ h => False.elim h, rfl, rfl, fun x => ?_, rfl, rfl⟩
    simp only [Fir.Wasm.CheckContext.localKind?, renCallFreeFn, Array.toList_append,
      Array.toList_map, ← List.map_append]
    exact FirTalos.Renaming.findLocalKind?_ren (f.params.toList ++ f.locals.toList) x
  have hChk := FirTalos.Renaming.check_opt hAlike (some []) f.body
    (fun t ht => by rw [callees_of_callFree f.body hcf] at ht; cases ht)
  have hTerm : FirTalos.functionTerminal m (renCallFreeFn f nm) =
      FirTalos.functionTerminal m { f with name := nm } := by
    unfold FirTalos.functionTerminal
    dsimp only
    have hLast := FirTalos.Renaming.getLast_ren (ρ := id) f.body
    change _ = _ at hChk
    have hB : (renCallFreeFn f nm).body = FirTalos.Renaming.renCode id f.body := rfl
    rw [hB, hLast]
    revert hChk
    generalize Fir.Wasm.checkInstructions _ _ (FirTalos.Renaming.renCode id f.body) = x
    generalize Fir.Wasm.checkInstructions _ _ f.body = y
    intro hChk
    cases x <;> cases y <;> cases hChk
    · rfl
    · dsimp only
      cases f.body.getLast? with
      | none => rfl
      | some i => cases i <;> rfl
  have hOpt : (FirTalos.function m (renCallFreeFn f nm)).toOption =
      (FirTalos.function m { f with name := nm }).toOption := by
    unfold FirTalos.function
    have hP : (renCallFreeFn f nm).params.toList.map (fun entry => FirTalos.abiKind entry.snd) =
        f.params.toList.map (fun entry => FirTalos.abiKind entry.snd) := by
      simp [renCallFreeFn, Array.toList_map, List.map_map, Function.comp_def]
    have hL : (renCallFreeFn f nm).locals.toList.map (fun entry => FirTalos.abiKind entry.snd) =
        f.locals.toList.map (fun entry => FirTalos.abiKind entry.snd) := by
      simp [renCallFreeFn, Array.toList_map, List.map_map, Function.comp_def]
    have hI : (FirTalos.instructions m (renCallFreeFn f nm) [] (renCallFreeFn f nm).body).toOption =
        (FirTalos.instructions m { f with name := nm } [] f.body).toOption :=
      instructions_renCallFreeFn m f nm [] hcf
    simp only [except_toOption_bind, hP, hL, hTerm, hI]
    rfl
  cases h1 : FirTalos.function m (renCallFreeFn f nm) <;>
    cases h2 : FirTalos.function m { f with name := nm } <;>
    simp [h1, h2, Except.toOption] at hOpt ⊢
  rw [hOpt]

/-- `BinaryNames.prepare` preserves every call-free function's `results` and
renames `name` via `binaryName` and locals via `binaryLocalName`. -/
theorem prepare_callFree_at {m : Fir.Wasm.Module} {i : Nat} {f : Fir.Wasm.Function}
    (at_ : m.functions[i]? = some f) (hcf : CallFree f.body) :
    (BinaryNames.prepare m).functions[i]? =
      some (renCallFreeFn f (Fir.Wasm.Symbol.binaryName f.name)) := by
  have hEq := FirTalos.Renaming.prepare_eq m
  rw [hEq, FirTalos.Renaming.renMod_eq]
  simp only [Array.getElem?_map, at_, Option.map_some, Option.some.injEq]
  have hRef : BinaryNames.reference m f.name = Fir.Wasm.Symbol.binaryName f.name := by
    have hMem : f.name ∈ m.functions.toList.map Fir.Wasm.Function.name :=
      List.mem_map.mpr ⟨f, Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_), rfl⟩
    simp [BinaryNames.reference, hMem]
  unfold FirTalos.Renaming.renFun renCallFreeFn
  simp only [hRef, FirTalos.Renaming.renCode,
    binaryNames_instructions_of_callFree _ hcf]
  rfl

private theorem binaryNames_instructions_noRuntime (rename : Name → Name) :
    ∀ {is : List Fir.Wasm.Instruction}, NoRuntimeCall is →
      NoRuntimeCall (BinaryNames.instructions rename is) := by
  intro is h
  cases is with
  | nil => rw [BinaryNames.instructions.eq_def]; intro i hi; cases hi
  | cons i rest =>
    have hi := h i (by simp)
    have hrest : NoRuntimeCall rest := fun j hj => h j (by simp [hj])
    have ihRest := binaryNames_instructions_noRuntime rename hrest
    cases i with
    | call t =>
      cases t with
      | runtime _ => rw [NoRuntimeCallInst.eq_def] at hi; exact False.elim hi
      | declaration n =>
        rw [BinaryNames.instructions.eq_def]
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [NoRuntimeCallInst.eq_def]; trivial
        · exact ihRest j hj
    | block label body =>
      rw [NoRuntimeCallInst.eq_def] at hi
      rw [BinaryNames.instructions.eq_def]
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [NoRuntimeCallInst.eq_def]; exact binaryNames_instructions_noRuntime rename hi
      · exact ihRest j hj
    | loop label body =>
      rw [NoRuntimeCallInst.eq_def] at hi
      rw [BinaryNames.instructions.eq_def]
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [NoRuntimeCallInst.eq_def]; exact binaryNames_instructions_noRuntime rename hi
      · exact ihRest j hj
    | ifElse t e =>
      rw [NoRuntimeCallInst.eq_def] at hi
      rw [BinaryNames.instructions.eq_def]
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [NoRuntimeCallInst.eq_def]
        exact ⟨binaryNames_instructions_noRuntime rename hi.1,
          binaryNames_instructions_noRuntime rename hi.2⟩
      · exact ihRest j hj
    | localGet _ | localGetObject _ | localSet _ =>
      rw [BinaryNames.instructions.eq_def]
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [NoRuntimeCallInst.eq_def]; trivial
      · exact ihRest j hj
    | _ =>
      rw [BinaryNames.instructions.eq_def]
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact ihRest j hj
termination_by is => sizeOf is

theorem prepare_preserves_metadata (m : Fir.Wasm.Module) :
    (BinaryNames.prepare m).dataSegments = m.dataSegments ∧
    (BinaryNames.prepare m).globals = m.globals ∧
    (BinaryNames.prepare m).memory = m.memory ∧
    (BinaryNames.prepare m).closureDescriptors = m.closureDescriptors ∧
    (m.imports = #[] → (BinaryNames.prepare m).imports = #[]) ∧
    (m.runtimeOperations = #[] → (BinaryNames.prepare m).runtimeOperations = #[]) ∧
    (m.initializers = #[] → (BinaryNames.prepare m).initializers = #[]) ∧
    ((∀ f ∈ m.functions, NoRuntimeCall f.body) →
      ∀ f ∈ (BinaryNames.prepare m).functions, NoRuntimeCall f.body) := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, id, id, id, id⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun h => by simp [BinaryNames.rewrite, h],
      fun h => by simp [BinaryNames.rewrite, h], fun h => by simp [BinaryNames.rewrite, h], ?_⟩
    intro hall f hf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    exact binaryNames_instructions_noRuntime _ (hall g hg)

private theorem instructionCalls_false_of_callFree (target : CallTarget) :
    ∀ {i : Fir.Wasm.Instruction}, CallFreeInst i → instructionCalls target i = false := by
  intro i h
  cases i with
  | call _ => simp [CallFreeInst.eq_def] at h
  | block _ body | loop _ body =>
    rw [CallFreeInst.eq_def] at h
    rw [instructionCalls.eq_def]
    simp only [List.any_eq_false]
    intro j hj
    exact Bool.eq_false_iff.mp (instructionCalls_false_of_callFree target (h j hj))
  | ifElse t e =>
    rw [CallFreeInst.eq_def] at h
    rw [instructionCalls.eq_def]
    simp only [Bool.or_eq_false_iff, List.any_eq_false]
    exact ⟨fun j hj => Bool.eq_false_iff.mp (instructionCalls_false_of_callFree target (h.1 j hj)),
      fun j hj => Bool.eq_false_iff.mp (instructionCalls_false_of_callFree target (h.2 j hj))⟩
  | _ => rw [instructionCalls.eq_def]
termination_by i => sizeOf i

private theorem refinedResultLocals_of_callFree (target : CallTarget) (locals : LocalKinds)
    (facts : Array (FVarId × ResidentCallSite.ValueFact))
    (refinement : ResidentCallSite.ConditionalResultRefinement) :
    ∀ {is : List Fir.Wasm.Instruction}, CallFree is →
      refinedResultLocals target locals facts refinement is = #[] := by
  intro is h
  rw [refinedResultLocals.eq_def]
  apply stable_fold (s := #[])
  intro pair mem
  have hPair : CallFreeInst pair.1.val := h pair.1.val (List.mem_toArray.mp pair.1.property)
  cases hInst : pair.1.val with
  | call _ => rw [hInst] at hPair; simp [CallFreeInst.eq_def] at hPair
  | block _ body | loop _ body =>
    rw [hInst, CallFreeInst.eq_def] at hPair
    simp only [refinedResultLocals_of_callFree target locals facts refinement hPair,
      Array.append_empty]
  | ifElse t e =>
    rw [hInst, CallFreeInst.eq_def] at hPair
    simp only [refinedResultLocals_of_callFree target locals facts refinement hPair.1,
      refinedResultLocals_of_callFree target locals facts refinement hPair.2,
      Array.append_empty]
  | _ => rfl
termination_by is => sizeOf is
decreasing_by
  all_goals
    have hmem : pair.1.val ∈ is := List.mem_toArray.mp pair.1.property
    have hlt := List.sizeOf_lt_of_mem hmem
    rw [hInst] at hlt
    simp only [Fir.Wasm.Instruction.block.sizeOf_spec, Fir.Wasm.Instruction.loop.sizeOf_spec,
      Fir.Wasm.Instruction.ifElse.sizeOf_spec] at hlt
    omega

private theorem refineFunctionLocalsOnce_of_callFree (rs : Array ResidentCallSite.Rewrite)
    (s : RefinementState) (hcf : CallFree (RefinementState.function s).body) :
    RefinementState.function (refineFunctionLocalsOnce rs s) = RefinementState.function s := by
  unfold refineFunctionLocalsOnce
  dsimp only
  have hRef : ∀ (rewrite : ResidentCallSite.Rewrite)
      (refinement : ResidentCallSite.ConditionalResultRefinement),
      refinedResultLocals rewrite.target
        ((RefinementState.function s).params.toList ++
          (RefinementState.function s).locals.toList)
        (RefinementState.facts s) refinement (RefinementState.function s).body = #[] :=
    fun _ _ => refinedResultLocals_of_callFree _ _ _ _ hcf
  have hNone : ∀ c ∈ rs.filterMap (fun rewrite =>
      rewrite.conditionalResultRefinement?.map fun refinement =>
        (refinement, refinedResultLocals rewrite.target
          ((RefinementState.function s).params.toList ++
            (RefinementState.function s).locals.toList)
          (RefinementState.facts s) refinement (RefinementState.function s).body)),
      c.2 = #[] := by
    intro c hc
    rw [Array.mem_def, Array.toList_filterMap] at hc
    obtain ⟨rw_, _, hSome⟩ := List.mem_filterMap.mp hc
    obtain ⟨ref, _, hEq⟩ := Option.map_eq_some_iff.mp hSome
    rw [← hEq]
    exact hRef rw_ ref
  have hMap : (RefinementState.function s).locals.map (fun entry =>
      let applicable := (rs.filterMap fun rewrite =>
        rewrite.conditionalResultRefinement?.map fun refinement =>
          (refinement, refinedResultLocals rewrite.target
            ((RefinementState.function s).params.toList ++
              (RefinementState.function s).locals.toList)
            (RefinementState.facts s) refinement (RefinementState.function s).body)).filterMap
          fun candidate =>
        let count := ((candidate.2).filter fun value => value.name == entry.1.name).size
        if count > 0 && count ==
            ((assignedLocals (RefinementState.function s).body).filter
              fun value => value.name == entry.1.name).size &&
            candidate.1.kind.refines entry.2 then
          some candidate.1.kind
        else none
      match applicable[0]? with
      | some kind =>
        if applicable.all (· == kind) && !(RefinementState.function s).body.any (readsAsObject entry.1) then
          (entry.1, kind)
        else entry
      | none => entry) = (RefinementState.function s).locals := by
    refine (Array.map_congr_left fun entry _ => ?_).trans (Array.map_id _)
    have hApp : ((rs.filterMap fun rewrite =>
        rewrite.conditionalResultRefinement?.map fun refinement =>
          (refinement, refinedResultLocals rewrite.target
            ((RefinementState.function s).params.toList ++
              (RefinementState.function s).locals.toList)
            (RefinementState.facts s) refinement (RefinementState.function s).body)).filterMap
          fun candidate =>
        let count := ((candidate.2).filter fun value => value.name == entry.1.name).size
        if count > 0 && count ==
            ((assignedLocals (RefinementState.function s).body).filter
              fun value => value.name == entry.1.name).size &&
            candidate.1.kind.refines entry.2 then
          some candidate.1.kind
        else none) = #[] := by
      rw [← Array.toList_inj, Array.toList_filterMap]
      simp only [Array.toList_empty, List.filterMap_eq_nil_iff]
      intro c hc
      rw [hNone c (Array.mem_def.mpr hc)]
      simp
    simp only [hApp]
    rfl
  cases s with
  | mk fn facts =>
    dsimp only at hMap ⊢
    exact congrArg (fun ls => { fn with locals := ls }) hMap

theorem refineFunctionLocals_of_callFree (rs : Array ResidentCallSite.Rewrite)
    (f : Fir.Wasm.Function) (hcf : CallFree f.body) :
    ResidentCallSite.refineFunctionLocals rs f = f := by
  unfold ResidentCallSite.refineFunctionLocals
  suffices ∀ n s, RefinementState.function s = f →
      RefinementState.function (ResidentCallSite.refineFunctionLocals.loop rs n s) = f from
    this _ (RefinementState.mk f _) rfl
  intro n
  induction n with
  | zero => intro s hs; exact hs
  | succ n ih =>
    intro s hs
    rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
    dsimp only
    have hOnce : RefinementState.function (refineFunctionLocalsOnce rs s) = f := by
      rw [refineFunctionLocalsOnce_of_callFree rs s (hs ▸ hcf), hs]
    split
    · exact hOnce
    · exact ih _ hOnce

theorem refineFunctionLocals_empty (f : Fir.Wasm.Function) :
    ResidentCallSite.refineFunctionLocals #[] f = f := by
  unfold ResidentCallSite.refineFunctionLocals
  suffices ∀ n s, RefinementState.function s = f →
      RefinementState.function (ResidentCallSite.refineFunctionLocals.loop #[] n s) = f from
    this _ (RefinementState.mk f _) rfl
  intro n
  induction n with
  | zero => intro s hs; exact hs
  | succ n ih =>
    intro s hs
    rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
    dsimp only
    have hOnce : RefinementState.function (refineFunctionLocalsOnce #[] s) = f := by
      unfold refineFunctionLocalsOnce
      dsimp only
      simp [hs]
    split
    · exact hOnce
    · exact ih _ hOnce

private theorem forIn_array_const {ε α σ : Type} {xs : Array α} {acc : σ}
    {step : α → σ → Except ε (ForInStep σ)}
    (h : ∀ x ∈ xs, step x acc = .ok (.yield acc)) :
    forIn xs acc step = .ok acc := by
  rw [← Array.forIn_toList]
  have hL : ∀ x ∈ xs.toList, step x acc = .ok (.yield acc) :=
    fun x hx => h x (Array.mem_toList_iff.mp hx)
  generalize xs.toList = l at hL
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.forIn_cons, hL x (by simp)]
    exact ih (fun y hy => hL y (by simp [hy]))

theorem reserveLocals_of_callFree (rs : Array ResidentCallSite.Rewrite)
    (f : Fir.Wasm.Function) (hcf : CallFree f.body) :
    ResidentCallSite.reserveLocals rs f = .ok f := by
  unfold ResidentCallSite.reserveLocals
  dsimp only
  have hNone : ∀ r ∈ rs, f.body.any (instructionCalls r.target) = false := by
    intro r _
    rw [List.any_eq_false]
    intro i hi
    exact Bool.eq_false_iff.mp (instructionCalls_false_of_callFree r.target (hcf i hi))
  rw [forIn_array_const (fun r hr => by simp [hNone r hr, Pure.pure, Except.pure])]
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem reserveLocals_empty (f : Fir.Wasm.Function) :
    ResidentCallSite.reserveLocals #[] f = .ok f := by
  simp [ResidentCallSite.reserveLocals, Bind.bind, Except.bind, Pure.pure, Except.pure]

mutual

private theorem rewriteInstructionBatch_of_callFree (plan : RewritePlan)
    {i : Fir.Wasm.Instruction} (h : CallFreeInst i) :
    rewriteInstructionBatch plan i = [i] := by
  cases i with
  | call _ => simp [CallFreeInst.eq_def] at h
  | block label body =>
    rw [CallFreeInst.eq_def] at h
    rw [rewriteInstructionBatch.eq_def]
    simp [rewriteInstructionsBatch_of_callFree plan h]
  | loop label body =>
    rw [CallFreeInst.eq_def] at h
    rw [rewriteInstructionBatch.eq_def]
    simp [rewriteInstructionsBatch_of_callFree plan h]
  | ifElse t e =>
    rw [CallFreeInst.eq_def] at h
    rw [rewriteInstructionBatch.eq_def]
    simp [rewriteInstructionsBatch_of_callFree plan h.1,
      rewriteInstructionsBatch_of_callFree plan h.2]
  | _ => rw [rewriteInstructionBatch.eq_def]
termination_by sizeOf i

private theorem rewriteInstructionsBatch_of_callFree (plan : RewritePlan)
    {is : List Fir.Wasm.Instruction} (h : CallFree is) :
    rewriteInstructionsBatch plan is = is := by
  cases is with
  | nil => rw [rewriteInstructionsBatch.eq_def]; rfl
  | cons i rest =>
    rw [rewriteInstructionsBatch.eq_def]
    simp only [List.flatMap_cons]
    rw [rewriteInstructionBatch_of_callFree plan (h i (by simp))]
    have ih := rewriteInstructionsBatch_of_callFree plan (is := rest) (fun j hj => h j (by simp [hj]))
    rw [rewriteInstructionsBatch.eq_def] at ih
    simp [ih]
termination_by sizeOf is

end

theorem rewriteFunctionBatch_of_callFree (plan : RewritePlan) (f : Fir.Wasm.Function)
    (hcf : CallFree f.body) :
    rewriteFunctionBatch plan f = .ok f := by
  unfold rewriteFunctionBatch
  dsimp only
  rw [refineFunctionLocals_of_callFree _ f hcf, reserveLocals_of_callFree _ f hcf]
  simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  split
  · rfl
  · simp [rewriteInstructionsBatch_of_callFree plan hcf]

private theorem specializeCheckedDecrementInstructions_of_noRuntime (locals : LocalKinds) :
    ∀ {is : List Fir.Wasm.Instruction}, NoRuntimeCall is →
      specializeCheckedDecrementInstructions locals is = is := by
  intro is h
  cases is with
  | nil => rw [specializeCheckedDecrementInstructions.eq_def]
  | cons i rest =>
    have hi := h i (by simp)
    have hrest : NoRuntimeCall rest := fun j hj => h j (by simp [hj])
    have ihRest := specializeCheckedDecrementInstructions_of_noRuntime locals hrest
    cases i with
    | localGet x =>
      cases rest with
      | nil =>
        rw [specializeCheckedDecrementInstructions.eq_def]
        dsimp only
        rw [specializeCheckedDecrementInstructions.eq_def]
      | cons j rest2 =>
        have hj := hrest j (by simp)
        cases j with
        | call t =>
          cases t with
          | runtime _ => simp [NoRuntimeCallInst.eq_def] at hj
          | declaration _ =>
            rw [specializeCheckedDecrementInstructions.eq_def]
            dsimp only
            rw [ihRest]
        | _ =>
          rw [specializeCheckedDecrementInstructions.eq_def]
          dsimp only
          rw [ihRest]
    | block label body =>
      rw [NoRuntimeCallInst.eq_def] at hi
      rw [specializeCheckedDecrementInstructions.eq_def]
      dsimp only
      rw [specializeCheckedDecrementInstructions_of_noRuntime locals hi, ihRest]
    | loop label body =>
      rw [NoRuntimeCallInst.eq_def] at hi
      rw [specializeCheckedDecrementInstructions.eq_def]
      dsimp only
      rw [specializeCheckedDecrementInstructions_of_noRuntime locals hi, ihRest]
    | ifElse t e =>
      rw [NoRuntimeCallInst.eq_def] at hi
      rw [specializeCheckedDecrementInstructions.eq_def]
      dsimp only
      rw [specializeCheckedDecrementInstructions_of_noRuntime locals hi.1,
        specializeCheckedDecrementInstructions_of_noRuntime locals hi.2, ihRest]
    | _ =>
      rw [specializeCheckedDecrementInstructions.eq_def]
      dsimp only
      rw [ihRest]
termination_by is => sizeOf is

theorem specializeCheckedDecrementFunction_of_noRuntime (f : Fir.Wasm.Function)
    (hnr : NoRuntimeCall f.body) :
    ResidentRelease.specializeCheckedDecrementFunction f = f := by
  unfold ResidentRelease.specializeCheckedDecrementFunction
  rw [specializeCheckedDecrementInstructions_of_noRuntime _ hnr]

private theorem containsDirectSelfTailCall_false_of_callFree (fn : Fir.Wasm.Function) :
    ∀ {is : List Fir.Wasm.Instruction}, CallFree is →
      containsDirectSelfTailCall fn is = false := by
  intro is h
  cases is with
  | nil => rfl
  | cons i rest =>
    have hi := h i (by simp)
    have hrest : CallFree rest := fun j hj => h j (by simp [hj])
    cases i with
    | call _ => simp [CallFreeInst.eq_def] at hi
    | block _ body | loop _ body =>
      rw [CallFreeInst.eq_def] at hi
      simp only [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall,
        containsDirectSelfTailCall_false_of_callFree fn hi,
        containsDirectSelfTailCall_false_of_callFree fn hrest, Bool.or_self]
    | ifElse t e =>
      rw [CallFreeInst.eq_def] at hi
      simp only [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall,
        containsDirectSelfTailCall_false_of_callFree fn hi.1,
        containsDirectSelfTailCall_false_of_callFree fn hi.2,
        containsDirectSelfTailCall_false_of_callFree fn hrest, Bool.or_self]
    | _ =>
      simp only [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, Bool.false_or,
        containsDirectSelfTailCall_false_of_callFree fn hrest]
termination_by is => sizeOf is

theorem tailCall_rewriteFunction_of_callFree (fn : Fir.Wasm.Function) (hcf : CallFree fn.body) :
    (TailCall.rewriteFunction fn).1 = fn := by
  simp [TailCall.rewriteFunction, containsDirectSelfTailCall_false_of_callFree fn hcf]

mutual

private theorem remapInstruction_zeroCache (oldInits : Array Name)
    (newIdx : Std.HashMap Name Nat) (i : Fir.Wasm.Instruction) :
    remapInstruction oldInits newIdx 0 0 i = .ok i := by
  cases i with
  | globalGet idx k =>
    rw [remapInstruction.eq_def]
    simp [remapGlobalIndex, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | globalSet idx k =>
    rw [remapInstruction.eq_def]
    simp [remapGlobalIndex, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | block label body =>
    rw [remapInstruction.eq_def]
    simp [remapInstructions_zeroCache oldInits newIdx body,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  | loop label body =>
    rw [remapInstruction.eq_def]
    simp [remapInstructions_zeroCache oldInits newIdx body,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  | ifElse t e =>
    rw [remapInstruction.eq_def]
    simp [remapInstructions_zeroCache oldInits newIdx t,
      remapInstructions_zeroCache oldInits newIdx e,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  | _ => rw [remapInstruction.eq_def]; rfl
termination_by sizeOf i

private theorem remapInstructions_zeroCache (oldInits : Array Name)
    (newIdx : Std.HashMap Name Nat) (is : List Fir.Wasm.Instruction) :
    is.mapM (remapInstruction oldInits newIdx 0 0) = .ok is := by
  cases is with
  | nil => rfl
  | cons i rest =>
    rw [List.mapM_cons, remapInstruction_zeroCache oldInits newIdx i,
      remapInstructions_zeroCache oldInits newIdx rest]
    rfl
termination_by sizeOf is

end

theorem remapFunction_zeroCache (oldInits : Array Name)
    (newIdx : Std.HashMap Name Nat) (f : Fir.Wasm.Function) :
    remapFunction oldInits newIdx 0 0 f = .ok f := by
  unfold remapFunction
  simp [remapInstructions_zeroCache oldInits newIdx f.body,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

section IncRewrite
open private rewriteInstruction from Fir.Wasm.Emit.ResidentReferenceCount

mutual

private theorem incRewriteInstruction_empty (i : Fir.Wasm.Instruction) :
    rewriteInstruction (Std.HashMap.emptyWithCapacity 0) i = i := by
  cases i with
  | call t =>
    cases t with
    | declaration _ => rw [rewriteInstruction.eq_def]
    | runtime op =>
      rw [rewriteInstruction.eq_def]
      dsimp only
      have hNone : (Std.HashMap.emptyWithCapacity 0 : Std.HashMap RuntimeOp Name).get? op = none :=
        Std.HashMap.getElem?_emptyWithCapacity
      rw [hNone]
  | block label body =>
    rw [rewriteInstruction.eq_def]
    simp only [incRewriteInstructions_empty body]
  | loop label body =>
    rw [rewriteInstruction.eq_def]
    simp only [incRewriteInstructions_empty body]
  | ifElse t e =>
    rw [rewriteInstruction.eq_def]
    simp only [incRewriteInstructions_empty t, incRewriteInstructions_empty e]
  | _ => rw [rewriteInstruction.eq_def]
termination_by sizeOf i

private theorem incRewriteInstructions_empty (is : List Fir.Wasm.Instruction) :
    is.map (rewriteInstruction (Std.HashMap.emptyWithCapacity 0)) = is := by
  cases is with
  | nil => rfl
  | cons i rest => rw [List.map_cons, incRewriteInstruction_empty i, incRewriteInstructions_empty rest]
termination_by sizeOf is

end

private theorem incRewriteFunction_empty (f : Fir.Wasm.Function) :
    ({ f with body := f.body.map (rewriteInstruction (Std.HashMap.emptyWithCapacity 0)) } :
      Fir.Wasm.Function) = f := by
  cases f
  simp [incRewriteInstructions_empty]

private theorem noRuntimeCall_incrementOnce :
    NoRuntimeCall incrementOnceFunction.body :=
  noRuntimeCall_of_listBool (by decide)

private theorem toArray_nil {α : Type} : ([] : List α).toArray = #[] := rfl

private theorem array_mapM_empty_eq {ε α β : Type} (f : α → Except ε β) :
    (#[] : Array α).mapM f = .ok #[] := by
  rw [Array.mapM_eq_mapM_toList]; rfl

private theorem internalizeIncrements_empty_ops {m out : Fir.Wasm.Module}
    (hImp : m.imports = #[]) (hOps : m.runtimeOperations = #[])
    (hAll : ∀ f ∈ m.functions, NoRuntimeCall f.body)
    (hDesc : m.closureDescriptors = #[])
    (ok : ResidentReferenceCount.internalizeIncrements m false = .ok out) :
    out.imports = #[] ∧ out.runtimeOperations = #[] ∧
    out.closureDescriptors = #[] ∧ out.globals = m.globals ∧
    (∀ f ∈ out.functions, NoRuntimeCall f.body) ∧
    (∀ f ∈ m.functions, f ∈ out.functions) := by
  have hPost : Post (fun out =>
      out.imports = #[] ∧ out.runtimeOperations = #[] ∧
      out.closureDescriptors = #[] ∧ out.globals = m.globals ∧
      (∀ f ∈ out.functions, NoRuntimeCall f.body) ∧
      (∀ f ∈ m.functions, f ∈ out.functions))
      (ResidentReferenceCount.internalizeIncrements m false) := by
    unfold ResidentReferenceCount.internalizeIncrements
    simp only [Bool.false_eq_true, ite_false, hOps, Array.filter_empty, Array.toList_empty,
      List.zipIdx_nil, toArray_nil, array_mapM_empty_eq]
    post
    all_goals
      rename_i hEmpty _ hFor
      cases hEmpty
      have hMap : (m.functions.push incrementOnceFunction).map (fun fn =>
          { fn with body := fn.body.map (rewriteInstruction (Std.HashMap.emptyWithCapacity 0)) }) =
          m.functions.push incrementOnceFunction :=
        (Array.map_congr_left fun f _ => incRewriteFunction_empty f).trans (Array.map_id _)
      have hAllPush : ∀ f ∈ m.functions.push incrementOnceFunction, NoRuntimeCall f.body := by
        intro f hf
        rcases Array.mem_push.mp hf with hf | rfl
        · exact hAll f hf
        · exact noRuntimeCall_incrementOnce
      have hCollect : collectRuntimeOps (m.functions.push incrementOnceFunction) = #[] :=
        collectRuntimeOps_eq_empty_of_noRuntime hAllPush
      have hFold0 : ∀ {α β : Type} (f : β → α → β) (init : β),
          Array.foldl f init #[] 0 0 = init := fun _ _ => rfl
      simp only [Array.size_empty, hFold0, hMap, Array.forIn_toList, Array.toList_empty,
        List.forIn_nil] at hFor
      cases hFor
      simp only [hFold0, hCollect, hImp, Array.filter_empty, Array.mapIdx_empty,
        Array.append_empty]
      exact ⟨trivial, trivial, hDesc, trivial, hAllPush, fun f hf => Array.mem_push.mpr (.inl hf)⟩
  exact hPost out ok

end IncRewrite

section RelRewrite
open private rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentRelease

mutual

private theorem relRewriteInstruction_nil (i : Fir.Wasm.Instruction) :
    rewriteInstruction [] i = i := by
  cases i with
  | call t =>
    cases t with
    | declaration _ => rw [rewriteInstruction.eq_def]
    | runtime op => rw [rewriteInstruction.eq_def]; rfl
  | block label body =>
    rw [rewriteInstruction.eq_def]
    simp only [relRewriteInstructions_nil body]
  | loop label body =>
    rw [rewriteInstruction.eq_def]
    simp only [relRewriteInstructions_nil body]
  | ifElse t e =>
    rw [rewriteInstruction.eq_def]
    simp only [relRewriteInstructions_nil t, relRewriteInstructions_nil e]
  | _ => rw [rewriteInstruction.eq_def]
termination_by sizeOf i

private theorem relRewriteInstructions_nil (is : List Fir.Wasm.Instruction) :
    is.map (rewriteInstruction []) = is := by
  cases is with
  | nil => rfl
  | cons i rest => rw [List.map_cons, relRewriteInstruction_nil i, relRewriteInstructions_nil rest]
termination_by sizeOf is

end

private theorem relRewriteFunction_nil (f : Fir.Wasm.Function) :
    rewriteFunction [] f = f := by
  unfold rewriteFunction
  cases f
  simp [relRewriteInstructions_nil]

private theorem noRuntimeCall_releaseHeader :
    NoRuntimeCall ResidentRelease.releaseHeaderFunction.body :=
  noRuntimeCall_of_listBool (by decide)

private theorem noRuntimeCall_decrementOnce_empty (recycle : Bool) :
    ∀ f, ResidentRelease.decrementOnceFunction #[] recycle = .ok f →
      NoRuntimeCall f.body := by
  cases recycle with
  | false =>
    intro f hf
    have hOk : (match ResidentRelease.decrementOnceFunction #[] false with
      | .ok g => noRuntimeCallListBool g.body
      | .error _ => false) = true := by decide
    rw [hf] at hOk
    exact noRuntimeCall_of_listBool hOk
  | true =>
    intro f hf
    have hOk : (match ResidentRelease.decrementOnceFunction #[] true with
      | .ok g => noRuntimeCallListBool g.body
      | .error _ => false) = true := by decide
    rw [hf] at hOk
    exact noRuntimeCall_of_listBool hOk

private theorem internalizeReleases_empty_ops {m out : Fir.Wasm.Module}
    (hImp : m.imports = #[]) (hOps : m.runtimeOperations = #[])
    (hAll : ∀ f ∈ m.functions, NoRuntimeCall f.body)
    (hDesc : m.closureDescriptors = #[])
    (ok : ResidentRelease.internalizeReleases m false = .ok out) :
    out.imports = #[] ∧ out.runtimeOperations = #[] ∧
    out.closureDescriptors = #[] ∧ out.globals = m.globals ∧
    (∀ f ∈ out.functions, NoRuntimeCall f.body) ∧
    (∀ f ∈ m.functions, f ∈ out.functions) := by
  have hSpecFn : m.functions.map ResidentRelease.specializeCheckedDecrementFunction =
      m.functions :=
    (Array.map_congr_left fun f hf =>
      specializeCheckedDecrementFunction_of_noRuntime f (hAll f hf)).trans (Array.map_id _)
  have hSpec : ResidentRelease.specializeCheckedDecrements m = m := by
    unfold ResidentRelease.specializeCheckedDecrements
    dsimp only
    rw [hSpecFn, collectRuntimeOps_eq_empty_of_noRuntime hAll, hImp]
    cases m
    simp only at hImp hOps
    subst hImp hOps
    simp
  have hPost : Post (fun out =>
      out.imports = #[] ∧ out.runtimeOperations = #[] ∧
      out.closureDescriptors = #[] ∧ out.globals = m.globals ∧
      (∀ f ∈ out.functions, NoRuntimeCall f.body) ∧
      (∀ f ∈ m.functions, f ∈ out.functions))
      (ResidentRelease.internalizeReleases m false) := by
    unfold ResidentRelease.internalizeReleases
    simp only [Bool.false_eq_true, ite_false, hSpec, hOps, hDesc, hImp, Array.filter_empty,
      Array.foldl_empty, Array.toList_empty, List.zipIdx_nil, List.map_nil, List.mapM_nil]
    post
    all_goals
      rename_i decOnce hDecOnce relFns hRelFns
      cases hRelFns
      have hMapNil : m.functions.map (rewriteFunction []) = m.functions :=
        (Array.map_congr_left fun f _ => relRewriteFunction_nil f).trans (Array.map_id _)
      have hAllOut : ∀ f ∈ m.functions ++ #[ResidentRelease.releaseHeaderFunction, decOnce],
          NoRuntimeCall f.body := by
        intro f hf
        rcases Array.mem_append.mp hf with hf | hf
        · exact hAll f hf
        · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact noRuntimeCall_releaseHeader
          · exact noRuntimeCall_decrementOnce_empty _ _ hDecOnce
      have hCollect : collectRuntimeOps (m.functions ++ #[ResidentRelease.releaseHeaderFunction, decOnce]) = #[] :=
        collectRuntimeOps_eq_empty_of_noRuntime hAllOut
      have hFilter0 : Array.filter ResidentRelease.isRelease #[] 0 0 = #[] := rfl
      have hFoldAdd0 : Array.foldl (Fir.Wasm.addUnique (α := RuntimeOp)) #[] #[] 0 0 = #[] := rfl
      rw [hSpec]
      simp only [hOps, Array.filter_empty, Array.size_empty, hFilter0, hFoldAdd0,
        Array.toList_empty, List.zipIdx_nil, List.map_nil, hMapNil, List.reverse_nil,
        toArray_nil, Array.append_empty, hCollect, Array.mapIdx_empty, hImp, hDesc]
      exact ⟨trivial, trivial, trivial, trivial, hAllOut, fun f hf => Array.mem_append.mpr (.inl hf)⟩
  exact hPost out ok

end RelRewrite

/-! ## 3. Exact preservation across `ResidentPanicReport.link` -/

/-- Exact function preservation: keeps every call-free non-rewind function verbatim. -/
def KeptExact (a b : Array Fir.Wasm.Function) : Prop :=
  ∀ (i : Nat) (f : Fir.Wasm.Function), a[i]? = some f →
    CallFree f.body → f.name ≠ ResidentAllocator.rewindName →
    b[i]? = some f

theorem KeptExact.refl (a : Array Fir.Wasm.Function) : KeptExact a a :=
  fun _ _ at_ _ _ => at_

theorem KeptExact.trans {a b c : Array Fir.Wasm.Function} (ab : KeptExact a b)
    (bc : KeptExact b c) : KeptExact a c :=
  fun i f at_ hcf hne => bc i f (ab i f at_ hcf hne) hcf hne

theorem KeptExact.append (a b : Array Fir.Wasm.Function) : KeptExact a (a ++ b) := by
  intro i f at_ _ _
  obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp at_
  rw [Array.getElem?_append_left inside]; exact at_

theorem KeptExact.map (a : Array Fir.Wasm.Function) (φ : Fir.Wasm.Function → Fir.Wasm.Function)
    (same : ∀ f, CallFree f.body → f.name ≠ ResidentAllocator.rewindName → φ f = f) :
    KeptExact a (a.map φ) := by
  intro i f at_ hcf hne
  simp [at_, same f hcf hne]

theorem KeptExact.mapM {ε : Type} {φ : Fir.Wasm.Function → Except ε Fir.Wasm.Function}
    {a b : Array Fir.Wasm.Function} (ok : a.mapM φ = .ok b)
    (same : ∀ f, CallFree f.body → f.name ≠ ResidentAllocator.rewindName → φ f = .ok f) :
    KeptExact a b := by
  intro i f at_ hcf hne
  obtain ⟨g, atG, eq⟩ := list_mapM_getElem? (CompiledAbi.mapM_at ok) (index := i) (x := f)
    (by simpa using at_)
  have eq' := Except.ok.inj (eq.symm.trans (same f hcf hne))
  subst eq'
  simpa using atG

private theorem persistent_keptExact {steps : Array ResidentLinker.Step}
    {m out : Fir.Wasm.Module} (ok : applyPersistentPlan steps m = .ok out) :
    KeptExact m.functions out.functions := by
  unfold applyPersistentPlan at ok
  peel ok
  all_goals cases ok
  · exact .refl _
  all_goals
    exact (KeptExact.mapM (by assumption) fun f hcf _ =>
      rewriteFunctionBatch_of_callFree _ f hcf).trans (.append _ _)

/-! ## 3b. Metadata preservation (`dataSegments`, `initializers`) across every linker step -/

section MetaPreservation

/-- A linker step preserves `dataSegments`, `initializers`, and `globals`. -/
private abbrev PreservesMeta {ε : Type} (link : Fir.Wasm.Module → Except ε Fir.Wasm.Module) : Prop :=
  ∀ m, Post (fun out => out.dataSegments = m.dataSegments ∧ out.initializers = m.initializers ∧
    out.globals = m.globals) (link m)

/-- A linker step preserves `dataSegments` and `initializers` (may add globals). -/
private abbrev PreservesMeta2 {ε : Type} (link : Fir.Wasm.Module → Except ε Fir.Wasm.Module) : Prop :=
  ∀ m, Post (fun out => out.dataSegments = m.dataSegments ∧ out.initializers = m.initializers) (link m)

local macro "meta_step" : tactic => `(tactic| (
  intro m
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals exact ⟨rfl, rfl, rfl⟩))

private theorem meta_allocator : PreservesMeta2 (ResidentAllocator.install · false) := by
  intro m; unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]; post; all_goals exact ⟨rfl, rfl⟩
private theorem meta_bigNumeric : PreservesMeta (ResidentBigNumeric.internalize · false) := by
  unfold ResidentBigNumeric.internalize; meta_step
private theorem meta_constructors : PreservesMeta (ResidentConstructor.internalizeConstructors · false) := by
  unfold ResidentConstructor.internalizeConstructors; meta_step
private theorem meta_natArith : PreservesMeta (ResidentNatArithmetic.internalizeAvailable · false) := by
  unfold ResidentNatArithmetic.internalizeAvailable; meta_step
private theorem meta_natMod : PreservesMeta (ResidentNatMod.internalize · false) := by
  unfold ResidentNatMod.internalize; meta_step
private theorem meta_natModAvail : PreservesMeta (ResidentNatMod.internalizeAvailable · false) := by
  unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize; meta_step
private theorem meta_natShift : PreservesMeta (ResidentNatShift.internalizeAvailable · false) := by
  unfold ResidentNatShift.internalizeAvailable; meta_step
private theorem meta_numeric : PreservesMeta (ResidentNumeric.internalize · false) := by
  unfold ResidentNumeric.internalize; meta_step
private theorem meta_numericAvail : PreservesMeta (ResidentNumeric.internalizeAvailable · false) := by
  unfold ResidentNumeric.internalizeAvailable; meta_step
private theorem meta_increments : PreservesMeta (ResidentReferenceCount.internalizeIncrements · false) := by
  unfold ResidentReferenceCount.internalizeIncrements; meta_step
private theorem meta_usize : PreservesMeta (ResidentUSize.internalizeAvailable · false) := by
  unfold ResidentUSize.internalizeAvailable; meta_step
private theorem meta_releases : PreservesMeta (ResidentRelease.internalizeReleases · false) := by
  unfold ResidentRelease.internalizeReleases; meta_step
private theorem meta_partialApps : PreservesMeta (ResidentClosureAllocation.internalizePartialApplications · false) := by
  unfold ResidentClosureAllocation.internalizePartialApplications; meta_step
private theorem meta_platform : PreservesMeta (ResidentPlatform.internalizeAvailable · false) := by
  intro m; unfold ResidentPlatform.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post
  · unfold ResidentPlatform.internalize; simp only [Bool.false_eq_true, ite_false]; post; all_goals exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

section
open private internalizeSelected from Fir.Wasm.Emit.ResidentArray
private theorem meta_array_sel (ds : Array Name) (c : _) : PreservesMeta (internalizeSelected · ds c false) := by
  unfold internalizeSelected; meta_step
private theorem meta_array : PreservesMeta (ResidentArray.internalize · false) := meta_array_sel _ _
private theorem meta_array_trusted : PreservesMeta (ResidentArray.internalizeTrusted · false) := meta_array_sel _ _
private theorem meta_array_avail : PreservesMeta (ResidentArray.internalizeAvailable · false) := by
  intro m; unfold ResidentArray.internalizeAvailable; exact meta_array_sel _ _ m
private theorem meta_array_availTrusted : PreservesMeta (ResidentArray.internalizeAvailableTrusted · false) := by
  intro m; unfold ResidentArray.internalizeAvailableTrusted; exact meta_array_sel _ _ m
end

section
open private internalizeSelected from Fir.Wasm.Emit.ResidentFallback
private theorem meta_fallback_sel (ds : Array Name) : PreservesMeta (internalizeSelected · ds false) := by
  unfold internalizeSelected; meta_step
private theorem meta_fallback : PreservesMeta (ResidentFallback.internalize · false) := meta_fallback_sel _
private theorem meta_fallback_avail : PreservesMeta (ResidentFallback.internalizeAvailable · false) := by
  intro m; unfold ResidentFallback.internalizeAvailable; post
  all_goals first | exact meta_fallback_sel _ m | exact ⟨rfl, rfl, rfl⟩
end

section
open private internalizeSelected from Fir.Wasm.Emit.ResidentFixedWidth
private theorem meta_fixedWidth_sel (ds : Array Name) : PreservesMeta (internalizeSelected · ds false) := by
  unfold internalizeSelected; meta_step
private theorem meta_fixedWidth : PreservesMeta (ResidentFixedWidth.internalizeAvailable · false) := by
  intro m; unfold ResidentFixedWidth.internalizeAvailable; post
  all_goals first | exact meta_fixedWidth_sel _ m | exact ⟨rfl, rfl, rfl⟩
end

section
open private internalizeOperation internalizeOperationWithCallSiteRewrites
  internalizeOperationUnchecked internalizeOperationsUnchecked validateOutput
  installClosureApplicationGlobals isClosureApplicationOperation from Fir.Wasm.Emit.ResidentRuntime
private theorem meta_rt_out {a : Fir.Wasm.Module} (m : Fir.Wasm.Module)
    (h : m.dataSegments = a.dataSegments ∧ m.initializers = a.initializers ∧ m.globals = a.globals) :
    Post (fun out => out.dataSegments = a.dataSegments ∧ out.initializers = a.initializers ∧ out.globals = a.globals)
      (validateOutput false m) := by
  unfold validateOutput; simp only [Bool.false_eq_true, ite_false]; exact .pure h
private theorem meta_rt_out2 {a : Fir.Wasm.Module} (m : Fir.Wasm.Module)
    (h : m.dataSegments = a.dataSegments ∧ m.initializers = a.initializers) :
    Post (fun out => out.dataSegments = a.dataSegments ∧ out.initializers = a.initializers)
      (validateOutput false m) := by
  unfold validateOutput; simp only [Bool.false_eq_true, ite_false]; exact .pure h
private theorem meta_rt_getObjTagNat : PreservesMeta (ResidentRuntime.internalizeGetObjTagNat · false) := by
  intro m; unfold ResidentRuntime.internalizeGetObjTagNat; post
  all_goals first | exact meta_rt_out _ ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, rfl⟩
private theorem meta_rt_opUnchecked (op n f) : PreservesMeta (internalizeOperationUnchecked op n f) := by
  intro m; unfold internalizeOperationUnchecked; post; all_goals exact ⟨rfl, rfl, rfl⟩
private theorem meta_rt_getTag : PreservesMeta (ResidentRuntime.internalizeGetTag · false) := by
  intro m; unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites; post
  rename_i e; have h := meta_rt_opUnchecked _ _ _ _ _ e; exact meta_rt_out _ h
private theorem meta_rt_isShared : PreservesMeta (ResidentRuntime.internalizeIsShared · false) := by
  intro m; unfold ResidentRuntime.internalizeIsShared internalizeOperation; post
  rename_i e; have h := meta_rt_opUnchecked _ _ _ _ _ e; exact meta_rt_out _ h
private theorem meta_rt_batch (bs) : PreservesMeta (internalizeOperationsUnchecked bs) := by
  intro m; unfold internalizeOperationsUnchecked; refine Post.ite (fun _ => .pure ⟨rfl, rfl, rfl⟩) (fun _ => ?_)
  post; all_goals exact ⟨rfl, rfl, rfl⟩
private theorem meta_rt_readProj : PreservesMeta (ResidentRuntime.internalizeReadProjections · false) := by
  intro m; unfold ResidentRuntime.internalizeReadProjections; post
  rename_i e; have h := meta_rt_batch _ _ _ e; exact meta_rt_out _ h
private theorem meta_rt_closProj : PreservesMeta2 (ResidentRuntime.internalizeClosureProjections · false) := by
  intro m; unfold ResidentRuntime.internalizeClosureProjections
  post
  all_goals
    rename_i e
    have h1 := meta_rt_batch _ _ _ e
    cases hc : m.runtimeOperations.any isClosureApplicationOperation <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 <;>
      exact meta_rt_out2 _ ⟨h1.1, h1.2.1⟩
private theorem meta_rt_closMatch : PreservesMeta2 (ResidentRuntime.internalizeClosureMatches · false) := by
  intro m; unfold ResidentRuntime.internalizeClosureMatches; post
  all_goals first | exact ⟨rfl, rfl⟩ | (rename_i e; have h := meta_rt_batch _ _ _ e; exact meta_rt_out2 _ ⟨h.1, h.2.1⟩)
end

section
open private internalizeBindings from Fir.Wasm.Emit.ResidentMutation
private theorem meta_mut_bind (bs) : PreservesMeta (internalizeBindings bs) := by
  intro m; unfold internalizeBindings; post; exact ⟨rfl, rfl, rfl⟩
private theorem meta_setters : PreservesMeta (ResidentMutation.internalizeSetters · false) := by
  intro m; unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]
  post; all_goals exact meta_mut_bind _ _ _ ‹_›
private theorem meta_tagSetters : PreservesMeta (ResidentMutation.internalizeTagSetters · false) := by
  intro m; unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]
  post; all_goals exact meta_mut_bind _ _ _ ‹_›
end

section
open private internalizeMatching from Fir.Wasm.Emit.ResidentLiteral
private theorem meta_lit (p) : PreservesMeta (internalizeMatching p · false) := by
  unfold internalizeMatching; meta_step
private theorem meta_immNat : PreservesMeta (ResidentLiteral.internalizeImmediateNaturals · false) := meta_lit _
private theorem meta_strLit : PreservesMeta (ResidentLiteral.internalizeStrings · false) := meta_lit _
end

private theorem meta_scalarBox_ops (ops : Array RuntimeOp) :
    PreservesMeta (ResidentScalarBox.internalizeOperations · ops false) := by
  intro m; unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]; post; all_goals exact ⟨rfl, rfl, rfl⟩

private theorem meta_scalarBox : PreservesMeta (ResidentScalarBox.internalizeAvailable · false) := by
  intro m; unfold ResidentScalarBox.internalizeAvailable; exact meta_scalarBox_ops _ m

section
open private internalizeRuntimeOne internalizeRuntime from Fir.Wasm.Emit.ResidentFloat
private theorem meta_float_one (op) : PreservesMeta (internalizeRuntimeOne · op) := by
  intro m; unfold internalizeRuntimeOne; post; all_goals exact ⟨rfl, rfl, rfl⟩
private theorem meta_float_rt : PreservesMeta internalizeRuntime := by
  intro m; unfold internalizeRuntime; dsimp only; rw [← Array.foldlM_toList]
  suffices ∀ (xs : List RuntimeOp) (m : Fir.Wasm.Module),
      Post (fun out => out.dataSegments = m.dataSegments ∧ out.initializers = m.initializers ∧
        out.globals = m.globals)
        (xs.foldlM internalizeRuntimeOne m) from this _ m
  intro xs; induction xs with
  | nil => intro m; exact .pure ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    intro m; rw [List.foldlM_cons]
    exact .bind _ (meta_float_one x m) fun a ha => fun out ho =>
      ⟨(ih a out ho).1.trans ha.1, (ih a out ho).2.1.trans ha.2.1, (ih a out ho).2.2.trans ha.2.2⟩
private theorem meta_float : PreservesMeta (ResidentFloat.internalize · false) := by
  intro m; unfold ResidentFloat.internalize; simp only [Bool.false_eq_true, ite_false]
  post; all_goals exact meta_float_rt m _ ‹_›
private theorem meta_float_avail : PreservesMeta (ResidentFloat.internalizeAvailable · false) := by
  intro m; unfold ResidentFloat.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact meta_float_rt m _ ‹_›
end

section
open private internalizeSelected from Fir.Wasm.Emit.ResidentString
private theorem meta_ensure_str (ds : Array Name) : PreservesMeta (ResidentString.ensureHelpers · ds) := by
  intro m; unfold ResidentString.ensureHelpers; post; all_goals exact ⟨rfl, rfl, rfl⟩
private theorem meta_str_sel (ds : Array Name) : PreservesMeta (internalizeSelected · ds false) := by
  intro m; unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    first
      | exact ⟨rfl, rfl, rfl⟩
      | (have h1 := Post.mapError (meta_increments m) _ ‹_›
         have h2 := Post.mapError (meta_scalarBox_ops _ _) _ ‹_›
         exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩)
      | exact Post.mapError (meta_increments m) _ ‹_›
      | exact Post.mapError (meta_scalarBox_ops _ m) _ ‹_›
private theorem meta_string : PreservesMeta (ResidentString.internalize · false) := meta_str_sel _
private theorem meta_string_avail : PreservesMeta (ResidentString.internalizeAvailable · false) := by
  intro m; unfold ResidentString.internalizeAvailable; post
  · exact ⟨rfl, rfl, rfl⟩
  · exact meta_str_sel _ m
private theorem meta_name : PreservesMeta (ResidentName.internalizeAvailable · false) := by
  intro m; unfold ResidentName.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact Post.mapError (meta_ensure_str _ _) _ ‹_›
private theorem meta_hash : PreservesMeta (ResidentHash.internalizeAvailable · false) := by
  intro m; unfold ResidentHash.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact Post.mapError (meta_ensure_str _ _) _ ‹_›
end

section
open private internalizeSelected from Fir.Wasm.Emit.ResidentByteArray
private theorem meta_ba_sel (ds : Array Name) (c : _) : PreservesMeta (internalizeSelected · ds c false) := by
  unfold internalizeSelected; meta_step
private theorem meta_ba_avail : PreservesMeta (ResidentByteArray.internalizeAvailable · false) := by
  intro m; unfold ResidentByteArray.internalizeAvailable; post
  all_goals first
    | exact ⟨rfl, rfl, rfl⟩
    | exact meta_ba_sel _ _ m
    | (rename_i e; have h1 := Post.mapError (meta_scalarBox_ops _ m) _ e
       exact fun out ho => ⟨(meta_ba_sel _ _ _ out ho).1.trans h1.1,
         (meta_ba_sel _ _ _ out ho).2.1.trans h1.2.1, (meta_ba_sel _ _ _ out ho).2.2.trans h1.2.2⟩)
private theorem meta_ba_availTrusted : PreservesMeta (ResidentByteArray.internalizeAvailableTrusted · false) := by
  intro m; unfold ResidentByteArray.internalizeAvailableTrusted; post
  all_goals first
    | exact ⟨rfl, rfl, rfl⟩
    | exact meta_ba_sel _ _ m
    | (rename_i e; have h1 := Post.mapError (meta_scalarBox_ops _ m) _ e
       exact fun out ho => ⟨(meta_ba_sel _ _ _ out ho).1.trans h1.1,
         (meta_ba_sel _ _ _ out ho).2.1.trans h1.2.1, (meta_ba_sel _ _ _ out ho).2.2.trans h1.2.2⟩)
end

private theorem meta_cacheRewind (n : Nat) :
    PreservesMeta2 (installCacheAwareRewind · n) := by
  intro m; unfold installCacheAwareRewind; post; all_goals exact ⟨rfl, rfl⟩

private theorem meta_cacheSets : PreservesMeta2 (ResidentCache.internalizeCacheSets · false) := by
  intro m; unfold ResidentCache.internalizeCacheSets; simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (rename_i e; have h := meta_cacheRewind _ _ _ e; exact h)

private theorem step_preserves_data_and_init (step : ResidentLinker.Step)
    (m out : Fir.Wasm.Module) (ok : applyStep false step m = .ok out) :
    out.dataSegments = m.dataSegments ∧ out.initializers = m.initializers ∧
      (step ≠ .allocator → step ≠ .closureProjections → step ≠ .closureMatches →
        step ≠ .cacheSets → out.globals = m.globals) := by
  have hLift : ∀ (s : ResidentLinker.Step) {ε : Type} {f : Fir.Wasm.Module → Except ε Fir.Wasm.Module},
      PreservesMeta f →
      Post (fun out => out.dataSegments = m.dataSegments ∧ out.initializers = m.initializers ∧
        (s ≠ .allocator → s ≠ .closureProjections → s ≠ .closureMatches →
          s ≠ .cacheSets → out.globals = m.globals)) (f m) :=
    fun _ {_} {_} hf o ho => let h := hf m o ho; ⟨h.1, h.2.1, fun _ _ _ _ => h.2.2⟩
  have hPost : Post (fun out => out.dataSegments = m.dataSegments ∧ out.initializers = m.initializers ∧
      (step ≠ .allocator → step ≠ .closureProjections → step ≠ .closureMatches →
        step ≠ .cacheSets → out.globals = m.globals))
      (applyStep false step m) := by
    cases step with
    | getTag => unfold applyStep; exact transform_post (hLift _ meta_rt_getTag)
    | isShared => unfold applyStep; exact transform_post (hLift _ meta_rt_isShared)
    | getObjTagNatAvailable => unfold applyStep; exact transform_post (hLift _ meta_rt_getObjTagNat)
    | readProjections => unfold applyStep; exact transform_post (hLift _ meta_rt_readProj)
    | closureProjections =>
      unfold applyStep
      exact transform_post (fun o ho =>
        let h := meta_rt_closProj m o ho; ⟨h.1, h.2, fun _ hne _ _ => absurd rfl hne⟩)
    | closureMatches =>
      unfold applyStep
      exact transform_post (fun o ho =>
        let h := meta_rt_closMatch m o ho; ⟨h.1, h.2, fun _ _ hne _ => absurd rfl hne⟩)
    | allocator =>
      unfold applyStep
      exact transform_post (fun o ho =>
        let h := meta_allocator m o ho; ⟨h.1, h.2, fun hne _ _ _ => absurd rfl hne⟩)
    | constructors => unfold applyStep; exact transform_post (hLift _ meta_constructors)
    | immediateNaturals => unfold applyStep; exact transform_post (hLift _ meta_immNat)
    | partialApplications => unfold applyStep; exact transform_post (hLift _ meta_partialApps)
    | setters => unfold applyStep; exact transform_post (hLift _ meta_setters)
    | increments => unfold applyStep; exact transform_post (hLift _ meta_increments)
    | releases => unfold applyStep; exact transform_post (hLift _ meta_releases)
    | tagSetters => unfold applyStep; exact transform_post (hLift _ meta_tagSetters)
    | cacheSets =>
      unfold applyStep
      exact transform_post (fun o ho =>
        let h := meta_cacheSets m o ho; ⟨h.1, h.2, fun _ _ _ hne => absurd rfl hne⟩)
    | scalarBoxesAvailable => unfold applyStep; exact transform_post (hLift _ meta_scalarBox)
    | numericStrict => unfold applyStep; exact transform_post (hLift _ meta_numeric)
    | numericAvailable => unfold applyStep; exact transform_post (hLift _ meta_numericAvail)
    | bigNumeric => unfold applyStep; exact transform_post (hLift _ meta_bigNumeric)
    | natArithmeticAvailable => unfold applyStep; exact transform_post (hLift _ meta_natArith)
    | fixedWidthAvailable => unfold applyStep; exact transform_post (hLift _ meta_fixedWidth)
    | stringOperations => unfold applyStep; exact transform_post (hLift _ meta_string)
    | stringOperationsAvailable => unfold applyStep; exact transform_post (hLift _ meta_string_avail)
    | hashAvailable => unfold applyStep; exact transform_post (hLift _ meta_hash)
    | nameAvailable => unfold applyStep; exact transform_post (hLift _ meta_name)
    | stringLiterals => unfold applyStep; exact transform_post (hLift _ meta_strLit)
    | fallbacks => unfold applyStep; exact transform_post (hLift _ meta_fallback)
    | fallbacksAvailable => unfold applyStep; exact transform_post (hLift _ meta_fallback_avail)
    | floatStrict => unfold applyStep; exact transform_post (hLift _ meta_float)
    | floatAvailable => unfold applyStep; exact transform_post (hLift _ meta_float_avail)
    | arraysStrict => unfold applyStep; exact transform_post (hLift _ meta_array)
    | arraysAvailable => unfold applyStep; exact transform_post (hLift _ meta_array_avail)
    | arraysTrustedStrict => unfold applyStep; exact transform_post (hLift _ meta_array_trusted)
    | arraysTrustedAvailable => unfold applyStep; exact transform_post (hLift _ meta_array_availTrusted)
    | byteArraysAvailable => unfold applyStep; exact transform_post (hLift _ meta_ba_avail)
    | byteArraysTrustedAvailable => unfold applyStep; exact transform_post (hLift _ meta_ba_availTrusted)
    | natModStrict => unfold applyStep; exact transform_post (hLift _ meta_natMod)
    | natModAvailable => unfold applyStep; exact transform_post (hLift _ meta_natModAvail)
    | natShiftAvailable => unfold applyStep; exact transform_post (hLift _ meta_natShift)
    | platformAvailable => unfold applyStep; exact transform_post (hLift _ meta_platform)
    | usizeAvailable => unfold applyStep; exact transform_post (hLift _ meta_usize)
    | directSelfTailCallsRequired =>
      unfold applyStep; dsimp only; post
      all_goals
        rename_i e _
        replace e := CompiledAbi.mapError_ok e
        unfold TailCall.eliminateDirectSelfCalls at e
        cases e; exact ⟨rfl, rfl, fun _ _ _ _ => rfl⟩
    | directSelfTailCallsAvailable =>
      unfold applyStep; dsimp only; post
      rename_i e
      replace e := CompiledAbi.mapError_ok e
      unfold TailCall.eliminateDirectSelfCalls at e
      cases e; exact ⟨rfl, rfl, fun _ _ _ _ => rfl⟩
  exact hPost out ok

end MetaPreservation

private theorem applySteps_preserves_data_and_init (steps : List ResidentLinker.Step) :
    ∀ {m out : Fir.Wasm.Module}, applySteps false steps m = .ok out →
      out.dataSegments = m.dataSegments ∧ out.initializers = m.initializers ∧
      ((∀ s ∈ steps, s ≠ .allocator ∧ s ≠ .closureProjections ∧ s ≠ .closureMatches ∧
        s ≠ .cacheSets) → out.globals = m.globals) := by
  induction steps with
  | nil => intro m out ok; cases ok; exact ⟨rfl, rfl, fun _ => rfl⟩
  | cons s rest ih =>
    intro m out ok
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := boundOk ok
    have p1 := step_preserves_data_and_init s m mid h1
    have p2 := ih h2
    refine ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, fun hAll => ?_⟩
    have hs := hAll s (by simp)
    exact (p2.2.2 fun t ht => hAll t (List.mem_cons_of_mem _ ht)).trans
      (p1.2.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2)

private theorem persistent_preserves_data_and_init {steps : Array ResidentLinker.Step}
    {m out : Fir.Wasm.Module} (ok : applyPersistentPlan steps m = .ok out) :
    out.dataSegments = m.dataSegments ∧ out.initializers = m.initializers := by
  have hPost : Post (fun out => out.dataSegments = m.dataSegments ∧ out.initializers = m.initializers)
      (applyPersistentPlan steps m) := by
    unfold applyPersistentPlan
    post
    all_goals first
      | exact ⟨rfl, rfl⟩
      | (have h := applySteps_preserves_data_and_init _ ‹applySteps _ _ _ = .ok _›; exact ⟨h.1, h.2.1⟩)
  exact hPost out ok

private theorem persistent_preserves_globals {steps : Array ResidentLinker.Step}
    (hNoGlob : ∀ s ∈ steps.toList, s ≠ .allocator ∧ s ≠ .closureProjections ∧
      s ≠ .closureMatches ∧ s ≠ .cacheSets)
    {m out : Fir.Wasm.Module} (ok : applyPersistentPlan steps m = .ok out) :
    out.globals = m.globals := by
  have hPost : Post (fun out => out.globals = m.globals) (applyPersistentPlan steps m) := by
    unfold applyPersistentPlan
    post
    all_goals first
      | exact rfl
      | (have h := applySteps_preserves_data_and_init _ ‹applySteps _ _ _ = .ok _›; exact h.2.2 hNoGlob)
  exact hPost out ok

private theorem applyStepsPlanned_preserves_data_and_init (n : Nat) (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) {m out : Fir.Wasm.Module},
      applyStepsPlanned n steps pending m = .ok out →
      out.dataSegments = m.dataSegments ∧ out.initializers = m.initializers := by
  induction steps with
  | nil =>
    intro pending m out ok
    rw [applyStepsPlanned] at ok
    exact persistent_preserves_data_and_init ok
  | cons s rest ih =>
    intro pending m out ok
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, h1, ok⟩ := boundOk ok
      have p1 := persistent_preserves_data_and_init h1
      have p3 := ih #[] ok
      exact ⟨p3.1.trans p1.1, p3.2.trans p1.2⟩
    split at ok
    · obtain ⟨a, h1, ok⟩ := boundOk ok
      obtain ⟨b, h2, ok⟩ := boundOk ok
      have p1 := persistent_preserves_data_and_init h1
      have p2 := step_preserves_data_and_init s a b h2
      have p3 := ih #[] ok
      exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.trans (p2.2.1.trans p1.2)⟩
    · exact ih _ ok

/-! ## 4. Pre-`.cacheSets` trace on closed, runtime-op-free modules -/

private theorem noRuntimeCall_appendFunction (desc : ResidentPanicReport.Descriptor) :
    NoRuntimeCall (ResidentPanicReport.appendFunction desc).body := by
  apply noRuntimeCall_of_listBool
  simp [ResidentPanicReport.appendFunction, requireField, appendRecord,
    appendRecord.header, appendRecord.overflowWhen, noRuntimeCallInstBool, noRuntimeCallListBool]

private theorem noRuntimeCall_resetFunction (desc : ResidentPanicReport.Descriptor) :
    NoRuntimeCall (ResidentPanicReport.resetFunction desc).body := by
  apply noRuntimeCall_of_listBool
  simp [ResidentPanicReport.resetFunction, noRuntimeCallInstBool, noRuntimeCallListBool]

private theorem noRuntimeCall_allocatorFunctions (frontierIndex : Nat) :
    ∀ f ∈ ResidentAllocator.functions frontierIndex, NoRuntimeCall f.body := by
  intro f hf
  simp only [ResidentAllocator.functions, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (apply noRuntimeCall_of_listBool; simp [ResidentAllocator.frontierFunction,
      ResidentAllocator.setFrontierFunction, ResidentAllocator.rewindFunction,
      ResidentAllocator.allocateFunction, ResidentAllocator.oomTrapFunction,
      ResidentAllocator.oomWhenTrue, ResidentAllocator.store8Function,
      ResidentAllocator.store16Function, ResidentAllocator.store32Function,
      ResidentAllocator.store64Function, ResidentAllocator.recycleFunction,
      ResidentAllocator.clearFreeListsBody, trapWhenTrue, requireAligned,
      pagesForEnd, ResidentAllocator.bucketAddressBody,
      ResidentAllocator.validateCandidateBody, ResidentAllocator.reuseSearchBody,
      noRuntimeCallInstBool, noRuntimeCallListBool])

theorem callFree_frontierFunction (idx : Nat) :
    CallFree (ResidentAllocator.frontierFunction idx).body := by
  intro i hi
  simp only [ResidentAllocator.frontierFunction, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> rw [CallFreeInst.eq_def] <;> trivial

theorem callFree_setFrontierFunction (idx : Nat) :
    CallFree (ResidentAllocator.setFrontierFunction idx).body := by
  intro i hi
  simp only [ResidentAllocator.setFrontierFunction, trapWhenTrue, requireAligned, pagesForEnd,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals first
    | (rw [CallFreeInst.eq_def]; trivial)
    | (rw [CallFreeInst.eq_def]; constructor
       · intro j hj; simp at hj; subst j; rw [CallFreeInst.eq_def]; trivial
       · intro j hj; simp at hj)

section EmptyRewrites

section CtorRewrite
open private rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentConstructor
mutual
private theorem ctorRewriteInst_empty (i : Fir.Wasm.Instruction) :
    rewriteInstruction (Std.HashMap.emptyWithCapacity 0) i = i := by
  cases i with
  | call t =>
    cases t with
    | declaration _ => rw [rewriteInstruction.eq_def]
    | runtime op =>
      rw [rewriteInstruction.eq_def]; dsimp only
      have hNone : (Std.HashMap.emptyWithCapacity 0 : Std.HashMap RuntimeOp Name).get? op = none :=
        Std.HashMap.getElem?_emptyWithCapacity
      rw [hNone]
  | block _ body | loop _ body =>
    rw [rewriteInstruction.eq_def]; simp only [ctorRewriteInsts_empty body]
  | ifElse t e =>
    rw [rewriteInstruction.eq_def]; simp only [ctorRewriteInsts_empty t, ctorRewriteInsts_empty e]
  | _ => rw [rewriteInstruction.eq_def]
termination_by sizeOf i
private theorem ctorRewriteInsts_empty (is : List Fir.Wasm.Instruction) :
    is.map (rewriteInstruction (Std.HashMap.emptyWithCapacity 0)) = is := by
  cases is with
  | nil => rfl
  | cons i rest => rw [List.map_cons, ctorRewriteInst_empty i, ctorRewriteInsts_empty rest]
termination_by sizeOf is
end
private theorem ctorRewriteFn_empty (f : Fir.Wasm.Function) :
    rewriteFunction (Std.HashMap.emptyWithCapacity 0) f = f := by
  unfold rewriteFunction; cases f; simp [ctorRewriteInsts_empty]
end CtorRewrite

section LitRewrite
open private rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentLiteral
mutual
private theorem litRewriteInst_empty (i : Fir.Wasm.Instruction) :
    rewriteInstruction (Std.HashMap.emptyWithCapacity 0) i = i := by
  cases i with
  | call t =>
    cases t with
    | declaration _ => rw [rewriteInstruction.eq_def]
    | runtime op =>
      rw [rewriteInstruction.eq_def]; dsimp only
      have hNone : (Std.HashMap.emptyWithCapacity 0 : Std.HashMap RuntimeOp Name).get? op = none :=
        Std.HashMap.getElem?_emptyWithCapacity
      rw [hNone]
  | block _ body | loop _ body =>
    rw [rewriteInstruction.eq_def]; simp only [litRewriteInsts_empty body]
  | ifElse t e =>
    rw [rewriteInstruction.eq_def]; simp only [litRewriteInsts_empty t, litRewriteInsts_empty e]
  | _ => rw [rewriteInstruction.eq_def]
termination_by sizeOf i
private theorem litRewriteInsts_empty (is : List Fir.Wasm.Instruction) :
    is.map (rewriteInstruction (Std.HashMap.emptyWithCapacity 0)) = is := by
  cases is with
  | nil => rfl
  | cons i rest => rw [List.map_cons, litRewriteInst_empty i, litRewriteInsts_empty rest]
termination_by sizeOf is
end
private theorem litRewriteFn_empty (f : Fir.Wasm.Function) :
    rewriteFunction (Std.HashMap.emptyWithCapacity 0) f = f := by
  unfold rewriteFunction; cases f; simp [litRewriteInsts_empty]
end LitRewrite

section PartAppRewrite
open private rewriteInstruction rewriteInstructions RewriteBinding collectHelperKeys
  from Fir.Wasm.Emit.ResidentClosureAllocation
mutual
private theorem partAppRewriteInsts_empty (is : List Fir.Wasm.Instruction) :
    rewriteInstructions (Std.HashMap.emptyWithCapacity 0) is = is := by
  rw [rewriteInstructions.eq_def]
  cases is with
  | nil => rfl
  | cons i rest =>
    rw [List.flatMap_cons, partAppRewriteInst_empty i, List.singleton_append,
      ← rewriteInstructions.eq_def]
    exact congrArg (i :: ·) (partAppRewriteInsts_empty rest)
termination_by sizeOf is
private theorem partAppRewriteInst_empty (i : Fir.Wasm.Instruction) :
    rewriteInstruction (Std.HashMap.emptyWithCapacity 0) i = [i] := by
  cases i with
  | call t =>
    cases t with
    | declaration _ => rw [rewriteInstruction.eq_def]
    | runtime op =>
      rw [rewriteInstruction.eq_def]; dsimp only
      have hNone : (Std.HashMap.emptyWithCapacity 0 : Std.HashMap RuntimeOp RewriteBinding).get? op = none :=
        Std.HashMap.getElem?_emptyWithCapacity
      rw [hNone]
  | block _ body | loop _ body =>
    rw [rewriteInstruction.eq_def]; simp only [partAppRewriteInsts_empty body]
  | ifElse t e =>
    rw [rewriteInstruction.eq_def]; simp only [partAppRewriteInsts_empty t, partAppRewriteInsts_empty e]
  | _ => rw [rewriteInstruction.eq_def]
termination_by sizeOf i
end
private theorem collectHelperKeys_empty : collectHelperKeys #[] = #[] := rfl
private theorem partAppRewriteFns_empty (fs : Array Fir.Wasm.Function) :
    fs.map (fun fn => { fn with body := rewriteInstructions (Std.HashMap.emptyWithCapacity 0) fn.body }) =
      fs := by
  refine (Array.map_congr_left fun f _ => ?_).trans (Array.map_id _)
  cases f; simp [partAppRewriteInsts_empty]
end PartAppRewrite

section MutRewrite
open private rewriteInstruction from Fir.Wasm.Emit.ResidentMutation
mutual
private theorem mutRewriteInst_empty (i : Fir.Wasm.Instruction) :
    rewriteInstruction (Std.HashMap.emptyWithCapacity 0) i = i := by
  cases i with
  | call t =>
    cases t with
    | declaration _ => rw [rewriteInstruction.eq_def]
    | runtime op =>
      rw [rewriteInstruction.eq_def]; dsimp only
      have hNone : (Std.HashMap.emptyWithCapacity 0 : Std.HashMap RuntimeOp Name).get? op = none :=
        Std.HashMap.getElem?_emptyWithCapacity
      rw [hNone]
  | block _ body | loop _ body =>
    rw [rewriteInstruction.eq_def]; simp only [mutRewriteInsts_empty body]
  | ifElse t e =>
    rw [rewriteInstruction.eq_def]; simp only [mutRewriteInsts_empty t, mutRewriteInsts_empty e]
  | _ => rw [rewriteInstruction.eq_def]
termination_by sizeOf i
private theorem mutRewriteInsts_empty (is : List Fir.Wasm.Instruction) :
    is.map (rewriteInstruction (Std.HashMap.emptyWithCapacity 0)) = is := by
  cases is with
  | nil => rfl
  | cons i rest => rw [List.map_cons, mutRewriteInst_empty i, mutRewriteInsts_empty rest]
termination_by sizeOf is
end
private theorem mutRewriteFns_empty (fs : Array Fir.Wasm.Function) :
    fs.map (fun fn => { fn with body := fn.body.map (rewriteInstruction (Std.HashMap.emptyWithCapacity 0)) }) =
      fs := by
  refine (Array.map_congr_left fun f _ => ?_).trans (Array.map_id _)
  cases f; simp [mutRewriteInsts_empty]
end MutRewrite

end EmptyRewrites

section PreCacheSteps
open private internalizeBindings from Fir.Wasm.Emit.ResidentMutation

private theorem array_mapIdxM_empty {ε α β : Type} (f : Nat → α → Except ε β) :
    (#[] : Array α).mapIdxM f = .ok #[] := rfl

private theorem array_foldlM_empty {ε α β : Type} (f : β → α → Except ε β) (init : β) :
    (#[] : Array α).foldlM f init = .ok init := rfl

private theorem array_foldl_empty0 {α β : Type} (f : β → α → β) (init : β) :
    Array.foldl f init #[] 0 0 = init := rfl

private theorem updateRuntimeOps_empty :
    Fir.Wasm.updateRuntimeOps #[] #[] #[] = #[] := rfl

private theorem preCache_step_invariant
    (step : ResidentLinker.Step)
    (hStep : step ∈ [ResidentLinker.Step.getObjTagNatAvailable, .readProjections,
      .allocator, .closureProjections, .closureMatches, .constructors,
      .immediateNaturals, .partialApplications, .setters, .increments, .releases,
      .tagSetters])
    {m out : Fir.Wasm.Module}
    (hImp : m.imports = #[]) (hOps : m.runtimeOperations = #[])
    (hAll : ∀ f ∈ m.functions, NoRuntimeCall f.body)
    (hDesc : m.closureDescriptors = #[])
    (ok : applyStep false step m = .ok out) :
    out.imports = #[] ∧ out.runtimeOperations = #[] ∧
    out.closureDescriptors = #[] ∧
    (step ≠ .allocator → out.globals = m.globals) ∧
    (∀ f ∈ out.functions, NoRuntimeCall f.body) ∧
    (∀ f ∈ m.functions, f ∈ out.functions) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hStep
  rcases hStep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    unfold ResidentRuntime.internalizeGetObjTagNat at ok
    simp [hImp, validateInput, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    cases ok; exact ⟨hImp, hOps, hDesc, fun _ => rfl, hAll, fun _ h => h⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    have hP : Post (fun out => out = m) (ResidentRuntime.internalizeReadProjections m false) := by
      unfold ResidentRuntime.internalizeReadProjections
      simp only [hOps, Array.filter_empty, array_mapM_empty_eq, validateInput, validateOutput,
        internalizeOperationsUnchecked, Bool.false_eq_true, ite_false]
      post
      all_goals
        rename_i h2 _ h1
        cases h2
        simp [Pure.pure, Except.pure] at h1
        exact h1.symm
    cases hP out ok
    exact ⟨hImp, hOps, hDesc, fun _ => rfl, hAll, fun _ h => h⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    have hP : Post (fun out =>
        out.imports = #[] ∧ out.runtimeOperations = #[] ∧
        out.closureDescriptors = #[] ∧
        (∀ f ∈ out.functions, NoRuntimeCall f.body) ∧
        (∀ f ∈ m.functions, f ∈ out.functions))
        (ResidentAllocator.install m false) := by
      unfold ResidentAllocator.install
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals
        refine ⟨hImp, hOps, hDesc, ?_, fun f hf => Array.mem_append.mpr (.inl hf)⟩
        intro f hf
        rcases Array.mem_append.mp hf with hf | hf
        · exact hAll f hf
        · exact noRuntimeCall_allocatorFunctions _ f hf
    obtain ⟨a, b, c, d, e⟩ := hP out ok
    exact ⟨a, b, c, fun h => False.elim (h rfl), d, e⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    have hP : Post (fun out => out = m) (ResidentRuntime.internalizeClosureProjections m false) := by
      unfold ResidentRuntime.internalizeClosureProjections
      simp only [hOps, Array.any_empty, Array.filter_empty, array_mapM_empty_eq,
        validateInput, validateOutput, internalizeOperationsUnchecked,
        Bool.false_eq_true, ite_false]
      post
      all_goals
        rename_i h2 _ h1
        cases h2
        simp [Pure.pure, Except.pure] at h1
        exact h1.symm
    cases hP out ok
    exact ⟨hImp, hOps, hDesc, fun _ => rfl, hAll, fun _ h => h⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    unfold ResidentRuntime.internalizeClosureMatches at ok
    simp [hOps, validateInput, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    cases ok; exact ⟨hImp, hOps, hDesc, fun _ => rfl, hAll, fun _ h => h⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    have hP : Post (fun out => out = m) (ResidentConstructor.internalizeConstructors m false) := by
      unfold ResidentConstructor.internalizeConstructors
      simp only [Bool.false_eq_true, ite_false, hOps, Array.filter_empty, Array.toList_empty,
        List.zipIdx_nil, toArray_nil, array_mapM_empty_eq]
      post
      all_goals
        rename_i h2 _ h1
        cases h2
        simp only [Array.size_empty, array_foldl_empty0, array_foldlM_empty] at h1
        cases h1
        have hMap : m.functions.map _ = m.functions :=
          (Array.map_congr_left fun f _ => ctorRewriteFn_empty f).trans (Array.map_id _)
        simp only [Array.size_empty, array_foldl_empty0, hMap, Array.map_empty,
          updateRuntimeOps_empty, Array.mapIdx_empty, Array.filter_empty, hImp,
          Array.append_empty]
        cases m; simp only at hImp hOps; subst hImp hOps; rfl
    cases hP out ok
    exact ⟨hImp, hOps, hDesc, fun _ => rfl, hAll, fun _ h => h⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    have hP : Post (fun out => out = m) (ResidentLiteral.internalizeImmediateNaturals m false) := by
      unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching
      simp only [Bool.false_eq_true, ite_false, hOps, Array.filter_empty, Array.toList_empty,
        List.zipIdx_nil, toArray_nil, array_mapM_empty_eq]
      post
      all_goals
        rename_i h2 _ h1
        cases h2
        simp only [Array.size_empty, array_foldl_empty0, array_foldlM_empty] at h1
        cases h1
        have hMap : m.functions.map _ = m.functions :=
          (Array.map_congr_left fun f _ => litRewriteFn_empty f).trans (Array.map_id _)
        simp only [Array.size_empty, array_foldl_empty0, hMap, Array.map_empty,
          updateRuntimeOps_empty, Array.mapIdx_empty, Array.filter_empty, hImp,
          Array.append_empty]
        cases m; simp only at hImp hOps; subst hImp hOps; rfl
    cases hP out ok
    exact ⟨hImp, hOps, hDesc, fun _ => rfl, hAll, fun _ h => h⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    have hP : Post (fun out => out = m) (ResidentClosureAllocation.internalizePartialApplications m false) := by
      unfold ResidentClosureAllocation.internalizePartialApplications
      simp only [Bool.false_eq_true, ite_false, hOps, Array.filter_empty,
        collectHelperKeys_empty, array_mapIdxM_empty, array_foldlM_empty]
      post
      all_goals
        rename_i h2 _ h1
        cases h2; cases h1
        simp only [Array.size_empty, partAppRewriteFns_empty, Array.map_empty,
          updateRuntimeOps_empty, Array.mapIdx_empty, Array.filter_empty, hImp,
          Array.append_empty]
        cases m; simp only at hImp hOps; subst hImp hOps; rfl
    cases hP out ok
    exact ⟨hImp, hOps, hDesc, fun _ => rfl, hAll, fun _ h => h⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    have hP : Post (fun out => out = m) (ResidentMutation.internalizeSetters m false) := by
      unfold ResidentMutation.internalizeSetters
      simp only [Bool.false_eq_true, ite_false, hOps, Array.filter_empty, Array.toList_empty,
        List.zipIdx_nil, toArray_nil, array_mapM_empty_eq, internalizeBindings]
      post
      all_goals
        rename_i h2 _ h1
        cases h2
        simp only [Array.size_empty, array_foldl_empty0, Array.forIn_toList, Array.toList_empty,
          List.forIn_nil, Bind.bind, Except.bind, Pure.pure, Except.pure] at h1
        cases h1
        simp only [Array.size_empty, array_foldl_empty0, mutRewriteFns_empty,
          collectRuntimeOps_eq_empty_of_noRuntime hAll, Array.mapIdx_empty,
          Array.filter_empty, hImp, Array.append_empty]
        cases m; simp only at hImp hOps; subst hImp hOps; rfl
    cases hP out ok
    exact ⟨hImp, hOps, hDesc, fun _ => rfl, hAll, fun _ h => h⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    obtain ⟨a, b, c, d, e, f⟩ := internalizeIncrements_empty_ops hImp hOps hAll hDesc ok
    exact ⟨a, b, c, fun _ => d, e, f⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    obtain ⟨a, b, c, d, e, f⟩ := internalizeReleases_empty_ops hImp hOps hAll hDesc ok
    exact ⟨a, b, c, fun _ => d, e, f⟩
  · unfold applyStep at ok; replace ok := CompiledAbi.transform_ok ok
    have hP : Post (fun out => out = m) (ResidentMutation.internalizeTagSetters m false) := by
      unfold ResidentMutation.internalizeTagSetters
      simp only [Bool.false_eq_true, ite_false, hOps, Array.filter_empty, Array.toList_empty,
        List.zipIdx_nil, toArray_nil, array_mapM_empty_eq, internalizeBindings]
      post
      all_goals
        rename_i h2 _ h1
        cases h2
        simp only [Array.size_empty, array_foldl_empty0, Array.forIn_toList, Array.toList_empty,
          List.forIn_nil, Bind.bind, Except.bind, Pure.pure, Except.pure] at h1
        cases h1
        simp only [Array.size_empty, array_foldl_empty0, mutRewriteFns_empty,
          collectRuntimeOps_eq_empty_of_noRuntime hAll, Array.mapIdx_empty,
          Array.filter_empty, hImp, Array.append_empty]
        cases m; simp only at hImp hOps; subst hImp hOps; rfl
    cases hP out ok
    exact ⟨hImp, hOps, hDesc, fun _ => rfl, hAll, fun _ h => h⟩

end PreCacheSteps

private theorem applySteps_preCache_spec
    {steps : List ResidentLinker.Step}
    (hSteps : ∀ s ∈ steps, s ∈ [ResidentLinker.Step.getObjTagNatAvailable, .readProjections,
      .allocator, .closureProjections, .closureMatches, .constructors,
      .immediateNaturals, .partialApplications, .setters, .increments, .releases,
      .tagSetters])
    {m out : Fir.Wasm.Module}
    (hImp : m.imports = #[]) (hOps : m.runtimeOperations = #[])
    (hAll : ∀ f ∈ m.functions, NoRuntimeCall f.body)
    (hDesc : m.closureDescriptors = #[])
    (ok : applySteps false steps m = .ok out) :
    out.imports = #[] ∧ out.runtimeOperations = #[] ∧
    (∀ f ∈ out.functions, NoRuntimeCall f.body) ∧
    (∀ f ∈ m.functions, f ∈ out.functions) ∧
    (ResidentLinker.Step.allocator ∈ steps → steps.Nodup → m.initializers = #[] → m.globals = #[] →
      ResidentAllocator.frontierFunction 0 ∈ out.functions ∧
      ResidentAllocator.setFrontierFunction 0 ∈ out.functions ∧
      out.globals.size = 1) ∧
    (ResidentLinker.Step.allocator ∉ steps → out.globals = m.globals) := by
  induction steps generalizing m with
  | nil =>
    cases ok
    exact ⟨hImp, hOps, hAll, fun _ h => h, (fun h _ _ _ => by cases h), fun _ => rfl⟩
  | cons s rest ih =>
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := boundOk ok
    obtain ⟨mImp, mOps, mDesc, mGlob, mAll, mSub⟩ :=
      preCache_step_invariant s (hSteps s (by simp)) hImp hOps hAll hDesc h1
    obtain ⟨oImp, oOps, oAll, oSub, oAlloc, oNoAlloc⟩ :=
      ih (fun x hx => hSteps x (by simp [hx])) mImp mOps mAll mDesc h2
    refine ⟨oImp, oOps, oAll, fun f hf => oSub f (mSub f hf),
      fun hAllocMem hNodup hInit hGlob => ?_, fun hNotMem => ?_⟩
    · have hNodup' := List.nodup_cons.mp hNodup
      by_cases hIsAlloc : s = .allocator
      · subst hIsAlloc
        unfold applyStep at h1; replace h1 := CompiledAbi.transform_ok h1
        have hP : Post (fun mid => ResidentAllocator.frontierFunction 0 ∈ mid.functions ∧
            ResidentAllocator.setFrontierFunction 0 ∈ mid.functions ∧ mid.globals.size = 1)
            (ResidentAllocator.install m false) := by
          unfold ResidentAllocator.install
          simp only [Bool.false_eq_true, ite_false]
          post
          all_goals
            have hIdx : m.cacheGlobalCount + m.globals.size = 0 := by
              simp [Fir.Wasm.Module.cacheGlobalCount, hInit, hGlob]
            rw [hIdx]
            exact ⟨Array.mem_append.mpr (.inr (by simp [ResidentAllocator.functions])),
              Array.mem_append.mpr (.inr (by simp [ResidentAllocator.functions])),
              by simp [hGlob]⟩
        obtain ⟨hF, hSF, hMidG⟩ := hP mid h1
        exact ⟨oSub _ hF, oSub _ hSF, by rw [oNoAlloc hNodup'.1, hMidG]⟩
      · have hInRest : ResidentLinker.Step.allocator ∈ rest :=
          (List.mem_cons.mp hAllocMem).resolve_left (Ne.symm hIsAlloc)
        have hMidInit : mid.initializers = #[] :=
          (step_preserves_data_and_init s m mid h1).2.1.trans hInit
        have hMidGlob : mid.globals = #[] := (mGlob hIsAlloc).trans hGlob
        exact oAlloc hInRest hNodup'.2 hMidInit hMidGlob
    · have hNe : s ≠ .allocator := fun h => hNotMem (by simp [h])
      have hNotRest : ResidentLinker.Step.allocator ∉ rest := fun h => hNotMem (List.mem_cons_of_mem _ h)
      exact (oNoAlloc hNotRest).trans (mGlob hNe)

/-! ## 5. End-to-end pure module preservation through `compileBinaryArtifact` -/

/-- A lowered symbolic Wasm module with no imports, runtime operations, lazy
initializers, static data segments, globals, closure descriptors, or memory,
and whose function bodies contain no runtime calls. -/
structure PureLowered (m : Fir.Wasm.Module) : Prop where
  imports_empty : m.imports = #[]
  ops_empty : m.runtimeOperations = #[]
  inits_empty : m.initializers = #[]
  data_empty : m.dataSegments = #[]
  globals_empty : m.globals = #[]
  descs_empty : m.closureDescriptors = #[]
  memory_none : m.memory = none
  noRuntime : ∀ f ∈ m.functions, NoRuntimeCall f.body

private theorem prepare_pureLowered {m : Fir.Wasm.Module} (hp : PureLowered m) :
    PureLowered (BinaryNames.prepare m) := by
  obtain ⟨hData, hGlob, hMem, hDesc, hImp, hOps, hInit, hNR⟩ := prepare_preserves_metadata m
  exact ⟨hImp hp.imports_empty, hOps hp.ops_empty, hInit hp.inits_empty,
    hData.trans hp.data_empty, hGlob.trans hp.globals_empty, hDesc.trans hp.descs_empty,
    hMem.trans hp.memory_none, hNR hp.noRuntime⟩

private theorem noRuntimeCall_append {xs ys : List Fir.Wasm.Instruction}
    (hx : NoRuntimeCall xs) (hy : NoRuntimeCall ys) : NoRuntimeCall (xs ++ ys) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact hx i hi
  · exact hy i hi

mutual

private theorem rewriteInstructionBatch_noRuntime
    (plan : RewritePlan)
    (hCR : ∀ (k : CallTarget) v, (RewritePlan.callRewrites plan)[k]? = some v → NoRuntimeCall v)
    {i : Fir.Wasm.Instruction} (hi : NoRuntimeCallInst i) :
    NoRuntimeCall (rewriteInstructionBatch plan i) := by
  cases i with
  | call t =>
    cases t with
    | runtime _ => rw [NoRuntimeCallInst.eq_def] at hi; exact False.elim hi
    | declaration n =>
      rw [rewriteInstructionBatch.eq_def]
      dsimp only
      rw [Std.HashMap.getD_eq_getD_getElem?]
      cases hGet : (RewritePlan.callRewrites plan)[CallTarget.declaration n]? with
      | none =>
        dsimp only [Option.getD]
        intro j hj; simp only [List.mem_singleton] at hj; subst j
        rw [NoRuntimeCallInst.eq_def]; trivial
      | some rep =>
        dsimp only [Option.getD]
        exact hCR _ _ hGet
  | block label body =>
    rw [NoRuntimeCallInst.eq_def] at hi
    rw [rewriteInstructionBatch.eq_def]
    intro j hj; simp only [List.mem_singleton] at hj; subst j
    rw [NoRuntimeCallInst.eq_def]
    exact rewriteInstructionsBatch_noRuntime plan hCR hi
  | loop label body =>
    rw [NoRuntimeCallInst.eq_def] at hi
    rw [rewriteInstructionBatch.eq_def]
    intro j hj; simp only [List.mem_singleton] at hj; subst j
    rw [NoRuntimeCallInst.eq_def]
    exact rewriteInstructionsBatch_noRuntime plan hCR hi
  | ifElse t e =>
    rw [NoRuntimeCallInst.eq_def] at hi
    rw [rewriteInstructionBatch.eq_def]
    intro j hj; simp only [List.mem_singleton] at hj; subst j
    rw [NoRuntimeCallInst.eq_def]
    exact ⟨rewriteInstructionsBatch_noRuntime plan hCR hi.1,
      rewriteInstructionsBatch_noRuntime plan hCR hi.2⟩
  | _ =>
    rw [rewriteInstructionBatch.eq_def]
    intro j hj; simp only [List.mem_singleton] at hj; subst j
    rw [NoRuntimeCallInst.eq_def]; trivial
termination_by sizeOf i

private theorem rewriteInstructionsBatch_noRuntime
    (plan : RewritePlan)
    (hCR : ∀ (k : CallTarget) v, (RewritePlan.callRewrites plan)[k]? = some v → NoRuntimeCall v)
    {is : List Fir.Wasm.Instruction} (his : NoRuntimeCall is) :
    NoRuntimeCall (rewriteInstructionsBatch plan is) := by
  cases is with
  | nil =>
    rw [rewriteInstructionsBatch.eq_def]
    intro j hj; cases hj
  | cons i rest =>
    rw [rewriteInstructionsBatch.eq_def]
    simp only [List.flatMap_cons]
    refine noRuntimeCall_append
      (rewriteInstructionBatch_noRuntime plan hCR (his i (by simp))) ?_
    have ih := rewriteInstructionsBatch_noRuntime plan hCR
      (is := rest) (fun j hj => his j (List.mem_cons_of_mem _ hj))
    rw [rewriteInstructionsBatch.eq_def] at ih
    exact ih
termination_by sizeOf is

end

private theorem rewriteFunctionBatch_noRuntime
    (plan : RewritePlan)
    (hEmptyCS : RewritePlan.callSiteRewrites plan = #[])
    (hCR : ∀ (k : CallTarget) v, (RewritePlan.callRewrites plan)[k]? = some v → NoRuntimeCall v)
    {f g : Fir.Wasm.Function} (hf : NoRuntimeCall f.body)
    (ok : rewriteFunctionBatch plan f = .ok g) : NoRuntimeCall g.body := by
  unfold rewriteFunctionBatch at ok
  rw [hEmptyCS, refineFunctionLocals_empty] at ok
  dsimp only at ok
  rw [reserveLocals_empty] at ok
  simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  split at ok
  · cases ok; exact hf
  · cases ok; exact rewriteInstructionsBatch_noRuntime plan hCR hf

private theorem probe_forIn_noRuntime
    (steps : Array ResidentLinker.Step)
    (xs : List ((CallTarget × Fir.Wasm.Instruction) × Nat))
    (init final : Std.HashMap CallTarget (List Fir.Wasm.Instruction))
    (hInit : ∀ (k : CallTarget) v, init[k]? = some v → NoRuntimeCall v)
    (hXs : ∀ entry ∈ xs, NoRuntimeCallInst entry.1.2)
    (ok : (forIn (m := Except Source.CompileError) xs init fun x __s =>
      have callRewrites := __s
      match x with
      | ((target, instruction), index) =>
        match instruction with
        | Fir.Wasm.Instruction.block label body =>
          have __do_jp := fun (__r : Unit) =>
            have unchanged := match body with
              | [Fir.Wasm.Instruction.call callee] => callee == target
              | _ => false
            if unchanged = true then pure (ForInStep.yield callRewrites)
            else
              have callRewrites := callRewrites.insert target body
              pure (ForInStep.yield callRewrites)
          if (label == rewriteProbeLabel index) = true then __do_jp ()
          else do
            let __r ← throw (Source.CompileError.manifest
              (toString "resident plan " ++ toString (repr steps) ++
                toString " changed a rewrite probe label"))
            __do_jp __r
        | _ => do
          throw (Source.CompileError.manifest
            (toString "resident plan " ++ toString (repr steps) ++
              toString " removed a rewrite probe boundary"))
          pure (ForInStep.yield callRewrites)) = .ok final) :
    ∀ (k : CallTarget) v, final[k]? = some v → NoRuntimeCall v := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact hInit
  | cons entry rest ih =>
    rcases entry with ⟨⟨target, inst⟩, idx⟩
    have hInst := hXs ((target, inst), idx) (by simp)
    have hRest : ∀ e ∈ rest, NoRuntimeCallInst e.1.2 :=
      fun e he => hXs e (List.mem_cons_of_mem _ he)
    rw [List.forIn_cons] at ok
    cases inst with
    | block label body =>
      simp only at ok
      split at ok
      · cases hUnch : (match body with
          | [Fir.Wasm.Instruction.call callee] => callee == target
          | _ => false) with
        | true =>
          simp only [hUnch, ↓reduceIte, Pure.pure, Except.pure, Bind.bind, Except.bind] at ok
          exact ih init hInit hRest ok
        | false =>
          simp only [hUnch, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Bind.bind, Except.bind] at ok
          refine ih (init.insert target body) ?_ hRest ok
          intro k v hkv
          rw [Std.HashMap.getElem?_insert] at hkv
          split at hkv
          · cases hkv
            rw [NoRuntimeCallInst.eq_def] at hInst
            exact hInst
          · exact hInit k v hkv
      · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
    | _ =>
      simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok

private theorem forIn_range_skeletons
    (err : Source.CompileError)
    (fs planned : Array Fir.Wasm.Function)
    (hLen : fs.size + 1 ≤ planned.size)
    (ok : (forIn (m := Except Source.CompileError) [:fs.size] PUnit.unit fun index __s =>
      have before : Fir.Wasm.Function := fs[index]!
      have after : Fir.Wasm.Function := planned[index]!
      if (before.name == after.name && before.params == after.params &&
          before.results == after.results && before.locals == after.locals &&
          after.body.isEmpty) = true then
        pure (ForInStep.yield PUnit.unit)
      else do
        throw err
        pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit) :
    ∀ i (hi : i < fs.size), (planned[i]'(by omega)).body.isEmpty = true := by
  have hGo : ∀ (xs : List Nat),
      ((forIn (m := Except Source.CompileError) xs PUnit.unit fun index __s =>
        have before : Fir.Wasm.Function := fs[index]!
        have after : Fir.Wasm.Function := planned[index]!
        if (before.name == after.name && before.params == after.params &&
            before.results == after.results && before.locals == after.locals &&
            after.body.isEmpty) = true then
          pure (ForInStep.yield PUnit.unit)
        else do
          throw err
          pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit) →
      ∀ i ∈ xs, (planned[i]!).body.isEmpty = true := by
    intro xs hOk
    induction xs with
    | nil => intro i hi; cases hi
    | cons j rest ih =>
      simp only [List.forIn_cons] at hOk
      split at hOk
      · next hCond =>
        simp only [Pure.pure, Except.pure, Bind.bind, Except.bind] at hOk
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · simp only [Bool.and_eq_true] at hCond
          exact hCond.2
        · exact ih hOk i hi
      · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
  have hRange : (forIn (m := Except Source.CompileError) (List.range' 0 fs.size) PUnit.unit fun index __s =>
      have before : Fir.Wasm.Function := fs[index]!
      have after : Fir.Wasm.Function := planned[index]!
      if (before.name == after.name && before.params == after.params &&
          before.results == after.results && before.locals == after.locals &&
          after.body.isEmpty) = true then
        pure (ForInStep.yield PUnit.unit)
      else do
        throw err
        pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
    simpa using ok
  intro i hi
  have hRes := hGo (List.range' 0 fs.size) hRange i (by simp [hi])
  have hBang : planned[i]! = planned[i]'(by omega) := by
    rw [getElem!_pos]
  rw [← hBang]
  exact hRes

private theorem mem_extract_of_mem_ge {α : Type} {xs : Array α} {start : Nat} {x : α}
    (hMem : x ∈ xs)
    (hNotBefore : ∀ i (_hi : i < start) (hi' : i < xs.size), xs[i] ≠ x) :
    x ∈ xs.extract start xs.size := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hMem
  have hGe : start ≤ i := by
    by_contra hLt
    exact hNotBefore i (by omega) hi rfl
  refine Array.mem_iff_getElem.mpr ⟨i - start, ?_, ?_⟩
  · rw [Array.size_extract]; omega
  · rw [Array.getElem_extract]
    congr 1; omega

private def preCacheSteps : Array ResidentLinker.Step := #[
  .getObjTagNatAvailable,
  .readProjections,
  .allocator,
  .closureProjections,
  .closureMatches,
  .constructors,
  .immediateNaturals,
  .partialApplications,
  .setters,
  .increments,
  .releases,
  .tagSetters]

private def postCacheSteps : Array ResidentLinker.Step := #[
  .scalarBoxesAvailable,
  .numericAvailable,
  .bigNumeric,
  .natArithmeticAvailable,
  .fixedWidthAvailable,
  .floatAvailable,
  .arraysTrustedAvailable,
  .byteArraysTrustedAvailable,
  .natModAvailable,
  .natShiftAvailable,
  .platformAvailable,
  .usizeAvailable,
  .stringOperationsAvailable,
  .hashAvailable,
  .nameAvailable,
  .stringLiterals,
  .fallbacksAvailable]

private theorem preCache_persistent_spec {m out : Fir.Wasm.Module}
    (hImp : m.imports = #[]) (hOps : m.runtimeOperations = #[])
    (hInit : m.initializers = #[]) (hGlob : m.globals = #[])
    (hDesc : m.closureDescriptors = #[])
    (hAll : ∀ f ∈ m.functions, NoRuntimeCall f.body)
    (ok : applyPersistentPlan preCacheSteps m = .ok out) :
    out.runtimeOperations = #[] ∧
    out.globals.size = 1 ∧
    KeptExact m.functions out.functions ∧
    ResidentAllocator.frontierFunction 0 ∈ out.functions ∧
    ResidentAllocator.setFrontierFunction 0 ∈ out.functions := by
  have hKept := persistent_keptExact ok
  have hPost : Post (fun out =>
      out.runtimeOperations = #[] ∧
      out.globals.size = 1 ∧
      ResidentAllocator.frontierFunction 0 ∈ out.functions ∧
      ResidentAllocator.setFrontierFunction 0 ∈ out.functions)
      (applyPersistentPlan preCacheSteps m) := by
    unfold applyPersistentPlan
    post
    · rename_i hEmpty; cases hEmpty
    all_goals
      rename_i planned hProbe hLen _ hSkel hProbeShape callRewrites hCallRew _ _ rewFns hMapM
      have hProbeAll : ∀ f ∈ (m.functions.map (fun fn => { fn with body := [] })).push
          { name := rewriteProbeName, params := #[], results := #[], locals := #[],
            body := (m.runtimeOperations.map CallTarget.runtime ++
              ((m.imports.filterMap (·.declaration?)).filter fun name => !m.functions.any (·.name == name)).map
                CallTarget.declaration).toList.zipIdx.map fun (t, idx) =>
                .block (rewriteProbeLabel idx) [.call t] },
          NoRuntimeCall f.body := by
        intro f hf
        rcases Array.mem_push.mp hf with hf | rfl
        · obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hf
          intro i hi; cases hi
        · intro i hi
          simp only [List.mem_map] at hi
          obtain ⟨⟨t, idx⟩, ht, rfl⟩ := hi
          rw [NoRuntimeCallInst.eq_def]
          intro j hj; simp only [List.mem_singleton] at hj; subst j
          have ht' : t ∈ (m.runtimeOperations.map CallTarget.runtime ++
              ((m.imports.filterMap (·.declaration?)).filter fun name => !m.functions.any (·.name == name)).map CallTarget.declaration).toList := by
            obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp ht
            simp only [List.getElem_zipIdx] at hAt
            have hT : (m.runtimeOperations.map CallTarget.runtime ++
              ((m.imports.filterMap (·.declaration?)).filter fun name => !m.functions.any (·.name == name)).map
                CallTarget.declaration).toList[k]'(by rw [List.length_zipIdx] at hk; exact hk) = t :=
              congrArg Prod.fst hAt
            rw [← hT]
            exact List.getElem_mem _
          simp only [hOps, Array.map_empty, Array.empty_append, Array.toList_map,
            List.mem_map] at ht'
          obtain ⟨nm, _, rfl⟩ := ht'
          rw [NoRuntimeCallInst.eq_def]; trivial
      let skelFns := m.functions.map (fun fn => { fn with body := [] })
      let probeFn : Fir.Wasm.Function :=
        { name := rewriteProbeName, params := #[], results := #[], locals := #[],
          body := (m.runtimeOperations.map CallTarget.runtime ++
            ((m.imports.filterMap (·.declaration?)).filter fun name => !m.functions.any (·.name == name)).map
              CallTarget.declaration).toList.zipIdx.map fun (t, idx) =>
              .block (rewriteProbeLabel idx) [.call t] }
      obtain ⟨_, _, hPlanAll, _, hPlanAlloc, _⟩ :=
        applySteps_preCache_spec (steps := preCacheSteps.toList)
          (m := { m with functions := skelFns.push probeFn })
          (fun s hs => by simpa [preCacheSteps] using hs)
          hImp hOps hProbeAll hDesc hProbe
      have hPreNodup : preCacheSteps.toList.Nodup := by
        simp [preCacheSteps]
      obtain ⟨hFIn, hSFIn, hPlanGlob⟩ := hPlanAlloc (by simp [preCacheSteps]) hPreNodup hInit hGlob
      have hSkelSize : (m.functions.map fun fn => { fn with body := [] }).size = m.functions.size :=
        Array.size_map ..
      have hProbeIdxLt : (m.functions.map fun fn => { fn with body := [] }).size < planned.functions.size := by
        omega
      have hProbeInPlan : planned.functions[(m.functions.map fun fn => { fn with body := [] }).size]! ∈ planned.functions := by
        rw [getElem!_pos planned.functions _ hProbeIdxLt]
        exact Array.getElem_mem hProbeIdxLt
      have hProbeNR : NoRuntimeCall (planned.functions[(m.functions.map fun fn => { fn with body := [] }).size]!).body :=
        hPlanAll _ hProbeInPlan
      have hZipNR : ∀ e ∈ (((m.runtimeOperations.map CallTarget.runtime ++
          ((m.imports.filterMap (·.declaration?)).filter fun name => !m.functions.any (·.name == name)).map CallTarget.declaration).zip
          (planned.functions[(m.functions.map fun fn => { fn with body := [] }).size]!).body.toArray).zipIdx).toList,
          NoRuntimeCallInst e.1.2 := by
        intro e he
        rcases e with ⟨⟨t, inst⟩, idx⟩
        have hZipMem : (t, inst) ∈ ((m.runtimeOperations.map CallTarget.runtime ++
            ((m.imports.filterMap (·.declaration?)).filter fun name => !m.functions.any (·.name == name)).map CallTarget.declaration).zip
            (planned.functions[(m.functions.map fun fn => { fn with body := [] }).size]!).body.toArray) := by
          have := Array.mem_toList_iff.mp he
          obtain ⟨k, hk, hEq⟩ := Array.mem_iff_getElem.mp this
          rw [Array.getElem_zipIdx] at hEq
          have hP : ((m.runtimeOperations.map CallTarget.runtime ++
              ((m.imports.filterMap (·.declaration?)).filter fun name => !m.functions.any (·.name == name)).map CallTarget.declaration).zip
              (planned.functions[(m.functions.map fun fn => { fn with body := [] }).size]!).body.toArray)[k]'(by
                rw [Array.size_zipIdx] at hk; exact hk) = (t, inst) := congrArg Prod.fst hEq
          rw [← hP]
          exact Array.getElem_mem _
        have hInstMem : inst ∈ (planned.functions[(m.functions.map fun fn => { fn with body := [] }).size]!).body := by
          obtain ⟨k, hk, hEq⟩ := Array.mem_iff_getElem.mp hZipMem
          rw [Array.getElem_zip] at hEq
          have hS : (planned.functions[(m.functions.map fun fn => { fn with body := [] }).size]!).body.toArray[k]'(by
              rw [Array.size_zip] at hk; omega) = inst := congrArg Prod.snd hEq
          rw [← hS]
          exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
        exact hProbeNR inst hInstMem
      rw [← Array.forIn_toList] at hCallRew
      have hCR := probe_forIn_noRuntime preCacheSteps _ (∅ : Std.HashMap CallTarget (List Fir.Wasm.Instruction))
        callRewrites (fun k v h => by simp [Std.HashMap.getElem?_empty] at h) hZipNR hCallRew
      have hCSEmpty : availableCallSiteRewrites preCacheSteps m = #[] := by
        unfold availableCallSiteRewrites
        simp only [hImp, hOps, Array.filterMap_empty]
        refine Array.filter_eq_empty_iff.mpr fun rw _ => ?_
        cases rw.target <;> simp
      have hRewAll : ∀ f ∈ rewFns, NoRuntimeCall f.body := by
        intro f hf
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hf
        have hLenM : m.functions.size = rewFns.size := by
          have hMapLen : ∀ {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β},
              xs.mapM f = .ok ys → xs.length = ys.length := by
            intro α β ε f xs
            induction xs with
            | nil => intro ys h; cases h; rfl
            | cons x rest ih =>
              intro ys h
              rw [List.mapM_cons] at h
              obtain ⟨y, _, h⟩ := boundOk h
              obtain ⟨ys', hRest, hEq⟩ := boundOk h
              cases hEq
              simp [ih hRest]
          simpa using hMapLen (CompiledAbi.mapM_at hMapM)
        have hiM : i < m.functions.size := by omega
        obtain ⟨g, hG, hEq⟩ := list_mapM_getElem? (CompiledAbi.mapM_at hMapM)
          (index := i) (x := m.functions[i]) (by simp [hiM])
        have hG' : g = rewFns[i] := by
          have : rewFns[i]? = some g := by simpa using hG
          rw [Array.getElem?_eq_getElem hi] at this
          exact (Option.some.inj this).symm
        rw [← hG']
        exact rewriteFunctionBatch_noRuntime _ hCSEmpty hCR (hAll _ (Array.getElem_mem hiM)) hEq
      have hNewAll : ∀ f ∈ planned.functions.extract ((m.functions.map fun fn => { fn with body := [] }).size + 1) planned.functions.size,
          NoRuntimeCall f.body := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hf
        rw [Array.getElem_extract]
        exact hPlanAll _ (Array.getElem_mem (by rw [Array.size_extract] at hk; omega))
      have hOutAll : ∀ f ∈ rewFns ++ planned.functions.extract ((m.functions.map fun fn => { fn with body := [] }).size + 1) planned.functions.size,
          NoRuntimeCall f.body := by
        intro f hf
        rcases Array.mem_append.mp hf with hf | hf
        · exact hRewAll f hf
        · exact hNewAll f hf
      have hSkelEmpty := forIn_range_skeletons _ _ planned.functions hLen hSkel
      have hProbeName : (planned.functions[(m.functions.map fun fn => { fn with body := [] }).size]'(by omega)).name =
          rewriteProbeName := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hProbeShape
        have hB : planned.functions[(m.functions.map fun fn => { fn with body := [] }).size]! =
            planned.functions[(m.functions.map fun fn => { fn with body := [] }).size]'(by omega) :=
          getElem!_pos _ _ (by omega)
        rw [← hB]
        exact hProbeShape.1
      have hNotBefore : ∀ (target : Fir.Wasm.Function),
          target.body.isEmpty = false → target.name ≠ rewriteProbeName →
          ∀ i (_hi : i < (m.functions.map fun fn => { fn with body := [] }).size + 1)
            (hi' : i < planned.functions.size), planned.functions[i] ≠ target := by
        intro target hNE hName i hi hi' hEq
        by_cases hLt : i < (m.functions.map fun fn => { fn with body := [] }).size
        · have hE := hSkelEmpty i hLt
          rw [hEq, hNE] at hE
          cases hE
        · have hI : i = (m.functions.map fun fn => { fn with body := [] }).size := by omega
          subst hI
          have hN := congrArg Fir.Wasm.Function.name hEq
          rw [hProbeName] at hN
          exact hName hN.symm
      have hFNew := mem_extract_of_mem_ge hFIn
        (hNotBefore _ rfl (by decide))
      have hSFNew := mem_extract_of_mem_ge hSFIn
        (hNotBefore _ rfl (by decide))
      exact ⟨collectRuntimeOps_eq_empty_of_noRuntime hOutAll,
        hPlanGlob,
        Array.mem_append.mpr (.inr hFNew),
        Array.mem_append.mpr (.inr hSFNew)⟩
  obtain ⟨hRO, hG1, hF, hSF⟩ := hPost out ok
  exact ⟨hRO, hG1, hKept, hF, hSF⟩

private theorem cacheSets_noop_of_empty {m out : Fir.Wasm.Module}
    (hOps : m.runtimeOperations = #[])
    (ok : applyStep false .cacheSets m = .ok out) : out = m := by
  unfold applyStep at ok
  replace ok := CompiledAbi.transform_ok ok
  have hPost : Post (fun out => out = m) (ResidentCache.internalizeCacheSets m false) := by
    unfold ResidentCache.internalizeCacheSets
    simp only [Bool.false_eq_true, ite_false, hOps, Array.filter_empty, Array.isEmpty_empty,
      ↓reduceIte]
    post
  exact hPost out ok

private theorem availableCommonSteps_of_empty {m : Fir.Wasm.Module}
    (hOps : m.runtimeOperations = #[]) :
    (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps).toList =
      preCacheSteps.toList ++ (.cacheSets :: (postCacheSteps.toList ++
        [.directSelfTailCallsAvailable])) := by
  simp [ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
    ResidentLinker.closedApplicationFamilySteps, preCacheSteps, postCacheSteps, hOps]

private theorem applyStepsPlanned_append_nonMat (n : Nat) (xs : List ResidentLinker.Step)
    (hNonMat : ∀ s ∈ xs, requiresMaterializedBodies s = false ∧ isTailCallStep s = false)
    (ys : List ResidentLinker.Step) (pending : Array ResidentLinker.Step) (m : Fir.Wasm.Module) :
    applyStepsPlanned n (xs ++ ys) pending m = applyStepsPlanned n ys (pending ++ xs.toArray) m := by
  induction xs generalizing pending with
  | nil => simp
  | cons s rest ih =>
    rw [List.cons_append, applyStepsPlanned]
    have hF := hNonMat s (by simp)
    simp only [hF.1, hF.2, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun t ht => hNonMat t (List.mem_cons_of_mem _ ht))]
    congr 1
    apply Array.toList_inj.mp
    simp

private theorem applyStepsPlanned_closedApp_empty
    {n : Nat} {m out : Fir.Wasm.Module}
    (hImp : m.imports = #[]) (hOps : m.runtimeOperations = #[])
    (hInit : m.initializers = #[]) (hGlob : m.globals = #[])
    (hDesc : m.closureDescriptors = #[])
    (hAll : ∀ f ∈ m.functions, NoRuntimeCall f.body)
    (ok : applyStepsPlanned n
        (preCacheSteps.toList ++ (.cacheSets :: (postCacheSteps.toList ++
          [.directSelfTailCallsAvailable]))) #[] m = .ok out) :
    KeptExact m.functions out.functions ∧
    out.globals.size = 1 ∧
    ResidentAllocator.frontierFunction 0 ∈ out.functions ∧
    ResidentAllocator.setFrontierFunction 0 ∈ out.functions := by
  have hPreNonMat : ∀ s ∈ preCacheSteps.toList,
      requiresMaterializedBodies s = false ∧ isTailCallStep s = false := by
    intro s hs
    simp only [preCacheSteps, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hPostNonMat : ∀ s ∈ postCacheSteps.toList,
      requiresMaterializedBodies s = false ∧ isTailCallStep s = false := by
    intro s hs
    simp only [postCacheSteps, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hPostNoGlob : ∀ s ∈ postCacheSteps.toList,
      s ≠ .allocator ∧ s ≠ .closureProjections ∧ s ≠ .closureMatches ∧ s ≠ .cacheSets := by
    intro s hs
    simp only [postCacheSteps, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  rw [applyStepsPlanned_append_nonMat _ _ hPreNonMat] at ok
  simp only [Array.empty_append, Array.toArray_toList] at ok
  rw [applyStepsPlanned] at ok
  simp only [requiresMaterializedBodies, isTailCallStep, Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨m1, h1, ok⟩ := boundOk ok
  obtain ⟨m2, h2, ok⟩ := boundOk ok
  rw [applyStepsPlanned_append_nonMat _ _ hPostNonMat] at ok
  simp only [Array.empty_append, Array.toArray_toList] at ok
  rw [applyStepsPlanned] at ok
  simp only [requiresMaterializedBodies, isTailCallStep, Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨m3, h3, ok⟩ := boundOk ok
  let m4 := helperTailCalls n m3
  change applyStepsPlanned n [] #[] m4 = .ok out at ok
  rw [applyStepsPlanned] at ok
  have h5 : out = m4 := by
    unfold applyPersistentPlan at ok
    simpa [Pure.pure, Except.pure] using ok.symm
  subst out
  obtain ⟨h1Ops, h1G1, h1Kept, h1F, h1SF⟩ := preCache_persistent_spec hImp hOps hInit hGlob hDesc hAll h1
  have h2Eq : m2 = m1 := cacheSets_noop_of_empty h1Ops h2
  subst m2
  have h3Kept : KeptExact m1.functions m3.functions := persistent_keptExact h3
  have h3Glob : m3.globals = m1.globals := persistent_preserves_globals hPostNoGlob h3
  have h4Glob : m4.globals = m3.globals := rfl
  have h4Kept : KeptExact m3.functions m4.functions := by
    intro i f at_ hcf _
    simp only [m4, helperTailCalls, Array.getElem?_mapIdx, at_, Option.map_some]
    split
    · rfl
    · rw [tailCall_rewriteFunction_of_callFree f hcf]
  have hKeptAll : KeptExact m1.functions m4.functions := h3Kept.trans h4Kept
  have hMemKept : ∀ f ∈ m1.functions, CallFree f.body → f.name ≠ ResidentAllocator.rewindName →
      f ∈ m4.functions := by
    intro f hf hcf hne
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hf
    have hAt : m4.functions[i]? = some m1.functions[i] :=
      hKeptAll i m1.functions[i] (by simp [hi]) hcf hne
    exact Array.mem_of_getElem? hAt
  exact ⟨h1Kept.trans hKeptAll,
    by rw [h4Glob, h3Glob, h1G1],
    hMemKept _ h1F (callFree_frontierFunction 0) (by decide),
    hMemKept _ h1SF (callFree_setFrontierFunction 0) (by decide)⟩

section PrunePreservation
open private reachableNames functionCalls from Fir.Wasm.Emit.ResidentDeadCode
open private ResidentDeadCode.instructionCalls from Fir.Wasm.Emit.ResidentDeadCode

mutual

private theorem deadCode_inst_subset (x : Name) (i : Fir.Wasm.Instruction) (acc : List Name)
    (hx : x ∈ acc) : x ∈ ResidentDeadCode.instructionCalls acc i := by
  cases i with
  | call t =>
    cases t with
    | declaration n => rw [ResidentDeadCode.instructionCalls.eq_def]; exact List.mem_cons_of_mem _ hx
    | runtime _ => rw [ResidentDeadCode.instructionCalls.eq_def]; exact hx
  | block _ body | loop _ body =>
    rw [ResidentDeadCode.instructionCalls.eq_def]
    exact deadCode_list_subset x body acc hx
  | ifElse t e =>
    rw [ResidentDeadCode.instructionCalls.eq_def]
    exact deadCode_list_subset x e _ (deadCode_list_subset x t acc hx)
  | _ => rw [ResidentDeadCode.instructionCalls.eq_def]; exact hx
termination_by sizeOf i

private theorem deadCode_list_subset (x : Name) (is : List Fir.Wasm.Instruction) (acc : List Name)
    (hx : x ∈ acc) : x ∈ is.foldl ResidentDeadCode.instructionCalls acc := by
  cases is with
  | nil => exact hx
  | cons i rest =>
    rw [List.foldl_cons]
    exact deadCode_list_subset x rest _ (deadCode_inst_subset x i acc hx)
termination_by sizeOf is

end

private theorem reachableNames_preserves
    (fns : Std.HashMap Name Fir.Wasm.Function) (imps : Std.HashSet Name)
    (pending : List Name) (seen final : Std.HashSet Name)
    (ok : reachableNames fns imps pending seen = .ok final) :
    (∀ x, seen.contains x = true → final.contains x = true) ∧
    (∀ x ∈ pending, final.contains x = true) := by
  match pending with
  | [] =>
    rw [reachableNames.eq_def] at ok
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | name :: rest =>
    rw [reachableNames.eq_def] at ok
    dsimp only at ok
    by_cases hSeen : seen.contains name = true
    · simp only [hSeen, ↓reduceIte] at ok
      obtain ⟨h1, h2⟩ := reachableNames_preserves fns imps rest seen final ok
      refine ⟨h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1 x hSeen
      · exact h2 x hx
    · simp only [hSeen, ↓reduceIte] at ok
      cases hFind : fns[name]? with
      | some fn =>
        rw [hFind] at ok
        dsimp only at ok
        have hMem : name ∈ fns :=
          Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hFind])
        have hSz : (fns.erase name).size < fns.size := by
          have hNz : fns.size ≠ 0 := fun h0 =>
            Std.HashMap.not_mem_of_isEmpty (by simp [Std.HashMap.isEmpty_eq_size_eq_zero, h0]) hMem
          rw [Std.HashMap.size_erase, ite_eq_left hMem]; omega
        obtain ⟨h1, h2⟩ := reachableNames_preserves (fns.erase name) imps
          (functionCalls fn rest) (seen.insert name) final ok
        refine ⟨fun x hx => h1 x (by simp [hx]), fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1 x (by simp)
        · exact h2 x (deadCode_list_subset x fn.body rest hx)
      | none =>
        rw [hFind] at ok
        dsimp only at ok
        by_cases hImp : imps.contains name = true
        · simp only [hImp, ↓reduceIte] at ok
          obtain ⟨h1, h2⟩ := reachableNames_preserves fns imps rest (seen.insert name) final ok
          refine ⟨fun x hx => h1 x (by simp [hx]), fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h1 x (by simp)
          · exact h2 x hx
        · simp only [hImp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at ok
          cases ok
termination_by (fns.size, pending.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (Nat.lt_succ_self _)
    | (apply Prod.Lex.left
       have hMem' : name ∈ fns :=
         Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hFind])
       have _hNz' : fns.size ≠ 0 := fun h0 =>
         Std.HashMap.not_mem_of_isEmpty (by simp [Std.HashMap.isEmpty_eq_size_eq_zero, h0]) hMem'
       rw [Std.HashMap.size_erase, ite_eq_left hMem']; omega)

private theorem pruneToExports_preserves_pure
    {m out : Fir.Wasm.Module} {exports : Array Name}
    (hData : m.dataSegments = #[]) (hInit : m.initializers = #[])
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) :
    out.dataSegments = #[] ∧ out.initializers = #[] ∧
    out.globals = m.globals ∧
    out.exports = exports ∧
    ∀ f ∈ m.functions, f.name ∈ exports → f ∈ out.functions := by
  have hPost : Post (fun out =>
      out.dataSegments = #[] ∧ out.initializers = #[] ∧
      out.globals = m.globals ∧
      out.exports = exports ∧
      ∀ f ∈ m.functions, f.name ∈ exports → f ∈ out.functions)
      (ResidentDeadCode.pruneToExports m exports false) := by
    unfold ResidentDeadCode.pruneToExports ResidentDeadCode.prune
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals
      rename_i reach hReach _ hMapM
      have hOld : ({ m with exports := exports } : Fir.Wasm.Module).cacheGlobalCount = 0 := by
        simp [Fir.Wasm.Module.cacheGlobalCount, hInit]
      have hInitF : m.initializers.filter reach.contains = #[] := by
        simp [hInit]
      have hNew : ({ m with
          functions := m.functions.filter (fun fn => reach.contains fn.name)
          exports := exports
          initializers := m.initializers.filter reach.contains } : Fir.Wasm.Module).cacheGlobalCount = 0 := by
        simp [Fir.Wasm.Module.cacheGlobalCount, hInitF]
      have hRemapId : ∀ (idxMap : Std.HashMap Name Nat) f, remapFunction m.initializers idxMap
          ({ m with exports := exports } : Fir.Wasm.Module).cacheGlobalCount
          ({ m with
            functions := m.functions.filter (fun fn => reach.contains fn.name)
            exports := exports
            initializers := m.initializers.filter reach.contains } : Fir.Wasm.Module).cacheGlobalCount
          f = .ok f := by
        intro idxMap f
        rw [hOld, hNew]
        exact remapFunction_zeroCache m.initializers idxMap f
      have hMapEq : ∀ (idxMap : Std.HashMap Name Nat),
          (m.functions.filter (fun fn => reach.contains fn.name)).mapM
          (remapFunction m.initializers idxMap
            ({ m with exports := exports } : Fir.Wasm.Module).cacheGlobalCount
            ({ m with
              functions := m.functions.filter (fun fn => reach.contains fn.name)
              exports := exports
              initializers := m.initializers.filter reach.contains } : Fir.Wasm.Module).cacheGlobalCount) =
          .ok (m.functions.filter (fun fn => reach.contains fn.name)) := by
        intro idxMap
        rw [Array.mapM_eq_mapM_toList]
        have hL : ∀ (xs : List Fir.Wasm.Function),
            xs.mapM (remapFunction m.initializers idxMap
              ({ m with exports := exports } : Fir.Wasm.Module).cacheGlobalCount
              ({ m with
                functions := m.functions.filter (fun fn => reach.contains fn.name)
                exports := exports
                initializers := m.initializers.filter reach.contains } : Fir.Wasm.Module).cacheGlobalCount) =
            .ok xs := by
          intro xs
          induction xs with
          | nil => rfl
          | cons g gs ih =>
            rw [List.mapM_cons, hRemapId idxMap g, ih]; rfl
        rw [hL]; rfl
      rw [hMapEq _] at hMapM
      cases hMapM
      refine ⟨hData, hInitF, rfl, rfl, fun f hf hExp => ?_⟩
      refine Array.mem_filter.mpr ⟨hf, ?_⟩
      exact (reachableNames_preserves _ _ _ _ _ hReach).2 f.name (Array.mem_toList_iff.mpr hExp)
  exact hPost out ok

end PrunePreservation

private theorem boundsFunctions_names_list :
    (ResidentArray.boundsFunctions none).toList.map (·.name) =
      [ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!,
       ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!] := rfl

private theorem boundsFunctions_all_helper :
    ∀ f ∈ ResidentArray.boundsFunctions none, Helper f.name := by
  intro f hf
  have hMem : f.name ∈ (ResidentArray.boundsFunctions none).toList.map (·.name) :=
    List.mem_map.mpr ⟨f, Array.mem_toList_iff.mpr hf, rfl⟩
  rw [boundsFunctions_names_list] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with h | h | h | h | h | h <;> rw [h] <;>
    simp only [ResidentArray.externalName] <;> helper

private theorem arrayExternalName_ne_heap (d : Name) (s : String)
    (h5 : s.toList[4]? = some 'h') :
    ResidentArray.externalName d ≠ Name.mkSimple s := by
  intro hEq
  unfold ResidentArray.externalName Name.mkSimple at hEq
  injection hEq with _ hStr
  have hL : (toString "fir_ext_" ++ toString (d.toString.replace "." "_")).toList[4]? = some 'e' := by
    change ("fir_ext_" ++ d.toString.replace "." "_").toList[4]? = some 'e'
    rw [String.toList_append]; rfl
  rw [hStr, h5] at hL
  cases hL

private theorem boundsFunctions_ne_allocator :
    ∀ f ∈ ResidentArray.boundsFunctions none,
      f.name ≠ ResidentAllocator.frontierName ∧
      f.name ≠ ResidentAllocator.setFrontierName := by
  intro f hf
  have hMem : f.name ∈ (ResidentArray.boundsFunctions none).toList.map (·.name) :=
    List.mem_map.mpr ⟨f, Array.mem_toList_iff.mpr hf, rfl⟩
  rw [boundsFunctions_names_list] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with h | h | h | h | h | h <;> rw [h] <;>
    exact ⟨arrayExternalName_ne_heap _ "fir_heap_frontier" rfl,
      arrayExternalName_ne_heap _ "fir_heap_set_frontier" rfl⟩

private theorem function_beq_name {f g : Fir.Wasm.Function} (h : (f == g) = true) :
    f.name = g.name := by
  rcases f with ⟨n1, p1, r1, l1, b1⟩
  rcases g with ⟨n2, p2, r2, l2, b2⟩
  simp only [BEq.beq, Fir.Wasm.instBEqFunction.beq, Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1

private theorem installBounds_preserves_nonBounds
    (desc : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module)
    {f : Fir.Wasm.Function} (hf : f ∈ m.functions)
    (hNotB : ∀ g ∈ ResidentArray.boundsFunctions none, g.name ≠ f.name) :
    f ∈ (ResidentPanicReport.installBounds desc m).functions := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  have hNone : (ResidentArray.boundsFunctions.zip
      (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
      (fun x => x.1 == f) = none := by
    refine Array.find?_eq_none.mpr fun p hp hEq => ?_
    have hMem : p.1 ∈ ResidentArray.boundsFunctions none := by
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hp
      rw [Array.getElem_zip]
      exact Array.getElem_mem (by rw [Array.size_zip] at hi; omega)
    exact hNotB p.1 hMem (function_beq_name hEq)
  have hInMap : f ∈ m.functions.map (fun function =>
      match (ResidentArray.boundsFunctions.zip
        (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
        (·.1 == function) with
      | some (_, reporting) => reporting
      | none => function) := by
    refine Array.mem_map.mpr ⟨f, hf, ?_⟩
    rw [hNone]
  split
  · exact hf
  · exact Array.mem_push.mpr (.inl hInMap)

private theorem installBounds_preserves_meta
    (desc : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module) :
    (ResidentPanicReport.installBounds desc m).dataSegments = m.dataSegments ∧
    (ResidentPanicReport.installBounds desc m).initializers = m.initializers ∧
    (ResidentPanicReport.installBounds desc m).globals = m.globals ∧
    (ResidentPanicReport.installBounds desc m).exports = m.exports := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem find?_eq_of_mem_nodup {fs : Array Fir.Wasm.Function}
    (hNodup : (fs.toList.map (·.name)).Nodup) {f : Fir.Wasm.Function} (hf : f ∈ fs) :
    fs.find? (·.name == f.name) = some f := by
  rw [← Array.find?_toList]
  have hMem : f ∈ fs.toList := Array.mem_toList_iff.mpr hf
  generalize fs.toList = xs at hNodup hMem
  induction xs with
  | nil => cases hMem
  | cons g gs ih =>
    rw [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hMem with rfl | hMem
    · simp
    · have hNe : g.name ≠ f.name := fun hEq =>
        hNodup.1 (List.mem_map.mpr ⟨f, hMem, hEq.symm⟩)
      simp [hNe, ih hNodup.2 hMem]

private theorem functionNames_nodup_of_validate {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    (m.functions.toList.map (·.name)).Nodup := by
  have h := declarationNames_nodup hValid
  rw [Array.toList_append, Array.toList_map] at h
  exact (List.nodup_append.mp h).2.1

private theorem reserveRange_preserves_pure
    {desc : ResidentPanicReport.Descriptor} {m out : Fir.Wasm.Module}
    (hData : m.dataSegments = #[]) (hInit : m.initializers = #[])
    (hGlobSize : m.globals.size = 1)
    (hDescFinish : desc.finish = 66568)
    (ok : ResidentPanicReport.reserveRange desc m = .ok out) :
    out.dataSegments = #[] ∧ out.initializers = #[] ∧
    out.exports = m.exports ∧
    out.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 } ∧
    out.globals[0]? = some { kind := .uint32, init := .i32 (UInt32.ofNat 66568) } ∧
    (∀ f ∈ m.functions, f.name ≠ ResidentAllocator.rewindName → f ∈ out.functions) := by
  unfold ResidentPanicReport.reserveRange at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  cases hValIn : Fir.Wasm.validateModule m with
  | error e => simp [ResidentPanicReport.validateInput, hValIn, Except.mapError] at ok
  | ok u =>
    simp only [ResidentPanicReport.validateInput, hValIn, Except.mapError] at ok
    cases hAG : allocatorGlobals? m with
    | none =>
      simp only [hAG] at ok
      repeat' first
        | split at ok
        | cases ok
    | some globals =>
      simp only [hAG] at ok
      repeat' first
        | split at ok
        | cases ok
      rename_i declarations hLoop
      obtain ⟨rfl, _⟩ := CompiledAbi.output_same ok
      -- Since `m.globals.size = 1` and `m.cacheGlobalKinds.size = 0`, `indices = [0]`, so `frontier = 0`!
      rcases globals with ⟨frontier, persistentFloor⟩
      have hCacheZero : m.cacheGlobalKinds.size = 0 := by
        simp [Fir.Wasm.Module.cacheGlobalKinds, hInit]
      have hFrontZero : frontier = 0 := by
        obtain ⟨i, small, eq⟩ := (FirTalos.Linker.allocatorGlobals_at hAG).own
        dsimp only [AllocatorGlobals.frontier] at eq
        omega
      -- Now trace the loop over `[0] ++ persistentFloor.toList`
      rw [hFrontZero, hCacheZero] at hLoop
      simp only [List.singleton_append, List.forIn_cons, Nat.sub_zero,
        Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hLoop
      cases hG0 : (m.globals[0]? == some heapStartGlobal) with
      | false =>
        simp [hG0, Bind.bind, Except.bind] at hLoop
      | true =>
        simp only [hG0, ↓reduceIte, Bind.bind, Except.bind] at hLoop
        have hLen0 : 0 < m.globals.size := by omega
        have hSet0 : (m.globals.setIfInBounds 0
            { kind := heapStartGlobal.kind, init := .i32 (ResidentPanicReport.u32 desc.finish) })[0]? =
            some { kind := .uint32, init := .i32 (UInt32.ofNat 66568) } := by
          simp [Array.getElem?_setIfInBounds, hLen0, hDescFinish, heapStartGlobal,
            ResidentPanicReport.u32]
        have hFinalG0 : declarations[0]? =
            some { kind := .uint32, init := .i32 (UInt32.ofNat 66568) } := by
          cases hPF : persistentFloor with
          | none =>
            rw [hPF] at hLoop
            simp only [Option.toList_none, List.forIn_nil, Pure.pure, Except.pure,
              Except.ok.injEq, Array.set!_eq_setIfInBounds] at hLoop
            subst hLoop
            exact hSet0
          | some p =>
            rw [hPF] at hLoop
            simp only [Option.toList_some, List.forIn_cons, List.forIn_nil,
              Nat.sub_zero, Bind.bind, Except.bind, Pure.pure, Except.pure,
              Array.set!_eq_setIfInBounds] at hLoop
            by_cases hGp : ((m.globals.setIfInBounds 0
                { kind := heapStartGlobal.kind,
                  init := .i32 (ResidentPanicReport.u32 desc.finish) })[p]? ==
                some heapStartGlobal) = true
            · simp only [hGp, ↓reduceIte, Except.ok.injEq] at hLoop
              subst hLoop
              by_cases hp0 : p = 0
              · subst hp0
                simp [Array.getElem?_setIfInBounds, hLen0, hDescFinish, heapStartGlobal,
                  ResidentPanicReport.u32]
              · simp [Array.getElem?_setIfInBounds, hp0, hSet0]
            · simp only [hGp, ↓reduceIte] at hLoop
              cases hLoop
        refine ⟨hData, hInit, rfl, ?_, hFinalG0, ?_⟩
        · simp [hDescFinish, pageBytes, ResidentPanicReport.u32]
        · intro f hf hNe
          refine Array.mem_map.mpr ⟨f, hf, ?_⟩
          simp [hNe]

/-- Master pure-module compilation facts: for any `CompiledArtifact` of
`typedBinaryBackend` whose lowered module satisfies `PureLowered` and contains
a call-free entry function `fn`, the decoded `.wasm` module and its translated
rows carry `fn` (under `binaryName entry`), `frontierFunction 0`, and
`setFrontierFunction 0` verbatim, with empty data segments, empty initializers,
initial 2-page memory, initial frontier global `66568`, and report range
`[1024, 66568)`. -/
structure BinaryPureCompiled (art : BinaryArtifact) (rows : List Wasm.Function)
    (decoded : Wasm.Module) (exp : Nat) (fn : Fir.Wasm.Function) : Prop where
  decoded_ok : Decoded art.linked art.bytes rows decoded
  data_empty : art.linked.dataSegments = #[]
  inits_empty : art.linked.initializers = #[]
  imports_empty : art.linked.imports = #[]
  memory_eq : art.linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 }
  global0_eq : art.linked.globals[0]? = some { kind := .uint32, init := .i32 (UInt32.ofNat 66568) }
  report_start : linkedReportStart art.linked = 1024
  report_finish : linkedReportFinish art.linked = 66568
  slots_empty : binarySlots art = []
  frontier_mem : ResidentAllocator.frontierFunction 0 ∈ art.linked.functions
  setFrontier_mem : ResidentAllocator.setFrontierFunction 0 ∈ art.linked.functions
  frontier_export : ∃ idxF wfF,
    (translated art.linked rows).findExport ResidentAllocator.frontierName.toString = some idxF ∧
    FirTalos.function art.linked (ResidentAllocator.frontierFunction 0) = .ok wfF ∧
    rows[idxF]? = some wfF
  setFrontier_export : ∃ idxSF wfSF,
    (translated art.linked rows).findExport ResidentAllocator.setFrontierName.toString = some idxSF ∧
    FirTalos.function art.linked (ResidentAllocator.setFrontierFunction 0) = .ok wfSF ∧
    rows[idxSF]? = some wfSF
  entry_row : ∃ wf,
    FirTalos.function art.linked { fn with name := Fir.Wasm.Symbol.binaryName fn.name } = .ok wf ∧
    rows[exp]? = some wf

private theorem findExport_of_mem_exports_unique {m : Fir.Wasm.Module} {rows : List Wasm.Function}
    {entries : Array Name} {target : Name} {fn : Fir.Wasm.Function}
    (hClosed : m.imports = #[])
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (_hExports : m.exports = ((entries.map Fir.Wasm.Symbol.binaryName) ++
      ResidentLinker.allocatorExports).push ResidentPanicReport.resetName)
    (hTrans : m.functions.toList.mapM (FirTalos.function m) = .ok rows)
    (hTargetExp : target ∈ m.exports)
    (hUniqueStr : ∀ n ∈ m.exports.toList, n.toString = target.toString → n = target)
    (hFnMem : fn ∈ m.functions) (hFnName : fn.name = target) :
    ∃ idx wf, (translated m rows).findExport target.toString = some idx ∧
      FirTalos.function m fn = .ok wf ∧ rows[idx]? = some wf := by
  have hNodup := functionNames_nodup_of_validate hValid
  obtain ⟨idx, hIdxLt, hAtIdx⟩ := Array.mem_iff_getElem.mp hFnMem
  have hFindIdx : m.functions.findIdx? (·.name == target) = some idx := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hIdxLt, by simp [hAtIdx, hFnName], ?_⟩
    intro j hj hEq
    simp only [beq_iff_eq] at hEq
    have hM1 : (m.functions.toList.map (·.name))[j]'(by simp; omega) =
        (m.functions.toList.map (·.name))[idx]'(by simp; omega) := by
      simp [hEq, hAtIdx, hFnName]
    have hEqIdx : j = idx := by
      have hInj := List.nodup_iff_injective_getElem.mp hNodup
      exact Fin.val_eq_of_eq (hInj (a₁ := ⟨j, by simp; omega⟩) (a₂ := ⟨idx, by simp; omega⟩) hM1)
    omega
  obtain ⟨wf, hRowAt, hWfOk⟩ := list_mapM_getElem? hTrans
    (index := idx) (x := fn) (by simp [hIdxLt, hAtIdx])
  have hFindExp : (translated m rows).findExport target.toString = some idx := by
    rw [Wasm.Module.findExport]
    simp only [translated, hClosed, Array.size_empty, Nat.zero_add]
    exact find_named (Array.mem_toList_iff.mpr hTargetExp) hFindIdx hUniqueStr
  exact ⟨idx, wf, hFindExp, hWfOk, hRowAt⟩

private theorem frontierName_toString :
    ResidentAllocator.frontierName.toString = "fir_heap_frontier" :=
  simple_toString "fir_heap_frontier" (by decide) (by cbv) (by cbv)

private theorem setFrontierName_toString :
    ResidentAllocator.setFrontierName.toString = "fir_heap_set_frontier" :=
  simple_toString "fir_heap_set_frontier" (by decide) (by cbv) (by cbv)

private theorem rewindName_toString :
    ResidentAllocator.rewindName.toString = "fir_heap_rewind" :=
  simple_toString "fir_heap_rewind" (by decide) (by cbv) (by cbv)

private theorem allocateName_toString :
    ResidentAllocator.allocateName.toString = "fir_heap_alloc" :=
  simple_toString "fir_heap_alloc" (by decide) (by cbv) (by cbv)

private theorem resetName_toString :
    ResidentPanicReport.resetName.toString = "fir_panic_report_reset" :=
  simple_toString "fir_panic_report_reset" (by decide) (by cbv) (by cbv)

private theorem helper_export_unique_str {entries : Array Name} {target : Name}
    (hTarget : target = ResidentAllocator.frontierName ∨
      target = ResidentAllocator.setFrontierName)
    {n : Name}
    (hMem : n ∈ (((entries.map Fir.Wasm.Symbol.binaryName) ++
      ResidentLinker.allocatorExports).push ResidentPanicReport.resetName).toList)
    (hSame : n.toString = target.toString) : n = target := by
  have hTargetPrefix : target.toString.startsWith "fir_" = true := by
    rcases hTarget with rfl | rfl
    · rw [frontierName_toString]; cbv
    · rw [setFrontierName_toString]; cbv
  simp only [Array.toList_push, Array.toList_append, Array.toList_map, List.append_assoc,
    List.mem_append, List.mem_map] at hMem
  rcases hMem with ⟨e, _, rfl⟩ | hRes
  · have hNo := (Fir.Wasm.Symbol.binaryName_separate e).2
    rw [hSame, hTargetPrefix] at hNo
    cases hNo
  · simp only [ResidentLinker.allocatorExports, List.toList_toArray, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hRes
    rcases hTarget with rfl | rfl <;>
      (rcases hRes with (rfl | rfl | rfl | rfl) | rfl
       all_goals first
         | rfl
         | (simp only [frontierName_toString, setFrontierName_toString, rewindName_toString,
              allocateName_toString, resetName_toString] at hSame
            exact False.elim ((by decide : _ ≠ _) hSame)))

private theorem installFunctions_pure_spec {prep inst : Fir.Wasm.Module}
    {desc' : ResidentPanicReport.Descriptor}
    (hPrepPure : PureLowered prep)
    (hInst : ResidentPanicReport.installFunctions { capacity := floorReportBytes } prep =
      .ok (inst, desc')) :
    desc' = { start := 1024, byteLength := 65544 } ∧
    inst.imports = #[] ∧ inst.runtimeOperations = #[] ∧
    inst.initializers = #[] ∧ inst.dataSegments = #[] ∧
    inst.globals = #[] ∧ inst.closureDescriptors = #[] ∧
    (∀ f ∈ inst.functions, NoRuntimeCall f.body) ∧
    KeptExact prep.functions inst.functions := by
  have hPostInst : Post (fun p =>
      p.2 = { start := 1024, byteLength := 65544 } ∧
      p.1.imports = #[] ∧ p.1.runtimeOperations = #[] ∧
      p.1.initializers = #[] ∧ p.1.dataSegments = #[] ∧
      p.1.globals = #[] ∧ p.1.closureDescriptors = #[] ∧
      (∀ f ∈ p.1.functions, NoRuntimeCall f.body) ∧
      KeptExact prep.functions p.1.functions)
      (ResidentPanicReport.installFunctions { capacity := floorReportBytes } prep) := by
    unfold ResidentPanicReport.installFunctions
    post
    all_goals
      rename_i desc0 hPlace panMod hPanic outMod hValOut
      obtain ⟨rfl, _⟩ := CompiledAbi.output_same hValOut
      have hPlaceEq : desc0 = { start := 1024, byteLength := 65544 } := by
        rw [hPrepPure.data_empty] at hPlace
        have hComp : ResidentPanicReport.place { capacity := floorReportBytes } #[] =
            .ok { start := 1024, byteLength := 65544 } := rfl
        rw [hComp] at hPlace
        exact (Except.ok.inj hPlace).symm
      have hPanicEq : panMod = prep := by
        unfold installPanic at hPanic
        rw [hPrepPure.imports_empty] at hPanic
        simp [Array.find?_empty, Pure.pure, Except.pure] at hPanic
        exact hPanic.symm
      subst hPanicEq
      refine ⟨hPlaceEq, hPrepPure.imports_empty, hPrepPure.ops_empty, hPrepPure.inits_empty,
        hPrepPure.data_empty, hPrepPure.globals_empty, hPrepPure.descs_empty, ?_,
        KeptExact.append _ _⟩
      intro f hf
      rcases Array.mem_append.mp hf with hf | hf
      · exact hPrepPure.noRuntime f hf
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact noRuntimeCall_appendFunction _
        · exact noRuntimeCall_resetFunction _
  exact hPostInst (inst, desc') hInst

section SourceTailCalls
open private rewriteInstructions rewriteInstruction restartInstructions parameterAssignments
  localInitializations freshLoopLabel from Fir.Wasm.Emit.TailCall

private theorem noRuntimeCall_restart (f : Fir.Wasm.Function) (l : FVarId) :
    NoRuntimeCall (restartInstructions f l) := by
  refine noRuntimeCall_append (noRuntimeCall_append ?_ ?_) (noRuntimeCall_of_listBool rfl)
  · intro i hi
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
    rw [NoRuntimeCallInst.eq_def]; trivial
  · intro i hi
    unfold localInitializations at hi
    obtain ⟨⟨x, kind⟩, _, hi⟩ := List.mem_flatMap.mp hi
    dsimp only at hi
    split at hi
    · refine noRuntimeCall_append ?_ (noRuntimeCall_of_listBool rfl) i hi
      exact noRuntimeCall_of_listBool (by cases kind <;> rfl)
    · cases hi

mutual
private theorem rewriteInstructions_noRuntime (f : Fir.Wasm.Function) (l : FVarId) {r : List Fir.Wasm.Instruction}
    (hr : NoRuntimeCall r) : ∀ is, NoRuntimeCall is → NoRuntimeCall (rewriteInstructions f l r is).1 := by
  intro is h
  rw [rewriteInstructions.eq_def]
  split
  · split
    · exact hr
    · exact h
  · split
    · exact hr
    · exact h
  · next i rest _ _ =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact rewriteInstruction_noRuntime f l hr i (h i (by simp))
    · exact rewriteInstructions_noRuntime f l hr rest (fun k hk => h k (by simp [hk])) j hj
  · exact h
termination_by is => sizeOf is
decreasing_by all_goals (simp_all <;> omega)

private theorem rewriteInstruction_noRuntime (f : Fir.Wasm.Function) (l : FVarId) {r : List Fir.Wasm.Instruction}
    (hr : NoRuntimeCall r) : ∀ i, NoRuntimeCallInst i → NoRuntimeCallInst (rewriteInstruction f l r i).1 := by
  intro i h
  cases i with
  | block _ b | loop _ b =>
    rw [rewriteInstruction.eq_def]
    rw [NoRuntimeCallInst.eq_def] at h ⊢
    exact rewriteInstructions_noRuntime f l hr b h
  | ifElse a b =>
    rw [rewriteInstruction.eq_def]
    rw [NoRuntimeCallInst.eq_def] at h ⊢
    exact ⟨rewriteInstructions_noRuntime f l hr a h.1, rewriteInstructions_noRuntime f l hr b h.2⟩
  | _ => rw [rewriteInstruction.eq_def]; exact h
termination_by i => sizeOf i
end

private theorem rewriteFunction_noRuntime (f : Fir.Wasm.Function) (h : NoRuntimeCall f.body) :
    NoRuntimeCall (TailCall.rewriteFunction f).1.body := by
  unfold TailCall.rewriteFunction
  split
  · exact h
  · dsimp only
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rw [NoRuntimeCallInst.eq_def]
    have body := rewriteInstructions_noRuntime f (freshLoopLabel f) (noRuntimeCall_restart f (freshLoopLabel f)) f.body h
    show NoRuntimeCall _
    split
    · exact noRuntimeCall_append body (noRuntimeCall_of_listBool rfl)
    · exact body

/-- The early tail-call pass on a module without runtime operations. -/
private theorem sourceTailCalls_spec {steps : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (ok : sourceTailCalls steps m = .ok out) (hAll : ∀ f ∈ m.functions, NoRuntimeCall f.body) :
    out.imports = m.imports ∧ out.runtimeOperations = m.runtimeOperations ∧ out.initializers = m.initializers ∧
    out.globals = m.globals ∧ out.closureDescriptors = m.closureDescriptors ∧ out.dataSegments = m.dataSegments ∧
    (∀ f ∈ out.functions, NoRuntimeCall f.body) ∧ KeptExact m.functions out.functions := by
  rcases ResidentLinker.sourceTailCalls_ok ok with rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hAll, .refl _⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun f hf => ?_,
      .map _ _ fun f hcf _ => tailCall_rewriteFunction_of_callFree f hcf⟩
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    exact rewriteFunction_noRuntime g (hAll g hg)
end SourceTailCalls

private theorem linkModule_pure_spec {prep inst linked0 : Fir.Wasm.Module}
    {entries : Array Name} {entry : Name} {fn : Fir.Wasm.Function} {iFn : Nat}
    (hPrepOps : prep.runtimeOperations = #[])
    (hInstImp : inst.imports = #[]) (hInstOps : inst.runtimeOperations = #[])
    (hInstInit : inst.initializers = #[]) (hInstData : inst.dataSegments = #[])
    (hInstGlob : inst.globals = #[]) (hInstDesc : inst.closureDescriptors = #[])
    (hInstAll : ∀ f ∈ inst.functions, NoRuntimeCall f.body)
    (hInstKept : KeptExact prep.functions inst.functions)
    (hFnPrepAt : prep.functions[iFn]? = some { fn with name := Fir.Wasm.Symbol.binaryName entry })
    (hCF : CallFree fn.body) (hReq : entry ∈ entries)
    (hLM : ResidentLinker.linkModule
      { ResidentLinker.closedApplicationAvailablePolicy prep (entries.map Fir.Wasm.Symbol.binaryName) with
        publicExports := some (((entries.map Fir.Wasm.Symbol.binaryName) ++
          ResidentLinker.allocatorExports).push ResidentPanicReport.resetName) } inst = .ok linked0) :
    let pubExports := ((entries.map Fir.Wasm.Symbol.binaryName) ++
      ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
    linked0.dataSegments = #[] ∧ linked0.initializers = #[] ∧
    linked0.globals.size = 1 ∧
    linked0.exports = pubExports ∧
    { fn with name := Fir.Wasm.Symbol.binaryName entry } ∈ linked0.functions ∧
    ResidentAllocator.frontierFunction 0 ∈ linked0.functions ∧
    ResidentAllocator.setFrontierFunction 0 ∈ linked0.functions := by
  let pubExports := ((entries.map Fir.Wasm.Symbol.binaryName) ++
    ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
  have hCSEmpty : availableCallSiteRewrites
      (ResidentLinker.availableCommonSteps prep ++ ResidentLinker.closedApplicationFamilySteps)
      inst = #[] := by
    unfold availableCallSiteRewrites
    simp only [hInstImp, hInstOps, Array.filterMap_empty]
    refine Array.filter_eq_empty_iff.mpr fun rw _ => ?_
    cases rw.target <;> simp
  have hRefId : inst.functions.map (ResidentCallSite.refineFunctionLocals
      (availableCallSiteRewrites
        (ResidentLinker.availableCommonSteps prep ++ ResidentLinker.closedApplicationFamilySteps)
        inst)) = inst.functions := by
    rw [hCSEmpty]
    exact (Array.map_congr_left fun f _ => refineFunctionLocals_empty f).trans (Array.map_id _)
  have hSpecId : ResidentRelease.specializeCheckedDecrements inst = inst := by
    have hSpecFn : inst.functions.map ResidentRelease.specializeCheckedDecrementFunction =
        inst.functions :=
      (Array.map_congr_left fun f hf =>
        specializeCheckedDecrementFunction_of_noRuntime f (hInstAll f hf)).trans (Array.map_id _)
    unfold ResidentRelease.specializeCheckedDecrements
    dsimp only
    rw [hSpecFn, collectRuntimeOps_eq_empty_of_noRuntime hInstAll, hInstImp]
    cases inst; simp only at hInstImp hInstOps; subst hInstImp hInstOps; simp
  have hHasRel : (ResidentLinker.availableCommonSteps prep ++
      ResidentLinker.closedApplicationFamilySteps).contains .releases = true := by
    have hSteps : ResidentLinker.availableCommonSteps prep ++
        ResidentLinker.closedApplicationFamilySteps =
        (preCacheSteps.push .cacheSets ++ postCacheSteps).push .directSelfTailCallsAvailable := by
      apply Array.toList_inj.mp
      simpa [preCacheSteps, postCacheSteps] using availableCommonSteps_of_empty hPrepOps
    rw [hSteps, Array.contains, Array.any_eq_true]
    exact ⟨10, by decide, rfl⟩
  have hInstWithFn : ({ inst with functions := inst.functions } : Fir.Wasm.Module) = inst := by
    cases inst; rfl
  let pol : ResidentLinker.Policy :=
    { steps := ResidentLinker.availableCommonSteps prep ++ ResidentLinker.closedApplicationFamilySteps,
      validateEachStep := false,
      publicExports := some pubExports,
      allowedExternalImports := none,
      requireResidentMemory := true,
      requireZeroImports := true,
      requireNoRuntimeOperations := true }
  have hLM' : ResidentLinker.linkModule pol inst = .ok linked0 := hLM
  clear hLM
  have hBindPure : ∀ {α β : Type} (a : α) (k : α → Except Source.CompileError β),
      (pure a >>= k) = k a := fun _ _ => rfl
  have hBindOk : ∀ {α β : Type} (a : α) (k : α → Except Source.CompileError β),
      (Except.ok a >>= k) = k a := fun _ _ => rfl
  unfold ResidentLinker.linkModule at hLM'
  obtain ⟨_, _, hLM'⟩ := boundOk hLM'
  cases hVal1 : Fir.Wasm.validateModule inst with
  | error e =>
    rw [hVal1] at hLM'
    cases hLM'
  | ok u1 =>
    rw [hVal1] at hLM'
    dsimp only at hLM'
    rw [hBindPure] at hLM'
    dsimp only [pol] at hLM'
    rw [route_empty hInstInit] at hLM'
    dsimp only [Except.mapError] at hLM'
    rw [hBindOk] at hLM'
    obtain ⟨_, _, hLM'⟩ := boundOk hLM'
    rw [hRefId, hInstWithFn, hHasRel] at hLM'
    simp only [↓reduceIte, hSpecId] at hLM'
    obtain ⟨early, hEarly, hLM'⟩ := boundOk hLM'
    obtain ⟨hEImp, hEOps, hEInit, hEGlob, hEDesc, hEData, hEAll, hEKept⟩ := sourceTailCalls_spec hEarly hInstAll
    cases hVal2 : Fir.Wasm.validateModule early with
    | error e =>
      rw [hVal2] at hLM'
      cases hLM'
    | ok u2 =>
      rw [hVal2] at hLM'
      dsimp only at hLM'
      simp only [Bool.false_eq_true, ↓reduceIte] at hLM'
      obtain ⟨mid, hPlanned, hLM'⟩ := boundOk hLM'
      obtain ⟨pruned, hPruneMap, hLM'⟩ := boundOk hLM'
      obtain ⟨_, _, hRet⟩ := boundOk hLM'
      have hLinkedEq : pruned = linked0 := Except.ok.inj hRet
      subst hLinkedEq
      have hMidMeta := applyStepsPlanned_preserves_data_and_init _ _ #[] hPlanned
      rw [availableCommonSteps_of_empty hPrepOps] at hPlanned
      obtain ⟨hMidKept, hMidG1, hMidF, hMidSF⟩ :=
        applyStepsPlanned_closedApp_empty (hEImp.trans hInstImp) (hEOps.trans hInstOps) (hEInit.trans hInstInit)
          (hEGlob.trans hInstGlob) (hEDesc.trans hInstDesc) hEAll hPlanned
      have hFnMid : { fn with name := Fir.Wasm.Symbol.binaryName entry } ∈ mid.functions := by
        have hAt := ((hInstKept.trans hEKept).trans hMidKept) iFn
          { fn with name := Fir.Wasm.Symbol.binaryName entry } hFnPrepAt hCF
          (CompiledDecode.binaryName_ne_replaced entry).1
        exact Array.mem_of_getElem? hAt
      replace hPruneMap := CompiledAbi.transform_ok hPruneMap
      obtain ⟨hPData, hPInit, hPGlob, hPExp, hPMem⟩ :=
        pruneToExports_preserves_pure (hMidMeta.1.trans (hEData.trans hInstData))
          (hMidMeta.2.trans (hEInit.trans hInstInit)) hPruneMap
      refine ⟨hPData, hPInit, by rw [hPGlob, hMidG1], hPExp, ?_, ?_, ?_⟩
      · exact hPMem _ hFnMid (Array.mem_push.mpr (.inl (Array.mem_append.mpr
          (.inl (Array.mem_map_of_mem hReq)))))
      · exact hPMem _ hMidF (Array.mem_push.mpr (.inl (Array.mem_append.mpr
          (.inr (by simp [ResidentLinker.allocatorExports, ResidentAllocator.frontierFunction])))))
      · exact hPMem _ hMidSF (Array.mem_push.mpr (.inl (Array.mem_append.mpr
          (.inr (by simp [ResidentLinker.allocatorExports, ResidentAllocator.setFrontierFunction])))))

/-- Every `CompiledArtifact` of `typedBinaryBackend` from a `PureLowered`
module containing a call-free entry function `fn` satisfies `BinaryPureCompiled`. -/
theorem binaryCompiled_pure_facts {program : ImpureProgram} {entries : Array Name}
    {entry : Name} {lowered : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (art : CompiledArtifact typedBinaryBackend program entries entry)
    (hLower : lowerWithTailCalls program = .ok lowered)
    (hPure : PureLowered lowered)
    (hFnMem : fn ∈ lowered.functions) (hFnName : fn.name = entry)
    (hCF : CallFree fn.body) (hReq : entry ∈ entries) :
    ∃ rows decoded, BinaryPureCompiled art.artifact rows decoded art.exportSymbol fn := by
  have hArt : compileBinaryArtifact program entries = .ok art.artifact := by
    have hComp := art.compiled
    unfold typedBinaryBackend binaryBackend at hComp
    dsimp only at hComp
    cases hCA : compileBinaryArtifact program entries with
    | error e => simp [hCA, Bind.bind, Except.bind] at hComp
    | ok built =>
      simp only [hCA, Bind.bind, Except.bind] at hComp
      split at hComp
      · cases hComp; rfl
      · simp [throw, throwThe, MonadExceptOf.throw] at hComp
  obtain ⟨rows, decoded, d⟩ := compileBinaryArtifact_decodes hArt
  have hArtCopy := hArt
  unfold compileBinaryArtifact at hArtCopy
  rw [hLower] at hArtCopy
  obtain ⟨_, hEqL, hArtCopy⟩ := boundOk hArtCopy
  cases hEqL
  dsimp only at hArtCopy
  obtain ⟨⟨linked, desc⟩, hLinkMap, hRest⟩ := boundOk hArtCopy
  have hLinkedEq : linked = art.artifact.linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hRest
    repeat' first
      | split at hRest
      | cases hRest
    exact congrArg BinaryArtifact.linked (Except.ok.inj hRest)
  subst hLinkedEq
  replace hLinkMap := CompiledAbi.mapError_ok hLinkMap
  -- Step 1: `BinaryNames.prepare lowered`
  let prep := BinaryNames.prepare lowered
  have hPrepPure := prepare_pureLowered hPure
  obtain ⟨iFn, hiFnLt, hiFnAt⟩ := Array.mem_iff_getElem.mp hFnMem
  let fnPrep := renCallFreeFn fn (Fir.Wasm.Symbol.binaryName entry)
  have hCFPrep : CallFree fnPrep.body := callFree_binaryNames_instructions id hCF
  have hFnPrepAt : prep.functions[iFn]? = some fnPrep := by
    have h := prepare_callFree_at (m := lowered) (i := iFn) (f := fn) (by simp [hiFnLt, hiFnAt]) hCF
    simpa [prep, fnPrep, hFnName] using h
  -- Step 2: Unfold `ResidentPanicReport.link`
  unfold ResidentPanicReport.link at hLinkMap
  obtain ⟨⟨inst, desc'⟩, hInst, hLinkMap⟩ := boundOk hLinkMap
  dsimp only at hLinkMap
  obtain ⟨linked0, hLMMap, hLinkMap⟩ := boundOk hLinkMap
  obtain ⟨resFinal, hRes, hPairEq⟩ := boundOk hLinkMap
  have hResEq : resFinal = art.artifact.linked ∧ desc' = desc := Prod.mk.inj (Except.ok.inj hPairEq)
  obtain ⟨rfl, rfl⟩ := hResEq
  -- Step 2a: Analyze `installFunctions`
  obtain ⟨hDescEq, hInstImp, hInstOps, hInstInit, hInstData, hInstGlob, hInstDesc,
    hInstAll, hInstKept⟩ := installFunctions_pure_spec hPrepPure hInst
  -- Step 2b: Analyze `ResidentLinker.linkModule`
  let pubExports := ((entries.map Fir.Wasm.Symbol.binaryName) ++
    ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
  replace hLMMap := CompiledAbi.mapError_ok hLMMap
  obtain ⟨hL0Data, hL0Init, hL0G1, hL0Exp, hL0Fn, hL0F, hL0SF⟩ :=
    linkModule_pure_spec hPrepPure.ops_empty hInstImp hInstOps hInstInit hInstData
      hInstGlob hInstDesc hInstAll hInstKept hFnPrepAt hCFPrep hReq hLMMap
  -- Step 2c: `installBounds` + `reserveRange`
  have hBMeta := installBounds_preserves_meta desc' linked0
  have hBFn : fnPrep ∈
      (ResidentPanicReport.installBounds desc' linked0).functions :=
    installBounds_preserves_nonBounds desc' linked0 hL0Fn fun g hg hEq => by
      dsimp only [fnPrep, renCallFreeFn] at hEq
      exact CompiledEntry.binaryName_not_helper entry (hEq ▸ boundsFunctions_all_helper g hg)
  have hBF : ResidentAllocator.frontierFunction 0 ∈
      (ResidentPanicReport.installBounds desc' linked0).functions :=
    installBounds_preserves_nonBounds desc' linked0 hL0F fun g hg =>
      (boundsFunctions_ne_allocator g hg).1
  have hBSF : ResidentAllocator.setFrontierFunction 0 ∈
      (ResidentPanicReport.installBounds desc' linked0).functions :=
    installBounds_preserves_nonBounds desc' linked0 hL0SF fun g hg =>
      (boundsFunctions_ne_allocator g hg).2
  have hDescFinish : desc'.finish = 66568 := by
    rw [hDescEq]; rfl
  obtain ⟨hRData, hRInit, hRExp, hRMem, hRG0, hRKeep⟩ :=
    reserveRange_preserves_pure (hBMeta.1.trans hL0Data) (hBMeta.2.1.trans hL0Init)
      (by rw [hBMeta.2.2.1, hL0G1]) hDescFinish hRes
  have hExpEq : art.artifact.linked.exports = pubExports :=
    hRExp.trans (hBMeta.2.2.2.trans hL0Exp)
  have hFnFinal : fnPrep ∈ art.artifact.linked.functions :=
    hRKeep _ hBFn (CompiledDecode.binaryName_ne_replaced entry).1
  have hFFinal : ResidentAllocator.frontierFunction 0 ∈ art.artifact.linked.functions :=
    hRKeep _ hBF (by decide)
  have hSFFinal : ResidentAllocator.setFrontierFunction 0 ∈ art.artifact.linked.functions :=
    hRKeep _ hBSF (by decide)
  -- Step 3: Exports & rows in `translated art.artifact.linked rows`
  have hFrontExp := findExport_of_mem_exports_unique d.closed d.valid hExpEq d.translated
    (by rw [hExpEq]; exact Array.mem_push.mpr (.inl (Array.mem_append.mpr
      (.inr (by simp [ResidentLinker.allocatorExports])))))
    (fun n hn hs => helper_export_unique_str (.inl rfl) (hExpEq ▸ hn) hs)
    hFFinal rfl
  have hSetFrontExp := findExport_of_mem_exports_unique d.closed d.valid hExpEq d.translated
    (by rw [hExpEq]; exact Array.mem_push.mpr (.inl (Array.mem_append.mpr
      (.inr (by simp [ResidentLinker.allocatorExports])))))
    (fun n hn hs => helper_export_unique_str (.inr rfl) (hExpEq ▸ hn) hs)
    hSFFinal rfl
  obtain ⟨iExp, fnExp, hAtExp, hNameExp, hLookupExp⟩ :=
    CompiledDecode.entry_resolves_in d hExpEq hReq
  have hExpSymEq : art.exportSymbol = iExp := by
    have hExpd := art.exported
    simp only [typedBinaryBackend, binaryBackend] at hExpd
    rw [hLookupExp] at hExpd
    exact (Prod.mk.inj (Option.some.inj hExpd)).1.symm
  have hFnExpEq : fnExp = fnPrep := by
    have hNodup := functionNames_nodup_of_validate d.valid
    have h1 := find?_eq_of_mem_nodup hNodup (Array.mem_of_getElem? hAtExp)
    have h2 := find?_eq_of_mem_nodup hNodup hFnFinal
    rw [hNameExp] at h1
    exact Option.some.inj (h1.symm.trans h2)
  obtain ⟨wfEntry, hRowEntry, hWfEntryOk⟩ := list_mapM_getElem? d.translated
    (index := iExp) (x := fnExp) (by simpa using hAtExp)
  rw [hFnExpEq] at hWfEntryOk
  have hWfEntryOk' : FirTalos.function art.artifact.linked
      { fn with name := Fir.Wasm.Symbol.binaryName fn.name } = .ok wfEntry := by
    have h1 := (function_renCallFreeFn_of_callFree art.artifact.linked fn _ hCF).mp hWfEntryOk
    simpa [hFnName] using h1
  rw [← hExpSymEq] at hRowEntry
  refine ⟨rows, decoded, {
    decoded_ok := d
    data_empty := hRData
    inits_empty := hRInit
    imports_empty := d.closed
    memory_eq := hRMem
    global0_eq := hRG0
    report_start := by simp [linkedReportStart, hRData, align8, heapBase, target]
    report_finish := by
      simp [linkedReportFinish, linkedReportStart, hRData, align8, heapBase, target,
        ResidentPanicReport.reportHeaderBytes, floorReportBytes]
    slots_empty := by
      have same : lowered = art.artifact.source := Except.ok.inj (hLower.symm.trans (compileBinaryArtifact_source hArt))
      exact binarySlots_empty (same ▸ hPure.inits_empty)
    frontier_mem := hFFinal
    setFrontier_mem := hSFFinal
    frontier_export := hFrontExp
    setFrontier_export := hSetFrontExp
    entry_row := ⟨wfEntry, hWfEntryOk', hRowEntry⟩ }⟩

/-! ## 6. Memory, frontier, and `binaryHeapRel` preservation -/

private theorem functionTerminal_eq_nil_of_getLast_ret (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hLast : fn.body.getLast? = some .ret) :
    FirTalos.functionTerminal m fn = [] := by
  unfold FirTalos.functionTerminal
  dsimp only
  cases Fir.Wasm.checkInstructions _ (some []) fn.body with
  | error _ => rfl
  | ok flow =>
    simp only [hLast]
    cases flow.fallthrough.isNone <;> rfl

private theorem adapted_frontierFunction (m : Fir.Wasm.Module) :
    FirTalos.function m (ResidentAllocator.frontierFunction 0) =
      .ok { params := [], results := [.i32], locals := [], body := [.globalGet 0, .ret] } := by
  have hTerm : FirTalos.functionTerminal m (ResidentAllocator.frontierFunction 0) = [] :=
    functionTerminal_eq_nil_of_getLast_ret m _ rfl
  unfold FirTalos.function
  rw [hTerm]
  simp [ResidentAllocator.frontierFunction, FirTalos.instructions, FirTalos.instruction,
    FirTalos.abiKind, FirTalos.valueType, Fir.Wasm.AbiKind.valueType,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private def setFrontierWasmBody (k : Nat) : Wasm.Program := [
  .globalGet k,
  .localSet 1,
  .localGet 0,
  .localGet 1,
  .ltU,
  .iff 0 0 [.unreachable] [],
  .localGet 0,
  .const (UInt32.ofNat heapBase),
  .ltU,
  .iff 0 0 [.unreachable] [],
  .localGet 0,
  .const (UInt32.ofNat (target.heapAlignment - 1)),
  .and,
  .iff 0 0 [.unreachable] [],
  .localGet 0,
  .const 1,
  .sub,
  .const 16,
  .shrU,
  .const 1,
  .add,
  .localSet 2,
  .memorySize,
  .localSet 3,
  .localGet 3,
  .localGet 2,
  .ltU,
  .iff 0 0 [.unreachable] [],
  .localGet 0,
  .globalSet k,
  .ret]

private theorem instructions_cons_ok {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {i : Fir.Wasm.Instruction} {rest : List Fir.Wasm.Instruction}
    {wi : Wasm.Instruction} {wrest : Wasm.Program}
    (h1 : FirTalos.instruction m fn labels i = .ok wi)
    (h2 : FirTalos.instructions m fn labels rest = .ok wrest) :
    FirTalos.instructions m fn labels (i :: rest) = .ok (wi :: wrest) := by
  simp [FirTalos.instructions, h1, h2, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem adapted_setFrontierFunction (m : Fir.Wasm.Module) (k : Nat) :
    FirTalos.function m (ResidentAllocator.setFrontierFunction k) =
      .ok { params := [.i32], results := [], locals := [.i32, .i32, .i32],
            body := setFrontierWasmBody k } := by
  have hTerm : FirTalos.functionTerminal m (ResidentAllocator.setFrontierFunction k) = [] :=
    functionTerminal_eq_nil_of_getLast_ret m _ rfl
  have hBody : FirTalos.instructions m (ResidentAllocator.setFrontierFunction k) []
      (ResidentAllocator.setFrontierFunction k).body = .ok (setFrontierWasmBody k) := by
    dsimp only [ResidentAllocator.setFrontierFunction, trapWhenTrue, requireAligned, pagesForEnd,
      u32, setFrontierWasmBody, List.cons_append, List.nil_append]
    repeat (refine instructions_cons_ok (by
      simp [FirTalos.instruction, FirTalos.instructions, FirTalos.findFVar?,
        address, current, requiredPages, currentPages, Bind.bind, Except.bind, Pure.pure, Except.pure]) ?_)
    simp [FirTalos.instructions, Pure.pure, Except.pure]
  unfold FirTalos.function
  rw [hBody, hTerm]
  rfl

theorem exec_step_fallthrough {α : Type} {fuel : Nat} {m : Wasm.Module}
    {st st' : Wasm.Store α} {s s' : Wasm.Locals} {i : Wasm.Instruction} {rest : Wasm.Program}
    {env : Wasm.HostEnv α}
    (h : Wasm.execOne fuel m st s i env = .Fallthrough st' s') :
    Wasm.exec fuel m st s (i :: rest) env = Wasm.exec fuel m st' s' rest env := by
  rw [Wasm.exec.eq_def]
  dsimp only
  rw [h]

theorem exec_localGet {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {i : Nat} {v : Wasm.Value} {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (h : s.get i = some v) :
    Wasm.exec (fuel + 1) m st s (.localGet i :: rest) env =
      Wasm.exec (fuel + 1) m st { s with values := v :: s.values } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; dsimp only; rw [h])

theorem exec_localSet {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s s' : Wasm.Locals} {i : Nat} {v : Wasm.Value} {vs : List Wasm.Value}
    {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (hVs : s.values = v :: vs) (hSet : s.set? i v = some s') :
    Wasm.exec (fuel + 1) m st s (.localSet i :: rest) env =
      Wasm.exec (fuel + 1) m st { s' with values := vs } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; dsimp only; rw [hVs]; dsimp only; rw [hSet])

theorem exec_globalGet {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {i : Nat} {v : Wasm.Value} {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (h : st.globals.globals[i]? = some v) :
    Wasm.exec (fuel + 1) m st s (.globalGet i :: rest) env =
      Wasm.exec (fuel + 1) m st { s with values := v :: s.values } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; simp [h])

theorem exec_globalSet {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {i : Nat} {v old : Wasm.Value} {vs : List Wasm.Value}
    {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (hVs : s.values = v :: vs) (hOld : st.globals.globals[i]? = some old) :
    Wasm.exec (fuel + 1) m st s (.globalSet i :: rest) env =
      Wasm.exec (fuel + 1) m
        { st with globals := { globals := st.globals.globals.set i v } }
        { s with values := vs } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; simp [hVs, hOld])

theorem exec_const {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {v : UInt32} {rest : Wasm.Program} {env : Wasm.HostEnv α} :
    Wasm.exec (fuel + 1) m st s (.const v :: rest) env =
      Wasm.exec (fuel + 1) m st { s with values := .i32 v :: s.values } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def])

theorem exec_constI64 {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {v : UInt64} {rest : Wasm.Program} {env : Wasm.HostEnv α} :
    Wasm.exec (fuel + 1) m st s (.constI64 v :: rest) env =
      Wasm.exec (fuel + 1) m st { s with values := .i64 v :: s.values } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def])

theorem exec_add {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {a b : UInt32} {vs : List Wasm.Value}
    {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (hVs : s.values = .i32 a :: .i32 b :: vs) :
    Wasm.exec (fuel + 1) m st s (.add :: rest) env =
      Wasm.exec (fuel + 1) m st { s with values := .i32 (a + b) :: vs } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; simp [hVs])

theorem exec_sub {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {a b : UInt32} {vs : List Wasm.Value}
    {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (hVs : s.values = .i32 a :: .i32 b :: vs) :
    Wasm.exec (fuel + 1) m st s (.sub :: rest) env =
      Wasm.exec (fuel + 1) m st { s with values := .i32 (b - a) :: vs } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; simp [hVs])

theorem exec_and {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {a b : UInt32} {vs : List Wasm.Value}
    {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (hVs : s.values = .i32 a :: .i32 b :: vs) :
    Wasm.exec (fuel + 1) m st s (.and :: rest) env =
      Wasm.exec (fuel + 1) m st { s with values := .i32 (a &&& b) :: vs } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; simp [hVs])

theorem exec_shrU {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {a b : UInt32} {vs : List Wasm.Value}
    {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (hVs : s.values = .i32 b :: .i32 a :: vs) :
    Wasm.exec (fuel + 1) m st s (.shrU :: rest) env =
      Wasm.exec (fuel + 1) m st { s with values := .i32 (a >>> (b % 32)) :: vs } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; simp [hVs])

theorem exec_ltU {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {a b : UInt32} {vs : List Wasm.Value}
    {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (hVs : s.values = .i32 b :: .i32 a :: vs) :
    Wasm.exec (fuel + 1) m st s (.ltU :: rest) env =
      Wasm.exec (fuel + 1) m st
        { s with values := .i32 (if a < b then 1 else 0) :: vs } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; simp [hVs])

theorem exec_eq {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {a b : UInt32} {vs : List Wasm.Value}
    {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (hVs : s.values = .i32 b :: .i32 a :: vs) :
    Wasm.exec (fuel + 1) m st s (.eq :: rest) env =
      Wasm.exec (fuel + 1) m st
        { s with values := .i32 (if a = b then 1 else 0) :: vs } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; simp [hVs])

theorem exec_memorySize_32 {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (h32 : m.memIs64 = false) :
    Wasm.exec (fuel + 1) m st s (.memorySize :: rest) env =
      Wasm.exec (fuel + 1) m st
        { s with values := .i32 (UInt32.ofNat st.mem.pages) :: s.values } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; simp [h32, Wasm.sizeValue])

theorem exec_iff_zero_nil {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {thn : Wasm.Program} {vs : List Wasm.Value}
    {rest : Wasm.Program} {env : Wasm.HostEnv α}
    (hVs : s.values = .i32 0 :: vs) :
    Wasm.exec (fuel + 1) m st s (.iff 0 0 thn [] :: rest) env =
      Wasm.exec (fuel + 1) m st { s with values := vs } rest env :=
  exec_step_fallthrough (by rw [Wasm.execOne.eq_def]; simp [hVs, Wasm.exec])

theorem exec_iff_return {α : Type} {fuel : Nat} {m : Wasm.Module} {st st' : Wasm.Store α}
    {s : Wasm.Locals} {c : UInt32} {vs retVals : List Wasm.Value}
    {thn els rest : Wasm.Program} {env : Wasm.HostEnv α}
    (hVs : s.values = .i32 c :: vs)
    (hBranch : Wasm.exec fuel m st { s with values := vs } (if c ≠ 0 then thn else els) env =
      .Return st' retVals) :
    Wasm.exec (fuel + 1) m st s (.iff 0 0 thn els :: rest) env = .Return st' retVals := by
  rw [Wasm.exec.eq_def]
  dsimp only
  have hOne : Wasm.execOne (fuel + 1) m st s (.iff 0 0 thn els) env = .Return st' retVals := by
    rw [Wasm.execOne.eq_def]
    dsimp only
    rw [hVs]
    dsimp only
    rw [hBranch]
  rw [hOne]

theorem exec_ret {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {s : Wasm.Locals} {rest : Wasm.Program} {env : Wasm.HostEnv α} :
    Wasm.exec (fuel + 1) m st s (.ret :: rest) env = .Return st s.values := by
  rw [Wasm.exec.eq_def]
  dsimp only
  rw [Wasm.execOne.eq_def]

private theorem wasm_exec_setFrontier (tm : Wasm.Module) (st : Wasm.Store Unit)
    {k low cursor : Nat}
    (h32 : tm.memIs64 = false)
    (hG0 : st.globals.globals[k]? = some (.i32 (UInt32.ofNat low)))
    (hLow : heapBase ≤ low) (hGe : low ≤ cursor) (hLt : cursor < wordModulus)
    (hAlign : cursor % 8 = 0)
    (hPages : (cursor + wasmPageBytes - 1) / wasmPageBytes ≤ st.mem.pages)
    (hPagesLt : st.mem.pages < UInt32.size) :
    Wasm.exec 64 tm st
      (({ params := [.i32], results := [], locals := [.i32, .i32, .i32],
          body := setFrontierWasmBody k } : Wasm.Function).toLocals [.i32 (UInt32.ofNat cursor)])
      (setFrontierWasmBody k) {} =
      .Return { st with globals := { globals := st.globals.globals.set k (.i32 (UInt32.ofNat cursor)) } } [] := by
  have hCurLtU32 : cursor < UInt32.size := hLt
  have hCurToNat : (UInt32.ofNat cursor).toNat = cursor := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hCurLtU32]
  have hC1 : ¬ (UInt32.ofNat cursor < UInt32.ofNat low) := by
    rw [UInt32.lt_iff_toNat_lt, hCurToNat, UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hGe hCurLtU32)]
    omega
  have hC2 : ¬ (UInt32.ofNat cursor < UInt32.ofNat heapBase) := by
    simp only [heapBase] at hLow
    simp [UInt32.lt_iff_toNat_lt, hCurToNat, heapBase]; omega
  have hC3 : (UInt32.ofNat (target.heapAlignment - 1) &&& UInt32.ofNat cursor) = 0 := by
    apply UInt32.toNat_inj.mp
    have hAnd : (UInt32.ofNat 7 &&& UInt32.ofNat cursor).toNat = cursor % 8 := by
      change 7 &&& (UInt32.ofNat cursor).toNat = cursor % 8
      rw [hCurToNat, Nat.and_comm]
      exact Nat.and_two_pow_sub_one_eq_mod cursor 3
    simpa [target] using hAnd.trans hAlign
  have hPos : 1024 ≤ cursor := Nat.le_trans hLow hGe
  have hReqPages : ((1 : UInt32) + ((UInt32.ofNat cursor - 1) >>> (16 % 32))).toNat =
      (cursor + wasmPageBytes - 1) / wasmPageBytes := by
    have hSub : (UInt32.ofNat cursor - (1 : UInt32)).toNat = cursor - 1 := by
      rw [UInt32.toNat_sub_of_le (a := UInt32.ofNat cursor) (b := 1)
        (by simp [UInt32.le_iff_toNat_le, hCurToNat]; omega), hCurToNat]
      rfl
    have hShr : ((UInt32.ofNat cursor - 1) >>> (16 % 32)).toNat = (cursor - 1) / 65536 := by
      change (UInt32.ofNat cursor - (1 : UInt32)).toNat >>> (16 % 32) = (cursor - 1) / 65536
      rw [hSub]
      simp [Nat.shiftRight_eq_div_pow]
    have hShrLt : (cursor - 1) / 65536 < 65536 := by
      simp only [wordModulus] at hLt; omega
    rw [UInt32.toNat_add, hShr]
    simp only [UInt32.toNat_one, wasmPageBytes, UInt32.size]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hC4 : ¬ (UInt32.ofNat st.mem.pages < (1 : UInt32) + ((UInt32.ofNat cursor - 1) >>> (16 % 32))) := by
    simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt hPagesLt, hReqPages]
    omega
  dsimp only [setFrontierWasmBody, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.map_cons, List.map_nil]
  rw [exec_globalGet hG0]
  rw [exec_localSet rfl rfl]
  rw [exec_localGet rfl]
  rw [exec_localGet rfl]
  rw [exec_ltU rfl]; simp only [hC1, ↓reduceIte]
  rw [exec_iff_zero_nil rfl]
  rw [exec_localGet rfl]
  rw [exec_const]
  rw [exec_ltU rfl]; simp only [hC2, ↓reduceIte]
  rw [exec_iff_zero_nil rfl]
  rw [exec_localGet rfl]
  rw [exec_const]
  rw [exec_and rfl]; rw [hC3]
  rw [exec_iff_zero_nil rfl]
  rw [exec_localGet rfl]
  rw [exec_const]
  rw [exec_sub rfl]
  rw [exec_const]
  rw [exec_shrU rfl]
  rw [exec_const]
  rw [exec_add rfl]
  rw [exec_localSet rfl rfl]
  rw [exec_memorySize_32 h32]
  rw [exec_localSet rfl rfl]
  rw [exec_localGet rfl]
  rw [exec_localGet rfl]
  rw [exec_ltU rfl]; simp only [hC4, ↓reduceIte]
  rw [exec_iff_zero_nil rfl]
  rw [exec_localGet rfl]
  rw [exec_globalSet rfl hG0]
  rw [exec_ret]

private theorem wasm_exec_frontier (tm : Wasm.Module) (st : Wasm.Store Unit) (w : UInt32)
    (hG0 : st.globals.globals[0]? = some (.i32 w)) :
    Wasm.exec 16 tm st
      (({ params := [], results := [.i32], locals := [],
          body := [.globalGet 0, .ret] } : Wasm.Function).toLocals [])
      [.globalGet 0, .ret] {} =
      .Return st [.i32 w] := by
  dsimp only [Wasm.Function.toLocals, List.map_nil]
  rw [exec_globalGet hG0, exec_ret]

theorem resetReportHeader_pages (mem : Wasm.Mem) (desc : ResidentPanicReport.Descriptor) :
    (resetReportHeader mem desc).pages = mem.pages := by
  unfold resetReportHeader
  split <;> rfl

/-- The module exports the emitted function that sets the frontier global `k`, and this
global starts at the end of the report range. -/
structure FrontierSetter (source : Fir.Wasm.Module) (rows : List Wasm.Function) (k : Nat) : Prop where
  resolved : ∃ index row,
    (translated source rows).findExport ResidentAllocator.setFrontierName.toString = some index ∧
    FirTalos.function source (ResidentAllocator.setFrontierFunction k) = .ok row ∧
    rows[index]? = some row
  start : ((translated source rows).initialStore : Wasm.Store Unit).globals.globals[k]? =
    some (.i32 (UInt32.ofNat (linkedReportFinish source)))
  narrow : (translated source rows).memIs64 = false
  pages : ((translated source rows).initialStore : Wasm.Store Unit).mem.pages ≤ 65536

/-- The page count of the memory before a call. -/
private theorem initialMemory_pages {base : Wasm.Mem} {ms : MemoryState}
    (desc : ResidentPanicReport.Descriptor) (basePages : base.pages ≤ 65536)
    (size : ms.memory.size ≤ wordModulus) :
    ms.memory.size ≤ (resetReportHeader (loadMemory base ms) desc).pages * wasmPageBytes ∧
    (resetReportHeader (loadMemory base ms) desc).pages ≤ 65536 := by
  rw [resetReportHeader_pages]
  simp only [loadMemory, wasmPageBytes, wordModulus] at size ⊢
  omega

/-- The store before a call. The setter succeeds for every aligned frontier above the
report range, and it changes only the frontier global. -/
theorem binaryInitialStore_eq {source : Fir.Wasm.Module} {rows : List Wasm.Function} {k : Nat}
    (closed : source.imports = #[]) (setter : FrontierSetter source rows k) {init : TargetInit}
    (low : linkedReportFinish source ≤ init.state.mem.heapCursor)
    (high : init.state.mem.heapCursor < wordModulus) (aligned : init.state.mem.heapCursor % 8 = 0)
    (inside : init.state.mem.heapCursor ≤ init.state.mem.memory.size)
    (size : init.state.mem.memory.size ≤ wordModulus) :
    binaryInitialStore (translated source rows) [] init =
      setFrontierStore { ((translated source rows).initialStore : Wasm.Store Unit) with
        mem := resetReportHeader (loadMemory ((translated source rows).initialStore : Wasm.Store Unit).mem
          init.state.mem) (reportDescriptor (translated source rows)) }
        k (UInt32.ofNat init.state.mem.heapCursor) := by
  obtain ⟨index, row, found, adapted, at_⟩ := setter.resolved
  rw [adapted_setFrontierFunction] at adapted
  cases adapted
  obtain ⟨room, pages⟩ := initialMemory_pages (reportDescriptor (translated source rows)) setter.pages size
  have run := wasm_exec_setFrontier (translated source rows)
    { ((translated source rows).initialStore : Wasm.Store Unit) with
      mem := resetReportHeader (loadMemory ((translated source rows).initialStore : Wasm.Store Unit).mem
        init.state.mem) (reportDescriptor (translated source rows)) }
    setter.narrow setter.start (linkedReportFinish_ge_heapBase source) low high aligned
    (by simp only [wasmPageBytes] at room ⊢; omega)
    (by unfold UInt32.size; exact Nat.lt_of_le_of_lt pages (by decide))
  have imports : (translated source rows).imports = [] := by simp [translated, closed]
  have funcs : (translated source rows).funcs = rows := rfl
  rw [binaryInitialStore_nil]
  unfold syncInitialFrontier
  rw [found]
  unfold Wasm.run
  simp only [imports, funcs, List.getElem?_nil, List.length_nil, Nat.sub_zero, at_,
    Wasm.Function.numParams, List.length_cons, List.drop_succ_cons,
    List.drop_zero, List.take_succ_cons, List.take_zero, List.reverse_singleton]
  rw [run]
  rfl

/-- For a related start the store before a call is what the emitted allocator needs. The
memory has valid free lists for the same released blocks, and the frontier global agrees. -/
theorem binaryInitialStore_ready {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} (d : Decoded art.linked art.bytes rows decoded)
    {k : Nat} (setter : FrontierSetter art.linked rows k)
    (fits : linkedReportFinish art.linked + floorBytes < wordModulus)
    {h : Spec.Heap .bits32} {addrMap : AddrMap} {init : TargetInit}
    {blocks : ReleasedBlockIndex} (related : BinaryBlocks art blocks h init.state.mem addrMap) :
    FreeLists (binaryInitialStore (translated art.linked rows) [] init).mem init.state.mem.heapCursor blocks ∧
    AtFrontier (binaryInitialStore (translated art.linked rows) [] init) k init.state.mem.heapCursor := by
  obtain ⟨low, high, size, _, free, _⟩ := related.2 fits
  have aligned : init.state.mem.heapCursor % 8 = 0 := related.1.1.frontier.cursorAligned
  have inside := related.1.1.frontier.cursorInBounds
  obtain ⟨room, pages⟩ := initialMemory_pages (reportDescriptor (translated art.linked rows)) setter.pages size
  rw [binaryInitialStore_eq d.closed setter low high aligned inside size]
  refine ⟨?_, ?_, Nat.le_trans (linkedReportFinish_ge_heapBase _) low, aligned,
    Nat.le_trans inside room, pages⟩
  · have lists := free.loaded d related.1.1 low
      ((translated art.linked rows).initialStore : Wasm.Store Unit).mem
    rw [(binary_transport_step d).2.1] at lists
    exact lists
  · simp [setFrontierStore, (List.getElem?_eq_some_iff.mp setter.start).1]

private theorem resetReportHeader_facts (base : Wasm.Mem) (ms : MemoryState)
    (desc : ResidentPanicReport.Descriptor)
    (hBasePages : base.pages = 2)
    (hDescStart : desc.start = 1024) (hDescLen : desc.byteLength = 65544)
    (hSizeLe : ms.memory.size ≤ wordModulus) :
    let m1 := resetReportHeader (loadMemory base ms) desc
    desc.finish ≤ m1.pages * wasmPageBytes ∧
    m1.pages = max 2 ((ms.memory.size + wasmPageBytes - 1) / wasmPageBytes) ∧
    m1.pages * wasmPageBytes ≤ wordModulus ∧
    ms.memory.size ≤ m1.pages * wasmPageBytes ∧
    m1.pages < UInt32.size ∧
    readPanicReports m1 desc = .ok (#[], false) ∧
    (∀ addr, addr < 1024 ∨ 66568 ≤ addr → addr < ms.memory.size →
      m1.bytes addr = ms.memory[addr]!) ∧
    (∀ addr, 66568 ≤ addr → ms.memory.size ≤ addr →
      m1.bytes addr = base.bytes addr) := by
  have hDescFin : desc.finish = 66568 := by
    simp [ResidentPanicReport.Descriptor.finish, hDescStart, hDescLen]
  have hPagesEq : (loadMemory base ms).pages =
      max 2 ((ms.memory.size + wasmPageBytes - 1) / wasmPageBytes) := by
    simp [loadMemory, hBasePages]
  have hFits : desc.finish ≤ (loadMemory base ms).pages * wasmPageBytes := by
    rw [hDescFin, hPagesEq]
    have hGe2 : 2 ≤ max 2 ((ms.memory.size + wasmPageBytes - 1) / wasmPageBytes) :=
      Nat.le_max_left ..
    simp only [wasmPageBytes]; omega
  have hM1 : resetReportHeader (loadMemory base ms) desc =
      ((loadMemory base ms).write32 (UInt32.ofNat desc.start) 0).write32
        (UInt32.ofNat (desc.start + ResidentPanicReport.overflowOffset)) 0 := by
    simp [resetReportHeader, hFits]
  have hM1Pages : (resetReportHeader (loadMemory base ms) desc).pages =
      max 2 ((ms.memory.size + wasmPageBytes - 1) / wasmPageBytes) := by
    rw [hM1]; simp [Wasm.Mem.write32, hPagesEq]
  have hPagesBound : max 2 ((ms.memory.size + wasmPageBytes - 1) / wasmPageBytes) * wasmPageBytes ≤
      wordModulus := by
    simp only [wasmPageBytes, wordModulus] at hSizeLe ⊢
    omega
  have hSizeBound : ms.memory.size ≤
      max 2 ((ms.memory.size + wasmPageBytes - 1) / wasmPageBytes) * wasmPageBytes := by
    have h1 : (ms.memory.size + wasmPageBytes - 1) / wasmPageBytes ≤
        max 2 ((ms.memory.size + wasmPageBytes - 1) / wasmPageBytes) := Nat.le_max_right ..
    have h2 : ms.memory.size ≤
        ((ms.memory.size + wasmPageBytes - 1) / wasmPageBytes) * wasmPageBytes := by
      simp only [wasmPageBytes]; omega
    exact Nat.le_trans h2 (Nat.mul_le_mul_right wasmPageBytes h1)
  have hPagesU32 : max 2 ((ms.memory.size + wasmPageBytes - 1) / wasmPageBytes) < UInt32.size := by
    simp only [UInt32.size, wordModulus, wasmPageBytes] at hPagesBound ⊢; omega
  have hZeroUsed : (resetReportHeader (loadMemory base ms) desc).read32 (UInt32.ofNat desc.start) = 0 := by
    rw [hM1, hDescStart]
    simp [Wasm.Mem.read32, Wasm.Mem.write32, ResidentPanicReport.overflowOffset]
  have hZeroFlag : (resetReportHeader (loadMemory base ms) desc).read32
      (UInt32.ofNat (desc.start + ResidentPanicReport.overflowOffset)) = 0 := by
    rw [hM1, hDescStart]
    simp [Wasm.Mem.read32, Wasm.Mem.write32, ResidentPanicReport.overflowOffset]
  have hRep : readPanicReports (resetReportHeader (loadMemory base ms) desc) desc = .ok (#[], false) :=
    readPanicReports_empty (by rw [hM1Pages, ← hPagesEq]; exact hFits)
      (by simp [hDescLen, ResidentPanicReport.reportHeaderBytes]) hZeroUsed hZeroFlag
  have h1024 : (UInt32.ofNat 1024).toNat = 1024 := rfl
  have h1028 : (UInt32.ofNat (1024 + 4)).toNat = 1028 := rfl
  have hOutside : ∀ addr, addr < 1024 ∨ 66568 ≤ addr →
      (resetReportHeader (loadMemory base ms) desc).bytes addr = (loadMemory base ms).bytes addr := by
    intro addr hGe
    rw [hM1]
    simp only [Wasm.Mem.write32, hDescStart, ResidentPanicReport.overflowOffset, h1024, h1028]
    have hNe : addr ≠ 1024 ∧ addr ≠ 1025 ∧ addr ≠ 1026 ∧ addr ≠ 1027 ∧
        addr ≠ 1028 ∧ addr ≠ 1029 ∧ addr ≠ 1030 ∧ addr ≠ 1031 := by omega
    simp only [hNe.1, hNe.2.1, hNe.2.2.1, hNe.2.2.2.1,
      hNe.2.2.2.2.1, hNe.2.2.2.2.2.1, hNe.2.2.2.2.2.2.1, hNe.2.2.2.2.2.2.2, ↓reduceIte]
  refine ⟨by rw [hM1Pages, ← hPagesEq]; exact hFits, hM1Pages, by rw [hM1Pages]; exact hPagesBound,
    by rw [hM1Pages]; exact hSizeBound, by rw [hM1Pages]; exact hPagesU32, hRep, ?_, ?_⟩
  · intro addr hGe hLt
    rw [hOutside addr hGe]
    simp only [loadMemory, Array.getElem?_eq_getElem hLt]
    rw [getElem!_pos ms.memory addr hLt]
  · intro addr hGe hLe
    rw [hOutside addr (.inr hGe)]
    simp only [loadMemory, Array.getElem?_eq_none hLe]

theorem BinaryPureCompiled.frontierSetter {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {exp : Nat} {fn : Fir.Wasm.Function}
    (pc : BinaryPureCompiled art rows decoded exp fn) : FrontierSetter art.linked rows 0 where
  resolved := pc.setFrontier_export
  start := by
    simp only [Wasm.Module.initialStore, translated, FirTalos.globalDecls,
      Fir.Wasm.Module.cacheGlobalKinds, pc.inits_empty, Array.foldl_empty, Array.toList_empty,
      List.map_nil, List.nil_append, List.getElem?_map, Array.getElem?_toList, pc.global0_eq,
      Option.map_some, FirTalos.globalValue, pc.report_finish]
  narrow := by simp [translated, Wasm.Module.memIs64, pc.memory_eq]
  pages := by simp [Wasm.Module.initialStore, translated, pc.memory_eq, pc.data_empty, Wasm.Mem.empty]

/-- `binaryInitialStore_ready` for a compiled module without calls. -/
theorem binaryInitialStore_pure_ready {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {exp : Nat} {fn : Fir.Wasm.Function}
    (pc : BinaryPureCompiled art rows decoded exp fn)
    {h : Spec.Heap .bits32} {addrMap : AddrMap} {init : TargetInit}
    {blocks : ReleasedBlockIndex} (related : BinaryBlocks art blocks h init.state.mem addrMap) :
    FreeLists (binaryInitialStore (translated art.linked rows) [] init).mem init.state.mem.heapCursor blocks ∧
    AtFrontier (binaryInitialStore (translated art.linked rows) [] init) 0 init.state.mem.heapCursor :=
  binaryInitialStore_ready pc.decoded_ok pc.frontierSetter (by rw [pc.report_finish]; decide) related

/-- Memory, panic-report, frontier, and `BinaryBlocks` preservation for any
`BinaryPureCompiled` artifact and any related initial state. The released blocks are the same. -/
theorem binaryInitialStore_pure_blocks {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {exp : Nat} {fn : Fir.Wasm.Function}
    (pc : BinaryPureCompiled art rows decoded exp fn)
    {h : Spec.Heap .bits32} {addrMap : AddrMap} {init : TargetInit}
    {blocks : ReleasedBlockIndex} (hRel : BinaryBlocks art blocks h init.state.mem addrMap) :
    let tm := translated art.linked rows
    let st := binaryInitialStore tm [] init
    readPanicReports st.mem (reportDescriptor tm) = .ok (#[], false) ∧
    readFrontier tm st init.state.mem.heapCursor = init.state.mem.heapCursor ∧
    BinaryBlocks art blocks h (readMemoryState tm st init.state.mem.heapCursor) addrMap := by
  intro tm st
  have hFitsFloor : linkedReportFinish art.linked + floorBytes < wordModulus := by
    rw [pc.report_finish]; decide
  obtain ⟨hGe, hCurLt, hSizeLe, hAddrs, hFree, hCanon, hNum⟩ := hRel.2 hFitsFloor
  have hGeFin := hGe
  have hAddrsFin := hAddrs
  rw [pc.report_finish] at hGe hAddrs
  have hAlign : init.state.mem.heapCursor % 8 = 0 := hRel.1.1.frontier.cursorAligned
  have hCurLeSize : init.state.mem.heapCursor ≤ init.state.mem.memory.size :=
    hRel.1.1.frontier.cursorInBounds
  have hBaseMem : (tm.initialStore : Wasm.Store Unit).mem = Wasm.Mem.empty 2 := by
    simp [tm, Wasm.Module.initialStore, translated, pc.memory_eq, pc.data_empty]
  have hBasePages : (tm.initialStore : Wasm.Store Unit).mem.pages = 2 := by
    rw [hBaseMem]; rfl
  have hDescEq := reportDescriptor_eq_linked pc.decoded_ok
  have hDescTm : reportDescriptor tm = reportDescriptor decoded :=
    (binary_transport_step pc.decoded_ok).2.1.symm
  have hDescStart : (reportDescriptor tm).start = 1024 := by
    rw [hDescTm, hDescEq.1, pc.report_start]
  have hDescLen : (reportDescriptor tm).byteLength = 65544 := by
    simp [reportDescriptor, align8, ResidentPanicReport.reportHeaderBytes, floorReportBytes, target]
  have hInitG0 : (tm.initialStore : Wasm.Store Unit).globals.globals[0]? =
      some (.i32 (UInt32.ofNat 66568)) := by
    simp only [Wasm.Module.initialStore, tm, translated, FirTalos.globalDecls,
      Fir.Wasm.Module.cacheGlobalKinds, pc.inits_empty, Array.foldl_empty, Array.toList_empty,
      List.map_nil, List.nil_append, List.getElem?_map, Array.getElem?_toList, pc.global0_eq,
      Option.map_some, FirTalos.globalValue]
  obtain ⟨hFits, hPagesEq, hPagesBound, hSizeBound, hPagesU32, hRep, hBytesEq, hBytesBeyond⟩ :=
    resetReportHeader_facts (tm.initialStore : Wasm.Store Unit).mem init.state.mem (reportDescriptor tm)
      hBasePages hDescStart hDescLen hSizeLe
  -- Step 1: `syncInitialFrontier`
  let initMem1 := resetReportHeader (loadMemory (tm.initialStore : Wasm.Store Unit).mem init.state.mem)
    (reportDescriptor tm)
  let stMid : Wasm.Store Unit := { (tm.initialStore : Wasm.Store Unit) with mem := initMem1 }
  let stAfter : Wasm.Store Unit := { stMid with
    globals := { globals := stMid.globals.globals.set 0 (.i32 (UInt32.ofNat init.state.mem.heapCursor)) } }
  have hTmImp : tm.imports = [] := by simp [tm, translated, pc.imports_empty]
  have hTmFuncs : tm.funcs = rows := rfl
  have hStEq : st = stAfter :=
    binaryInitialStore_eq pc.imports_empty pc.frontierSetter hGeFin hCurLt hAlign hCurLeSize hSizeLe
  -- Step 2: `readPanicReports`
  have hStRep : readPanicReports st.mem (reportDescriptor tm) = .ok (#[], false) := by
    rw [hStEq]; exact hRep
  -- Step 3: `readFrontier`
  obtain ⟨idxF, wfF, hFindF, hWfF, hRowF⟩ := pc.frontier_export
  rw [adapted_frontierFunction] at hWfF
  cases hWfF
  have hStG0 : st.globals.globals[0]? = some (.i32 (UInt32.ofNat init.state.mem.heapCursor)) := by
    rw [hStEq]
    have hLen0 : 0 < (tm.initialStore : Wasm.Store Unit).globals.globals.length :=
      (List.getElem?_eq_some_iff.mp hInitG0).1
    simp [stAfter, stMid, hLen0]
  have hReadFront : readFrontier tm st init.state.mem.heapCursor = init.state.mem.heapCursor := by
    unfold readFrontier
    rw [hFindF]
    have hRunF : Wasm.run 16 tm idxF st [] {} =
        .Success [.i32 (UInt32.ofNat init.state.mem.heapCursor)] st := by
      unfold Wasm.run
      simp only [hTmImp, hTmFuncs, List.getElem?_nil, List.length_nil, Nat.sub_zero, hRowF,
        Wasm.Function.numParams, List.length_nil, List.drop_zero, List.take_zero, List.reverse_nil]
      rw [wasm_exec_frontier tm st _ hStG0]
      rfl
    dsimp only
    rw [hRunF]
    dsimp only
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by simpa [wordModulus] using hCurLt)]
  -- Step 4: `BinaryBlocks` for `readMemoryState tm st cursor`
  let outMem := readMemoryState tm st init.state.mem.heapCursor
  have hOutCursor : outMem.heapCursor = init.state.mem.heapCursor := hReadFront
  have hOutSize : outMem.memory.size = st.mem.pages * wasmPageBytes := by
    simp [outMem, readMemoryState, readLinearMemory]
  have hSizeGrow : init.state.mem.memory.size ≤ outMem.memory.size := by
    rw [hOutSize, hStEq]; exact hSizeBound
  have hOutSizeLe : outMem.memory.size ≤ wordModulus := by
    rw [hOutSize, hStEq]; exact hPagesBound
  have hByteFrame : ∀ off, off < 1024 ∨ 66568 ≤ off → off < init.state.mem.memory.size →
      outMem.memory.readByte off = init.state.mem.memory.readByte off := by
    intro off hOffGe hOffLt
    have hOffOut : off < outMem.memory.size := Nat.lt_of_lt_of_le hOffLt hSizeGrow
    have h1 : outMem.memory.readByte off = .ok (st.mem.bytes off) := by
      simp [outMem, readMemoryState, readLinearMemory, LinearMemory.readByte,
        show off < st.mem.pages * wasmPageBytes by rw [← hOutSize]; exact hOffOut]
    have h2 : init.state.mem.memory.readByte off = .ok (init.state.mem.memory[off]!) := by
      simp [LinearMemory.readByte, hOffLt]
    rw [h1, h2, hStEq, hBytesEq off hOffGe hOffLt]
  have hUnusedZero : ∀ addr, outMem.heapCursor ≤ addr → addr < outMem.memory.size →
      outMem.memory[addr]? = some 0 := by
    intro addr hLo hHi
    rw [hOutCursor] at hLo
    have hHiPages : addr < st.mem.pages * wasmPageBytes := by rw [← hOutSize]; exact hHi
    have hAt : outMem.memory[addr]? = some (st.mem.bytes addr) := by
      simp [outMem, readMemoryState, readLinearMemory, hHiPages]
    rw [hAt, hStEq]
    by_cases hIn : addr < init.state.mem.memory.size
    · rw [hBytesEq addr (.inr (Nat.le_trans hGe hLo)) hIn]
      have hZ := hRel.1.1.frontier.unusedZero addr hLo hIn
      rw [Array.getElem?_eq_getElem hIn] at hZ
      rw [getElem!_pos init.state.mem.memory addr hIn]
      exact hZ
    · rw [hBytesBeyond addr (Nat.le_trans hGe hLo) (Nat.le_of_not_lt hIn), hBaseMem]
      rfl
  have hOutHeapRel : HeapRel (ClosureTables.ofModule art.source) h outMem addrMap := by
    refine ⟨⟨by rw [hOutCursor]; exact hAlign,
        by rw [hOutCursor]; exact Nat.le_trans hCurLeSize hSizeGrow,
        hUnusedZero⟩,
      by rw [hOutCursor]; exact hRel.1.1.cursorPos,
      hRel.1.1.domainBound, ?_, ?_⟩
    · intro l c atCell live
      obtain ⟨w, hMap, hClass, hCell⟩ := hRel.1.1.live l c atCell live
      refine ⟨w, hMap, hClass, hCell.of_bytes_eq (.refl addrMap) (by rw [hOutCursor]) hSizeGrow ?_⟩
      intro hdr hRead off hLo hHi
      obtain ⟨hdr', hRead', hBound, _⟩ := hCell
      rw [hRead] at hRead'; cases hRead'
      exact hByteFrame off (.inr (Nat.le_trans (hAddrs l w hMap) hLo))
        (Nat.lt_of_lt_of_le hHi (Nat.le_trans hBound hCurLeSize))
    · intro l₁ l₂ c₁ c₂ w₁ w₂ r₁ r₂ ne at₁ live₁ at₂ live₂ map₁ map₂ read₁ read₂
      have hBack : ∀ {l c w r}, h[l]? = some c → c.live = true → addrMap l = some w →
          outMem.readLiveHeader w = .ok r → init.state.mem.readLiveHeader w = .ok r := by
        intro l c w r hAt hLive hMap hReadOut
        obtain ⟨w', hMap', _, r', hReadIn, hBoundIn, _⟩ := hRel.1.1.live l c hAt hLive
        rw [hMap] at hMap'; cases hMap'
        have hMin := (MemoryState.PrefixExtension.readLiveHeader_facts init.state.mem w r' hReadIn).2.2.2.1
        have hSame := readLiveHeader_of_bytes_eq hSizeGrow hReadIn (fun off lo hi =>
          hByteFrame off (.inr (Nat.le_trans (hAddrs l w hMap) lo))
            (Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hBoundIn hCurLeSize)))
        rw [hReadOut] at hSame; cases hSame
        exact hReadIn
      exact hRel.1.1.disjoint l₁ l₂ c₁ c₂ w₁ w₂ r₁ r₂ ne at₁ live₁ at₂ live₂ map₁ map₂
        (hBack at₁ live₁ map₁ read₁) (hBack at₂ live₂ map₂ read₂)
  refine ⟨hStRep, hReadFront, ⟨hOutHeapRel, hRel.1.2⟩, fun _ => ?_⟩
  refine ⟨by rw [hOutCursor]; exact hGeFin, by rw [hOutCursor]; exact hCurLt, hOutSizeLe, hAddrsFin,
    hFree.frame hRel.1.1 (linkedReportFinish_ge_heapBase _) hGeFin hAddrsFin hOutCursor hSizeGrow (fun off place => ?_),
    ⟨Nat.zero_le _, fun l c a hdr atCell live map read => ?_⟩, hNum.of_kept hRel.1.1 fun l c a r atCell live map readIn => ?_⟩
  · rw [pc.report_finish] at place
    exact hByteFrame off place
  · obtain ⟨w, map', _, r, readIn, bound, _⟩ := hRel.1.1.live l c atCell live
    cases map.symm.trans map'
    have least := (MemoryState.PrefixExtension.readLiveHeader_facts init.state.mem a r readIn).2.2.2.1
    have frame : ∀ off, a.value ≤ off → off < a.value + headerBytes →
        outMem.memory.readByte off = init.state.mem.memory.readByte off := fun off lo hi =>
      hByteFrame off (.inr (Nat.le_trans (hAddrs l a map) lo))
        (Nat.lt_of_lt_of_le (by omega) (Nat.le_trans bound hCurLeSize))
    cases (readLiveHeader_of_bytes_eq hSizeGrow readIn fun off lo hi =>
      hByteFrame off (.inr (Nat.le_trans (hAddrs l a map) lo))
        (Nat.lt_of_lt_of_le (by omega) (Nat.le_trans bound hCurLeSize))).symm.trans read
    obtain ⟨_, words, zero⟩ := hCanon.header l c a _ atCell live map readIn
    exact ⟨Nat.zero_le _, exactWords_of_bytes_eq words frame, zero⟩
  · obtain ⟨_, again, bound, _⟩ := hRel.1.1.at_live atCell live map
    cases readIn.symm.trans again
    have least := (MemoryState.PrefixExtension.readLiveHeader_facts init.state.mem a r readIn).2.2.2.1
    exact readLiveHeader_of_bytes_eq hSizeGrow readIn fun off lo hi =>
      hByteFrame off (.inr (Nat.le_trans (hAddrs l a map) lo))
        (Nat.lt_of_lt_of_le (by omega) (Nat.le_trans bound hCurLeSize))

/-- `binaryInitialStore_pure_blocks` for the heap relation of the binary model. -/
theorem binaryInitialStore_pure_facts {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {exp : Nat} {fn : Fir.Wasm.Function}
    (pc : BinaryPureCompiled art rows decoded exp fn)
    {h : Spec.Heap .bits32} {addrMap : AddrMap} {init : TargetInit}
    (hRel : binaryHeapRel art h init.state.mem addrMap) :
    let tm := translated art.linked rows
    let st := binaryInitialStore tm [] init
    readPanicReports st.mem (reportDescriptor tm) = .ok (#[], false) ∧
    readFrontier tm st init.state.mem.heapCursor = init.state.mem.heapCursor ∧
    binaryHeapRel art h (readMemoryState tm st init.state.mem.heapCursor) addrMap := by
  obtain ⟨blocks, related⟩ := hRel
  obtain ⟨reports, frontier, kept⟩ := binaryInitialStore_pure_blocks pc related
  exact ⟨reports, frontier, blocks, kept⟩

/-! ## 7. Pure-run behavior bridge into `binaryModel.Behaves` -/

/-- A result stays related when it returns no caches: its runtime then has no globals. -/
theorem resultRel_uncached {m : Spec.Module} {src : Spec.ExternalOracle .bits32} {H : HeapRelation}
    {mem : MemoryState} {caches : List (Lean.Name × ConcreteValue)} {c : ConcreteValue} {host : List Word32}
    {s : SourceResult} (rel : ResultRel m src H ⟨⟨⟨mem, caches⟩, c⟩, host⟩ s) :
    ResultRel m src H ⟨⟨⟨mem, []⟩, c⟩, host⟩ s := by
  obtain ⟨rt, v, base, am, state, val, world, trace, owned, _, same, held⟩ := rel
  exact ⟨{ rt with globals := [] }, v, base, am,
    ⟨state.heap, ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, state.host⟩, val, world, trace,
    ⟨owned.aligned, { owned.heap with global := fun _ mem => absurd mem List.not_mem_nil }⟩,
    fun _ mem => absurd mem List.not_mem_nil, same, held⟩

/-- If executing the entry function on `translated art.linked rows` succeeds
with `[physicalOfLane c.toLaneValue]` without modifying `store`, then
`binaryModel.Behaves` terminates uniquely with `c` and the module without slots returns no
caches. The memory and the caches of the caller stay related. -/
theorem binaryModel_behaves_of_pure_run {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {exp : Nat} {fn : Fir.Wasm.Function}
    (pc : BinaryPureCompiled art rows decoded exp fn)
    {rt : Spec.Runtime .bits32} {base : List Spec.Location}
    {addrMap : AddrMap} {init : TargetInit} {fuel : Nat} {c : ConcreteValue}
    (hState : StateRel (binaryModel.HeapRel art) addrMap rt init.state base init.hostAddrs)
    (hWorld : init.world = rt.world)
    (hRun : Wasm.run fuel (translated art.linked rows) exp
        (binaryInitialStore (translated art.linked rows) [] init) (binaryEntryArgs init) {} =
        .Success [physicalOfLane c.toLaneValue]
          (binaryInitialStore (translated art.linked rows) [] init))
    (hLane : returnedLane (physicalOfLane c.toLaneValue) = some c) :
    ∃ outMem : MemoryState,
      StateRel (binaryModel.HeapRel art) addrMap rt ⟨outMem, init.state.caches⟩ base init.hostAddrs ∧
      ∀ tgt out, binaryModel.Behaves tgt art exp init out ↔
        out = .terminates #[] rt.world ⟨⟨⟨outMem, []⟩, c⟩, init.hostAddrs⟩ := by
  let tm := translated art.linked rows
  let st := binaryInitialStore tm [] init
  obtain ⟨hRep, _, hOutHeap⟩ := binaryInitialStore_pure_facts pc hState.heap
  let outMem := readMemoryState tm st init.state.mem.heapCursor
  have hModRuns : moduleRuns tm [] exp init
      (.terminates #[] init.world ⟨⟨outMem, []⟩, c⟩) :=
    moduleRuns_of_run_success (translated_emitted pc.decoded_ok) hRun hRep hLane
  refine ⟨outMem, ⟨hOutHeap, hState.caches, hState.host⟩, fun tgt out => ?_⟩
  rw [binaryModel_behaves_eq_translated pc.decoded_ok, pc.slots_empty]
  constructor
  · rintro ⟨raw, hRaw, rfl⟩
    have hEq := moduleRuns_deterministic hRaw hModRuns
    subst hEq
    simp [keepHost, hWorld]
  · rintro rfl
    exact ⟨_, hModRuns, by simp [keepHost, hWorld]⟩

end FirTalos.Binary.BinaryPureBridge

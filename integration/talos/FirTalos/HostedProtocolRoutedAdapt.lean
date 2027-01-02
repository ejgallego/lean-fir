module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedProtocolColdFits
public import FirTalos.TailCallRefinementStatic
import all Fir.Wasm.Emit.TailCall
import all Fir.Wasm.Validate
import all FirTalos.HostedBackend
import all FirTalos.HostedProtocolCold
import all FirTalos.HostedEntry
import all FirTalos.TailCallRefinementSim
import all FirTalos.HostedGeneralFrameRelV2

/-!
# Unconditional routed adaptation (`hAdaptN`) across self-tail rewrites

Derives `hAdaptN` (`∀ m n, Fir.Wasm.lower mod.program = .ok m → route m entries = .ok n →
∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid`) for EVERY checked
`CompiledArtifact FirTalos.hostedBackend`, including modules with direct self-tail rewrites,
by inverting Talos's `Wasm.Module.validate` backwards across `TailCall.eliminateDirectSelfCalls`.

1. **Module-level transfer (`ModuleSameSig` + `validate_of_sameSig`):**
   `adapt_routed_of_targetValidate` already proves `validateModule n = .ok ()` and
   `n.functions.toList.mapM (FirTalos.function n) = .ok preRows`. Since
   `adapt_eliminateDirectSelfCalls_of_layout` proves `post = { targetN with funcs := post.funcs }`
   with identical `funcSig?` and `funcTypeIdx?`, every non-`funcs` check in `targetN.validate`
   is identical to `post.validate = .ok ()`.
2. **Branch-depth check (`checkBranchDepth_of_function`):**
   Every `FirTalos.function` output satisfies `Wasm.Program.checkBranchDepth 0 gf.body = .ok ()`.
3. **Instruction-immediate check (`checkInstrImmediates_of_rewrite`):**
   Every instruction in `fPre.body.allInstrs` is either already in `fPost.body.allInstrs`
   (already checked by `post.validate`), a structural container (`.block`/`.loop`/`.iff`),
   or one of `{.call selfIdx, .localSet rIdx, .localGet rIdx, .ret, .unreachable}`, all of
   which pass `checkInstrImmediates` directly.
4. **Round-trip self-tail local-kind agreement (`roundTripMatch_of_lowered`):**
   Any `[.call (.declaration fn.name), .localSet result, .localGet returned, .ret]` tail in a
   lowered `.code` function comes from `.let d (.return returned)` with `d.value = .fap fn.name args`,
   so `refineNamedCallLocalKinds` (`effectiveLetValueKind`) sets `result`'s local kind to
   `effectiveDeclarationResultKind? decl = fn.results[0]`.
5. **Stack-type backward inversion (`checkTypes_invert_rewrite` + `checkFuncStraight_of_rewrite`):**
   Inverts `Wasm.Program.checkTypes` across `TailCall.rewriteInstructions` in lockstep on
   `(stack, unreachable)` (`StateEq`), and closes the loop exit using
   `functionBodyFallsThrough_of_checked` + stack-height agreement (`checkTypes_height_of_checkInstructions`).
6. **Public theorems:**
   - `adapt_routed_of_compiled`: proves `hAdaptN` for every checked `CompiledArtifact`.
   - `compiled_meetsContract_of_closedLazy_cold_full`: plugs `adapt_routed_of_compiled` into
     `compiled_meetsContract_of_closedLazy_cold_closed`, yielding `MeetsContract` with ZERO
     `coldSimulation`, ZERO `coldFits`, and ZERO `hAdaptN` across BOTH `Hosting` modes.
-/

@[expose] public section

set_option autoImplicit false

open Fir.Wasm.Emit.TailCall (zeroValue)

private theorem tcZeroValue_eq (k : Fir.Wasm.AbiKind) :
    tcZeroValue k = match k with
      | .uint64 => [.i64Const .uint64 0]
      | .float32 => [.i32Const .uint32 0, .f32ReinterpretI32 .float32]
      | .float => [.f64Const 0]
      | _ => [.i32Const k 0] := by
  cases k <;> rfl

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm hiding sameFVar
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.TailCall
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement

open private bind_success from FirTalos.HostedEntry
open private lower_functions_of_success filterMapM_source_of_mem findDecl_of_nameUnique_mem
  from FirTalos.HostedBackend
open private declarationNames_nodup from Fir.Wasm.Validate
open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)
open private freshLoopLabel_not_contains functionBodyFallsThrough_of_checked
  from Fir.Wasm.Emit.TailCall
open Fir.Wasm.Emit.TailCall (boundLabels)
open Fir.Wasm.Emit.TailCall (containsLabel)
open Fir.Wasm.Emit.TailCall (parameterAssignments localInitializations localsNeedingInitialization
  containsFVar)
open Fir.Wasm.Emit.TailCall (sameFVar)
open Fir.Wasm.Emit.TailCall (functionBodyFallsThrough freshLoopLabel rewriteInstructions
  rewriteInstruction containsDirectSelfTailCall instructionContainsDirectSelfTailCall)
open Fir.Wasm.Emit.TailCall (restartInstructions)
open private runtimeImport_sig_of_validateModule from FirTalos.TailCallRefinementSim
open private sizeOf_alt_lt_cases compileM_bind_ok compileM_lift_bind_ok
  from FirTalos.HostedProtocolCold
open private subCode_codeBinders_subset subCode_collectEffectiveUpdates
  findLocalKind?_append_of_avoids
  findLocalKind?_reverse_of_nodup addDeclarationParams_names_subset
  from FirTalos.HostedGeneralFrameRelV2

/-! ## 1. Loop Helpers and `ModuleSameSig` Congruence for `Wasm.Module.validate` -/

private theorem forIn_list_nil {α σ : Type} (init : σ)
    (f : α → σ → Except String (ForInStep σ)) :
    forIn (m := Except String) ([] : List α) init f = pure init := rfl

private theorem forIn_list_cons {α σ : Type} (a : α) (rest : List α) (init : σ)
    (f : α → σ → Except String (ForInStep σ)) :
    forIn (m := Except String) (a :: rest) init f =
      (do match ← f a init with
        | .done s => pure s
        | .yield s => forIn (m := Except String) rest s f) := by
  simp only [forIn, List.forIn'_cons]
  rfl

private theorem forIn_list_congr {α σ : Type} (xs : List α) (init : σ)
    (f g : α → σ → Except String (ForInStep σ))
    (hEq : ∀ x ∈ xs, ∀ s, f x s = g x s) :
    forIn (m := Except String) xs init f = forIn (m := Except String) xs init g := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
      rw [forIn_list_cons, forIn_list_cons, hEq a List.mem_cons_self init]
      cases g a init with
      | error _ => rfl
      | ok step =>
          cases step with
          | done _ => rfl
          | yield s => exact ih s (fun x hx => hEq x (List.mem_cons_of_mem _ hx))

private theorem forIn_list_congr_eq {α σ : Type} {xs : List α} {init : σ} {r : Except String σ}
    {f g : α → σ → Except String (ForInStep σ)}
    (hEq : ∀ x ∈ xs, ∀ s, f x s = g x s) (hg : forIn (m := Except String) xs init g = r) :
    forIn (m := Except String) xs init f = r := by
  rw [forIn_list_congr xs init f g hEq]; exact hg

private theorem forIn_list_except_ok_iff {α : Type} (xs : List α)
    (act : α → Except String Unit) :
    (forIn (m := Except String) xs PUnit.unit (fun x _ => do act x; pure (.yield PUnit.unit))) =
      .ok PUnit.unit ↔ ∀ x ∈ xs, act x = .ok () := by
  induction xs with
  | nil =>
      constructor
      · intro _ _ h; cases h
      · intro _; rfl
  | cons a rest ih =>
      rw [forIn_list_cons]
      cases hA : act a with
      | error e =>
          simp only [hA, bind, Except.bind, List.mem_cons, forall_eq_or_imp, reduceCtorEq, false_iff,
            not_and]
          intro h; cases h
      | ok u =>
          cases u
          simp only [hA, bind, Except.bind, pure, Except.pure, List.mem_cons, forall_eq_or_imp,
            true_and]
          exact ih

private theorem forIn_list_yield_ok_iff {α : Type} (xs : List α)
    (body : α → Unit → Except String (ForInStep Unit))
    (hNoDone : ∀ x ∈ xs, body x () ≠ .ok (.done ())) :
    forIn (m := Except String) xs () body = .ok () ↔
      ∀ x ∈ xs, body x () = .ok (.yield ()) := by
  induction xs with
  | nil =>
      constructor
      · intro _ _ h; cases h
      · intro _; rfl
  | cons a rest ih =>
      rw [forIn_list_cons]
      cases hA : body a () with
      | error e =>
          simp only [hA, bind, Except.bind, List.mem_cons, forall_eq_or_imp, reduceCtorEq, false_iff,
            not_and]
          intro h; cases h
      | ok step =>
          cases step with
          | done u =>
              cases u
              exact False.elim (hNoDone a List.mem_cons_self hA)
          | yield u =>
              cases u
              simp only [hA, bind, Except.bind, List.mem_cons, forall_eq_or_imp,
                true_and]
              exact ih (fun x hx => hNoDone x (List.mem_cons_of_mem _ hx))

/-- Two Talos modules differing only in their function bodies (with identical
imported and defined function signatures and type indices). -/
private structure ModuleSameSig (m1 m2 : Wasm.Module) : Prop where
  patch : m2 = { m1 with funcs := m2.funcs }
  sigEq : ∀ i, m1.funcSig? i = m2.funcSig? i
  typeIdxEq : ∀ i, m1.funcTypeIdx? i = m2.funcTypeIdx? i

namespace ModuleSameSig

private theorem memory_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) : m1.memory = m2.memory := by
  rw [h.patch]
private theorem extraMemories_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) :
    m1.extraMemories = m2.extraMemories := by rw [h.patch]
private theorem tables_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) : m1.tables = m2.tables := by
  rw [h.patch]
private theorem importedTables_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) :
    m1.importedTables = m2.importedTables := by rw [h.patch]
private theorem globals_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) : m1.globals = m2.globals := by
  rw [h.patch]
private theorem types_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) : m1.types = m2.types := by
  rw [h.patch]
private theorem gcTypes_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) : m1.gcTypes = m2.gcTypes := by
  rw [h.patch]
private theorem imports_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) : m1.imports = m2.imports := by
  rw [h.patch]
private theorem elements_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) : m1.elements = m2.elements := by
  rw [h.patch]
private theorem tags_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) : m1.tags = m2.tags := by
  rw [h.patch]
private theorem exports_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) : m1.exports = m2.exports := by
  rw [h.patch]
private theorem globalExports_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) :
    m1.globalExports = m2.globalExports := by rw [h.patch]
private theorem tableExports_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) :
    m1.tableExports = m2.tableExports := by rw [h.patch]
private theorem memoryExports_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) :
    m1.memoryExports = m2.memoryExports := by rw [h.patch]
private theorem tagExports_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) :
    m1.tagExports = m2.tagExports := by rw [h.patch]
private theorem startFunc_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) :
    m1.startFunc = m2.startFunc := by rw [h.patch]
private theorem dataWithoutMemory_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) :
    m1.dataWithoutMemory = m2.dataWithoutMemory := by rw [h.patch]
private theorem dataSegmentCount_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) :
    m1.dataSegmentCount = m2.dataSegmentCount := by
  unfold Wasm.Module.dataSegmentCount; rw [h.memory_eq]
private theorem elementSegmentCount_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) :
    m1.elementSegmentCount = m2.elementSegmentCount := by
  unfold Wasm.Module.elementSegmentCount; rw [h.elements_eq]
private theorem memoryDecl?_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (idx : Nat) :
    m1.memoryDecl? idx = m2.memoryDecl? idx := by
  unfold Wasm.Module.memoryDecl?
  rw [h.memory_eq, h.extraMemories_eq]
private theorem tableDecl?_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (idx : Nat) :
    m1.tableDecl? idx = m2.tableDecl? idx := by
  unfold Wasm.Module.tableDecl?
  rw [h.tables_eq]
private theorem functionRefDeclared_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (idx : Nat) :
    m1.functionRefDeclared idx = m2.functionRefDeclared idx := by
  unfold Wasm.Module.functionRefDeclared
  rw [h.elements_eq, h.globals_eq, h.exports_eq]
private theorem gcComposite?_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (t : Nat) :
    m1.gcComposite? t = m2.gcComposite? t := by
  unfold Wasm.Module.gcComposite?
  rw [h.gcTypes_eq]
private theorem structFields?_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (t : Nat) :
    m1.structFields? t = m2.structFields? t := by
  unfold Wasm.Module.structFields?
  rw [h.gcComposite?_eq]
private theorem structField?_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (t fld : Nat) :
    m1.structField? t fld = m2.structField? t fld := by
  unfold Wasm.Module.structField?
  rw [h.structFields?_eq]
private theorem arrayElem?_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (t : Nat) :
    m1.arrayElem? t = m2.arrayElem? t := by
  unfold Wasm.Module.arrayElem?
  rw [h.gcComposite?_eq]
private theorem gcRecGroup_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (t : Nat) :
    m1.gcRecGroup t = m2.gcRecGroup t := by
  unfold Wasm.Module.gcRecGroup
  rw [h.gcTypes_eq]
private theorem gcTypeEquiv_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (a b : Nat) :
    m1.gcTypeEquiv a b = m2.gcTypeEquiv a b := by
  unfold Wasm.Module.gcTypeEquiv
  have go : ∀ (fuel x y : Nat),
      Wasm.Module.gcTypeEquiv.go m1 fuel x y = Wasm.Module.gcTypeEquiv.go m2 fuel x y := by
    intro fuel
    induction fuel with
    | zero =>
        intro x y
        unfold Wasm.Module.gcTypeEquiv.go
        simp only [h.gcRecGroup_eq, h.gcTypes_eq]
    | succ f ih =>
        intro x y
        unfold Wasm.Module.gcTypeEquiv.go
        simp only [h.gcRecGroup_eq, h.gcTypes_eq, ih]
  rw [h.gcTypes_eq]
  exact go m2.gcTypes.length a b
private theorem gcTypeSubtype_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (a b : Nat) :
    m1.gcTypeSubtype a b = m2.gcTypeSubtype a b := by
  unfold Wasm.Module.gcTypeSubtype
  have go : ∀ (fuel x : Nat),
      Wasm.Module.gcTypeSubtype.go m1 b fuel x = Wasm.Module.gcTypeSubtype.go m2 b fuel x := by
    intro fuel
    induction fuel with
    | zero =>
        intro x
        unfold Wasm.Module.gcTypeSubtype.go
        simp only [h.gcTypeEquiv_eq]
    | succ f ih =>
        intro x
        unfold Wasm.Module.gcTypeSubtype.go
        simp only [h.gcTypeEquiv_eq, h.gcTypes_eq, ih]
  rw [h.gcTypes_eq]
  exact go m2.gcTypes.length a
private theorem resolveHeapType_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (ht : Wasm.GcHeapType) : m1.resolveHeapType ht = m2.resolveHeapType ht := by
  unfold Wasm.Module.resolveHeapType
  cases ht <;> simp [h.gcTypes_eq]
private theorem concreteIsFunc_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (index : Nat) :
    m1.concreteIsFunc index = m2.concreteIsFunc index := by
  unfold Wasm.Module.concreteIsFunc
  rw [h.gcComposite?_eq, h.types_eq]
private theorem vtCompat_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (a b : Wasm.ValueType) : m1.vtCompat a b = m2.vtCompat a b := by
  have hSub : ∀ x y, m1.heapSubtype x y = m2.heapSubtype x y := by
    intro x y
    unfold Wasm.Module.heapSubtype
    rw [h.resolveHeapType_eq, h.resolveHeapType_eq]
    simp only [h.gcComposite?_eq, h.gcTypeSubtype_eq, h.concreteIsFunc_eq]
  unfold Wasm.Module.vtCompat
  cases a <;> cases b <;> simp [hSub]
private theorem concreteFuncHeap_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (heap : Wasm.GcHeapType) : m1.concreteFuncHeap heap = m2.concreteFuncHeap heap := by
  unfold Wasm.Module.concreteFuncHeap
  simp only [h.resolveHeapType_eq, h.concreteIsFunc_eq]
private theorem storedRefCompat_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (a b : Wasm.ValueType) : m1.storedRefCompat a b = m2.storedRefCompat a b := by
  unfold Wasm.Module.storedRefCompat Wasm.Module.typesOnlyFunc
  simp only [h.vtCompat_eq, h.resolveHeapType_eq, h.gcComposite?_eq, h.types_eq,
    h.concreteFuncHeap_eq]
private theorem checkValueTypeRef_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (t : Wasm.ValueType) : m1.checkValueTypeRef t = m2.checkValueTypeRef t := by
  unfold Wasm.Module.checkValueTypeRef Wasm.Module.typeIndexKnown
  rw [h.types_eq, h.gcTypes_eq]
private theorem checkValueTypeRefs_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (ts : List Wasm.ValueType) : m1.checkValueTypeRefs ts = m2.checkValueTypeRefs ts := by
  unfold Wasm.Module.checkValueTypeRefs
  simp only [h.checkValueTypeRef_eq]
private theorem recGroupEnd_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2) (index : Nat) :
    m1.recGroupEnd index = m2.recGroupEnd index := by
  unfold Wasm.Module.recGroupEnd
  rw [h.gcTypes_eq]
private theorem checkDefaultInit_eq {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (i : Wasm.Instruction) : i.checkDefaultInit m1 = i.checkDefaultInit m2 := by
  unfold Wasm.Instruction.checkDefaultInit
  simp only [h.structFields?_eq, h.arrayElem?_eq, h.gcTypes_eq]

end ModuleSameSig

/-- Exact per-instruction immediate check body of Step 2 of `Wasm.Module.validate`. -/
private def checkInstrImmediates (m : Wasm.Module) (localCount : Nat)
    (i : Wasm.Instruction) : Except String Unit := do
  let nTypes := m.gcTypes.length
  for t in i.gcTypeRefs do
    if t ≥ nTypes then throw "unknown type"
  m.checkValueTypeRefs i.valueTypeRefs
  i.checkBulkMemoryRefs m
  i.checkTableSegmentRefs m
  i.checkGlobalRefs m
  i.checkLocalRefs localCount
  i.checkFunctionRefs m
  i.checkIndirectCallTable m
  i.checkElementTypes m
  i.checkSimdImmediates
  i.checkSelectAnnotation
  match i with
  | .gc (.structSet t fld) =>
    match m.structField? t fld with
    | some ft => if !ft.isMut then throw "immutable field"
    | none => throw "unknown type"
  | .gc (.arraySet t) | .gc (.arrayFill t) | .gc (.arrayInitElem t _) =>
    match m.arrayElem? t with
    | some ft => if !ft.isMut then throw "immutable array"
    | none => throw "unknown type"
  | .gc (.arrayInitData t _) =>
    match m.arrayElem? t with
    | none => throw "unknown type"
    | some ft =>
      if !ft.isMut then throw "immutable array"
      match ft.storage with
      | .packed _ => pure ()
      | .val .i32 | .val .i64 | .val .f32 | .val .f64 | .val .v128 => pure ()
      | _ => throw "array type is not numeric or vector"
  | .gc (.arrayCopy destinationType sourceType) =>
    let destination ← match m.arrayElem? destinationType with
      | some fieldType => pure fieldType
      | none => throw "unknown type"
    let source ← match m.arrayElem? sourceType with
      | some fieldType => pure fieldType
      | none => throw "unknown type"
    if !destination.isMut then throw "immutable array"
    if destination.storage != source.storage then
      throw "array types do not match"
  | _ => pure ()

private theorem checkInstrImmediates_sameSig {m1 m2 : Wasm.Module}
    (h : ModuleSameSig m1 m2) (localCount : Nat) (i : Wasm.Instruction) :
    checkInstrImmediates m1 localCount i = checkInstrImmediates m2 localCount i := by
  have hBulk : i.checkBulkMemoryRefs m1 = i.checkBulkMemoryRefs m2 := by
    unfold Wasm.Instruction.checkBulkMemoryRefs
    cases i <;> simp [h.memoryDecl?_eq, h.dataSegmentCount_eq]
  have hTab : i.checkTableSegmentRefs m1 = i.checkTableSegmentRefs m2 := by
    unfold Wasm.Instruction.checkTableSegmentRefs
    cases i <;> simp [h.tableDecl?_eq, h.elementSegmentCount_eq]
  have hGlob : i.checkGlobalRefs m1 = i.checkGlobalRefs m2 := by
    unfold Wasm.Instruction.checkGlobalRefs
    cases i <;> simp [h.globals_eq]
  have hFn : i.checkFunctionRefs m1 = i.checkFunctionRefs m2 := by
    unfold Wasm.Instruction.checkFunctionRefs
    cases i <;> simp [h.sigEq, h.functionRefDeclared_eq, h.tableDecl?_eq, h.types_eq]
  have hCall : i.checkIndirectCallTable m1 = i.checkIndirectCallTable m2 := by
    unfold Wasm.Instruction.checkIndirectCallTable
    simp only [h.tableDecl?_eq, h.storedRefCompat_eq]
  have hElem : i.checkElementTypes m1 = i.checkElementTypes m2 := by
    unfold Wasm.Instruction.checkElementTypes
    simp only [h.tableDecl?_eq, h.storedRefCompat_eq, h.elements_eq, h.arrayElem?_eq]
  unfold checkInstrImmediates
  have hLen : m1.gcTypes.length = m2.gcTypes.length := congrArg List.length h.gcTypes_eq
  simp only [hLen, hBulk, hTab, hGlob, hFn, hCall, hElem, h.checkValueTypeRefs_eq]
  cases i <;> simp [h.structField?_eq, h.arrayElem?_eq]

private theorem vtCompat_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (a b : Wasm.ValueType) : m1.vtCompat a b = m2.vtCompat a b := h.vtCompat_eq a b

private theorem checkedCompat_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (a : Wasm.CheckedType) (b : Wasm.ValueType) :
    Wasm.checkedCompat m1 a b = Wasm.checkedCompat m2 a b := by
  cases a <;> simp [Wasm.checkedCompat, vtCompat_sameSig h]

private theorem resultTypesCompat_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (a b : List Wasm.ValueType) :
    Wasm.resultTypesCompat m1 a b = Wasm.resultTypesCompat m2 a b := by
  unfold Wasm.resultTypesCompat
  congr 1
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys => simp [vtCompat_sameSig h]

private theorem popExpected_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (s : Wasm.CheckState) (t : Wasm.ValueType) :
    s.popExpected m1 t = s.popExpected m2 t := by
  unfold Wasm.CheckState.popExpected
  cases s.stack <;> simp [checkedCompat_sameSig h]

private theorem applySig_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (s : Wasm.CheckState) (sig : List Wasm.ValueType × List Wasm.ValueType) :
    s.applySig m1 sig = s.applySig m2 sig := by
  unfold Wasm.CheckState.applySig
  dsimp only
  have hLoop :
      forIn (m := Except String) sig.1 s (fun t c => do
        let c' ← c.popExpected m1 t; pure (.yield c')) =
      forIn (m := Except String) sig.1 s (fun t c => do
        let c' ← c.popExpected m2 t; pure (.yield c')) :=
    forIn_list_congr sig.1 s _ _ (fun t _ c => by simp only [popExpected_sameSig h])
  rw [hLoop]

private theorem branchTo_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (s : Wasm.CheckState) (ls : List Wasm.LabelType) (d : Nat) :
    s.branchTo m1 ls d = s.branchTo m2 ls d := by
  unfold Wasm.CheckState.branchTo
  cases ls[d]? with
  | none => rfl
  | some p =>
      dsimp only
      cases p.2 with
      | none => rfl
      | some ts => simp only [applySig_sameSig h]

private theorem requireTypes_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (s : Wasm.CheckState) (ts : List Wasm.ValueType) :
    s.requireTypes m1 ts = s.requireTypes m2 ts := by
  unfold Wasm.CheckState.requireTypes
  cases s.requireArity ts.length with
  | error _ => rfl
  | ok actual =>
      dsimp only [bind, Except.bind]
      congr 1
      exact forIn_list_congr (actual.zip ts.reverse) PUnit.unit _ _
        (fun p _ _ => by simp only [checkedCompat_sameSig h])

private theorem enterBlock_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (s : Wasm.CheckState) (pA rA : Nat) (pT rT : List Wasm.ValueType) :
    s.enterBlock m1 pA rA pT rT = s.enterBlock m2 pA rA pT rT := by
  unfold Wasm.CheckState.enterBlock
  simp only [applySig_sameSig h]

private theorem exitBlock_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (s outer : Wasm.CheckState) (rA : Nat) (rT : Option (List Wasm.ValueType))
    (body : Wasm.CheckState) :
    s.exitBlock m1 outer rA rT body = s.exitBlock m2 outer rA rT body := by
  unfold Wasm.CheckState.exitBlock
  simp only [requireTypes_sameSig h]

private theorem heapTop_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (heap : Wasm.GcHeapType) : m1.heapTop heap = m2.heapTop heap := by
  unfold Wasm.Module.heapTop
  simp only [h.resolveHeapType_eq, h.concreteIsFunc_eq]

private theorem castOperandMatches_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (operand : Wasm.CheckedType) (heap : Wasm.GcHeapType) :
    m1.castOperandMatches operand heap = m2.castOperandMatches operand heap := by
  unfold Wasm.Module.castOperandMatches
  simp only [heapTop_sameSig h]

private theorem checkBrOnCast_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (s : Wasm.CheckState) (ls : List Wasm.LabelType) (depth : Nat) (nullable : Bool)
    (heap : Wasm.GcHeapType) (source : Option Wasm.ValueType) (fail : Bool) :
    m1.checkBrOnCast s ls depth nullable heap source fail =
      m2.checkBrOnCast s ls depth nullable heap source fail := by
  unfold Wasm.Module.checkBrOnCast
  simp only [vtCompat_sameSig h, popExpected_sameSig h, castOperandMatches_sameSig h,
    heapTop_sameSig h, applySig_sameSig h]

private theorem straightSig_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (locals : List Wasm.ValueType) (i : Wasm.Instruction) :
    i.straightSig m1 locals = i.straightSig m2 locals := by
  cases i <;> simp [Wasm.Instruction.straightSig, Wasm.Module.refFuncType?, h.memory_eq, h.memoryDecl?_eq, h.tableDecl?_eq,
    h.globals_eq, h.types_eq, h.sigEq, h.typeIdxEq, h.structField?_eq, h.structFields?_eq,
    h.arrayElem?_eq]

private theorem checkTypes_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (locals results : List Wasm.ValueType) (ls : List Wasm.LabelType)
    (prog : Wasm.Program) (s : Wasm.CheckState) :
    Wasm.Program.checkTypes m1 locals results ls prog s =
    Wasm.Program.checkTypes m2 locals results ls prog s := by
  match prog with
  | [] => rw [Wasm.Program.checkTypes.eq_def, Wasm.Program.checkTypes.eq_def]
  | instr :: rest =>
      rw [Wasm.Program.checkTypes.eq_def, Wasm.Program.checkTypes.eq_def]
      dsimp only
      have hRest : ∀ s', Wasm.Program.checkTypes m1 locals results ls rest s' =
          Wasm.Program.checkTypes m2 locals results ls rest s' :=
        fun s' => checkTypes_sameSig h locals results ls rest s'
      cases instr with
      | block pA rA body pT rT =>
          have hSub : ∀ labels inner,
              Wasm.Program.checkTypes m1 locals results labels body inner =
              Wasm.Program.checkTypes m2 locals results labels body inner :=
            fun labels inner => checkTypes_sameSig h locals results labels body inner
          simp only [enterBlock_sameSig h, hSub, exitBlock_sameSig h, hRest]
      | loop pA rA body pT rT =>
          have hSub : ∀ labels inner,
              Wasm.Program.checkTypes m1 locals results labels body inner =
              Wasm.Program.checkTypes m2 locals results labels body inner :=
            fun labels inner => checkTypes_sameSig h locals results labels body inner
          simp only [enterBlock_sameSig h, hSub, exitBlock_sameSig h, hRest]
      | iff pA rA thn els pT rT =>
          have hThn : ∀ inner,
              Wasm.Program.checkTypes m1 locals results ((rA, Wasm.declaredTypes? rA rT) :: ls) thn inner =
              Wasm.Program.checkTypes m2 locals results ((rA, Wasm.declaredTypes? rA rT) :: ls) thn inner :=
            fun inner => checkTypes_sameSig h locals results _ thn inner
          have hEls : ∀ inner,
              Wasm.Program.checkTypes m1 locals results ((rA, Wasm.declaredTypes? rA rT) :: ls) els inner =
              Wasm.Program.checkTypes m2 locals results ((rA, Wasm.declaredTypes? rA rT) :: ls) els inner :=
            fun inner => checkTypes_sameSig h locals results _ els inner
          simp only [popExpected_sameSig h, applySig_sameSig h, hThn, hEls, requireTypes_sameSig h,
            vtCompat_sameSig h, hRest]
      | tryTable pA rA catches body pT rT =>
          have hSub : ∀ labels inner,
              Wasm.Program.checkTypes m1 locals results labels body inner =
              Wasm.Program.checkTypes m2 locals results labels body inner :=
            fun labels inner => checkTypes_sameSig h locals results labels body inner
          simp only [enterBlock_sameSig h, hSub, exitBlock_sameSig h, h.tags_eq,
            resultTypesCompat_sameSig h, hRest]
      | select _ =>
          simp only [popExpected_sameSig h, applySig_sameSig h, vtCompat_sameSig h, hRest]
      | br _ => simp only [branchTo_sameSig h, hRest]
      | br_if _ => simp only [popExpected_sameSig h, applySig_sameSig h, hRest]
      | brTable _ _ =>
          simp only [popExpected_sameSig h, applySig_sameSig h, resultTypesCompat_sameSig h, hRest]
      | brOnNull _ | brOnNonNull _ | ret | localGet _ | localSet _ | localTee _ =>
          simp only [applySig_sameSig h, hRest]
      | throwI _ =>
          simp only [h.tags_eq, applySig_sameSig h, hRest]
      | throwRef => simp only [popExpected_sameSig h, hRest]
      | returnCall _ =>
          simp only [h.sigEq, resultTypesCompat_sameSig h, applySig_sameSig h, hRest]
      | returnCallIndirect _ _ =>
          simp only [h.types_eq, h.tableDecl?_eq, resultTypesCompat_sameSig h, applySig_sameSig h, hRest]
      | returnCallRef _ =>
          simp only [h.types_eq, resultTypesCompat_sameSig h, applySig_sameSig h, hRest]
      | nop | unreachable | drop | refIsNull | refAsNonNull =>
          simp only [hRest]
      | gc op =>
          cases op <;> simp only [castOperandMatches_sameSig h, checkBrOnCast_sameSig h,
            straightSig_sameSig h, applySig_sameSig h, hRest]
      | _ =>
          simp only [straightSig_sameSig h, applySig_sameSig h, hRest]
termination_by sizeOf prog

private theorem checkFuncStraight_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (f : Wasm.Function) :
    m1.checkFuncStraight f = m2.checkFuncStraight f := by
  unfold Wasm.Module.checkFuncStraight
  simp only [h.checkDefaultInit_eq, checkTypes_sameSig h, checkedCompat_sameSig h]

private theorem checkConstProgram_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (prog : Wasm.Program) (expected : Wasm.ValueType) :
    m1.checkConstProgram prog expected = m2.checkConstProgram prog expected := by
  unfold Wasm.Module.checkConstProgram
  simp only [checkFuncStraight_sameSig h, h.globals_eq, h.sigEq]

private theorem checkSegmentOffset_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (offsetType : Option Wasm.ValueType) (offset : Wasm.Program) (present : Bool)
    (addressType : Wasm.ValueType) :
    m1.checkSegmentOffset offsetType offset present addressType =
      m2.checkSegmentOffset offsetType offset present addressType := by
  unfold Wasm.Module.checkSegmentOffset
  simp only [vtCompat_sameSig h, checkConstProgram_sameSig h]

private theorem plainItemsFit_sameSig {m1 m2 : Wasm.Module} (h : ModuleSameSig m1 m2)
    (segment : Wasm.ElementSegment) (t : Wasm.ValueType) :
    segment.plainItemsFit m1 t = segment.plainItemsFit m2 t := by
  unfold Wasm.ElementSegment.plainItemsFit Wasm.Module.refFuncType?
    Wasm.Module.unknownFuncRefCompat
  simp only [h.typeIdxEq, h.storedRefCompat_eq, h.resolveHeapType_eq, h.concreteFuncHeap_eq]

/-- Step 2 per-instruction body in `Wasm.Module.validate` equals `checkInstrImmediates` + yield. -/
private theorem step2_body_eq_checkInstrImmediates (m : Wasm.Module) (lc : Nat)
    (i : Wasm.Instruction) :
    (do
      let nTypes := m.gcTypes.length
      for t in i.gcTypeRefs do
        if t ≥ nTypes then throw "unknown type"
      m.checkValueTypeRefs i.valueTypeRefs
      i.checkBulkMemoryRefs m
      i.checkTableSegmentRefs m
      i.checkGlobalRefs m
      i.checkLocalRefs lc
      i.checkFunctionRefs m
      i.checkIndirectCallTable m
      i.checkElementTypes m
      i.checkSimdImmediates
      i.checkSelectAnnotation
      match i with
      | .gc (.structSet t fld) =>
        match m.structField? t fld with
        | some ft => if !ft.isMut then throw "immutable field"
        | none    => throw "unknown type"
      | .gc (.arraySet t) | .gc (.arrayFill t) | .gc (.arrayInitElem t _) =>
        match m.arrayElem? t with
        | some ft => if !ft.isMut then throw "immutable array"
        | none    => throw "unknown type"
      | .gc (.arrayInitData t _) =>
        match m.arrayElem? t with
        | none => throw "unknown type"
        | some ft =>
          if !ft.isMut then throw "immutable array"
          match ft.storage with
          | .packed _ => pure ()
          | .val .i32 | .val .i64 | .val .f32 | .val .f64 | .val .v128 =>
            pure ()
          | _ => throw "array type is not numeric or vector"
      | .gc (.arrayCopy destinationType sourceType) =>
        let destination ← match m.arrayElem? destinationType with
          | some fieldType => pure fieldType
          | none => throw "unknown type"
        let source ← match m.arrayElem? sourceType with
          | some fieldType => pure fieldType
          | none => throw "unknown type"
        if !destination.isMut then throw "immutable array"
        if destination.storage != source.storage then
          throw "array types do not match"
      | _ => pure ()
      pure (ForInStep.yield PUnit.unit)) =
    (do checkInstrImmediates m lc i; pure (ForInStep.yield PUnit.unit)) := by
  unfold checkInstrImmediates
  dsimp only
  simp only [bind, Except.bind, pure, Except.pure]
  generalize (forIn (m := Except String) i.gcTypeRefs PUnit.unit fun t _ =>
    if t ≥ m.gcTypes.length then
      match (throw "unknown type" : Except String Unit) with
      | Except.error err => Except.error err
      | Except.ok _ => Except.ok (ForInStep.yield PUnit.unit)
    else Except.ok (ForInStep.yield PUnit.unit)) = r0
  cases r0 with | error _ => rfl | ok _ =>
  cases m.checkValueTypeRefs i.valueTypeRefs with | error _ => rfl | ok _ =>
  cases i.checkBulkMemoryRefs m with | error _ => rfl | ok _ =>
  cases i.checkTableSegmentRefs m with | error _ => rfl | ok _ =>
  cases i.checkGlobalRefs m with | error _ => rfl | ok _ =>
  cases i.checkLocalRefs lc with | error _ => rfl | ok _ =>
  cases i.checkFunctionRefs m with | error _ => rfl | ok _ =>
  cases i.checkIndirectCallTable m with | error _ => rfl | ok _ =>
  cases i.checkElementTypes m with | error _ => rfl | ok _ =>
  cases i.checkSimdImmediates with | error _ => rfl | ok _ =>
  cases i.checkSelectAnnotation with | error _ => rfl | ok _ =>
  dsimp only
  cases i with
  | gc op =>
      cases op with
      | structSet t fld =>
          cases hSF : m.structField? t fld with
          | none => simp [hSF, throw, throwThe, MonadExceptOf.throw]
          | some ft => cases hM : ft.isMut <;> simp [hSF, hM, throw, throwThe, MonadExceptOf.throw]
      | arraySet t | arrayFill t | arrayInitElem t _ =>
          cases hAE : m.arrayElem? t with
          | none => simp [hAE, throw, throwThe, MonadExceptOf.throw]
          | some ft => cases hM : ft.isMut <;> simp [hAE, hM, throw, throwThe, MonadExceptOf.throw]
      | arrayInitData t _ =>
          cases hAE : m.arrayElem? t with
          | none => simp [hAE, throw, throwThe, MonadExceptOf.throw]
          | some ft =>
              cases hM : ft.isMut
              · simp [hAE, hM, throw, throwThe, MonadExceptOf.throw]
              · cases hS : ft.storage with
                | packed _ => simp [hAE, hM, hS]
                | val v => cases v <;> simp [hAE, hM, hS, throw, throwThe, MonadExceptOf.throw]
      | arrayCopy dt st =>
          cases hD : m.arrayElem? dt with
          | none => simp [hD, throw, throwThe, MonadExceptOf.throw]
          | some dst =>
              cases hS : m.arrayElem? st with
              | none => simp [hD, hS, throw, throwThe, MonadExceptOf.throw]
              | some src =>
                  cases hM : dst.isMut
                  · simp [hD, hS, hM, throw, throwThe, MonadExceptOf.throw]
                  · cases hEq : (dst.storage != src.storage) <;>
                      simp [hD, hS, hM, hEq, throw, throwThe, MonadExceptOf.throw]
      | _ => rfl
  | _ => rfl

private theorem bind_ok {α β : Type} {e : Except String α} {k : α → Except String β}
    {a : α} {b : β} (he : e = .ok a) (hk : k a = .ok b) : (e >>= k) = .ok b := by
  simp [bind, Except.bind, he, hk]

/-- `Wasm.Module.validate` from its element-segment check to its end. This is the only copy of
that text in FirTalos; `validate_decomp` and `validate_of_sameSig` check it against Talos. -/
private def validateFromElements (m : Wasm.Module) : Except String Unit := do
  for segment in m.elements do
    segment.checkTableRef m
    for functionIndex in segment.funcs do
      match functionIndex with
      | none => pure ()
      | some index =>
          if (m.funcSig? index).isNone then throw "unknown function"
    let segmentType := segment.valueType
    if !segment.plainItemsFit m segmentType then throw "type mismatch"
    for expression in segment.exprs do
      m.checkConstProgram expression segmentType
    match segment.offset with
    | none => pure ()
    | some _ =>
        let some tableIndex := segment.tableIdx
          | throw "unknown table"
        let some table := m.tableDecl? tableIndex
          | throw "unknown table"
        if !m.storedRefCompat segmentType table.elemType then throw "type mismatch"
        m.checkSegmentOffset segment.offsetType segment.offsetExpr
          segment.offsetExprPresent table.addressType
  let nTypes := m.gcTypes.length
  for global in m.globals do
    if global.sourceInit.isNone && global.initExpr.isEmpty &&
        !m.vtCompat global.init.toValueType global.valueType then
      throw "type mismatch"
    match global.init with
    | .funcref (some functionIndex) =>
        if (m.funcSig? functionIndex).isNone then throw "unknown function"
    | _ => pure ()
  for (global, index) in m.globals.zipIdx do
    match global.sourceInit with
    | none => pure ()
    | some program =>
      if !program.isConstExpr then throw "constant expression required"
      m.checkFuncStraight
        { body := program, results := [global.valueType] }
      for instruction in program.allInstrs do
        match instruction with
        | .globalGet referencedIndex =>
          if referencedIndex ≥ index then throw "unknown global"
          match m.globals[referencedIndex]? with
          | some referenced =>
            if referenced.isMut then throw "constant expression required"
          | none => throw "unknown global"
        | _ => pure ()
  for td in m.gcTypes do
    match td.super with
    | none => pure ()
    | some s =>
      if s ≥ nTypes then throw "unknown type"
      let sup := m.gcTypes[s]!
      if sup.«final» then throw "sub type"
      if !td.comp.structSubtype sup.comp then throw "sub type"
  for f in m.funcs do
    for i in f.body.allInstrs do
      for t in i.gcTypeRefs do
        if t ≥ nTypes then throw "unknown type"
      m.checkValueTypeRefs i.valueTypeRefs
      i.checkBulkMemoryRefs m
      i.checkTableSegmentRefs m
      i.checkGlobalRefs m
      i.checkLocalRefs (f.params.length + f.locals.length)
      i.checkFunctionRefs m
      i.checkIndirectCallTable m
      i.checkElementTypes m
      i.checkSimdImmediates
      i.checkSelectAnnotation
      match i with
      | .gc (.structSet t fld) =>
        match m.structField? t fld with
        | some ft => if !ft.isMut then throw "immutable field"
        | none    => throw "unknown type"
      | .gc (.arraySet t) | .gc (.arrayFill t) | .gc (.arrayInitElem t _) =>
        match m.arrayElem? t with
        | some ft => if !ft.isMut then throw "immutable array"
        | none    => throw "unknown type"
      | .gc (.arrayInitData t _) =>
        match m.arrayElem? t with
        | none => throw "unknown type"
        | some ft =>
          if !ft.isMut then throw "immutable array"
          match ft.storage with
          | .packed _ => pure ()
          | .val .i32 | .val .i64 | .val .f32 | .val .f64 | .val .v128 =>
            pure ()
          | _ => throw "array type is not numeric or vector"
      | .gc (.arrayCopy destinationType sourceType) =>
        let destination ← match m.arrayElem? destinationType with
          | some fieldType => pure fieldType
          | none => throw "unknown type"
        let source ← match m.arrayElem? sourceType with
          | some fieldType => pure fieldType
          | none => throw "unknown type"
        if !destination.isMut then throw "immutable array"
        if destination.storage != source.storage then
          throw "array types do not match"
      | _ => pure ()
  for g in m.globals do
    if !g.initExpr.isEmpty && !g.initExpr.isConstExpr then
      throw "constant expression required"
  for f in m.funcs do
    Wasm.Program.checkBranchDepth 0 f.body
    m.checkFuncStraight f

/-- Extract the per-function checks from `m.validate = .ok ()`: value types, Step 2 and Step 4. -/
private theorem validate_decomp {m : Wasm.Module} (hVal : m.validate = .ok ()) :
    (∀ f ∈ m.funcs, m.checkValueTypeRefs (f.params ++ f.locals ++ f.results) = .ok ()) ∧
    (∀ f ∈ m.funcs, ∀ i ∈ f.body.allInstrs,
      checkInstrImmediates m (f.params.length + f.locals.length) i = .ok ()) ∧
    (∀ f ∈ m.funcs, Wasm.Program.checkBranchDepth 0 f.body = .ok () ∧
      m.checkFuncStraight f = .ok ()) := by
  have hFromElems : validateFromElements m = .ok () →
      (∀ f ∈ m.funcs, ∀ i ∈ f.body.allInstrs,
        checkInstrImmediates m (f.params.length + f.locals.length) i = .ok ()) ∧
      (∀ f ∈ m.funcs, Wasm.Program.checkBranchDepth 0 f.body = .ok () ∧
        m.checkFuncStraight f = .ok ()) := by
    intro hRest
    unfold validateFromElements at hRest
    obtain ⟨_, _, hRest⟩ := bind_success hRest
    obtain ⟨_, _, hRest⟩ := bind_success hRest
    obtain ⟨_, _, hRest⟩ := bind_success hRest
    obtain ⟨_, _, hRest⟩ := bind_success hRest
    obtain ⟨_, hStep2, hRest⟩ := bind_success hRest
    obtain ⟨_, _, hStep4⟩ := bind_success hRest
    constructor
    · intro f hf i hi
      have hF := (forIn_list_except_ok_iff m.funcs _).mp hStep2 f hf
      rw [forIn_list_congr f.body.allInstrs PUnit.unit _ _
        (fun j _ _ => step2_body_eq_checkInstrImmediates m (f.params.length + f.locals.length) j)] at hF
      exact (forIn_list_except_ok_iff f.body.allInstrs _).mp hF i hi
    · intro f hf
      have hDoUnit : ∀ e : Except String Unit, (do e; pure ()) = e := by
        intro e; cases e with | error _ => rfl | ok u => cases u; rfl
      rw [hDoUnit] at hStep4
      have hAssoc : (forIn (m := Except String) m.funcs PUnit.unit fun f _ => do
          Wasm.Program.checkBranchDepth 0 f.body
          m.checkFuncStraight f
          pure (ForInStep.yield PUnit.unit)) =
        (forIn (m := Except String) m.funcs PUnit.unit fun f _ => do
          (do Wasm.Program.checkBranchDepth 0 f.body; m.checkFuncStraight f)
          pure (ForInStep.yield PUnit.unit)) :=
        forIn_list_congr m.funcs PUnit.unit _ _ (fun g _ _ => by
          cases Wasm.Program.checkBranchDepth 0 g.body <;> cases m.checkFuncStraight g <;> rfl)
      rw [hAssoc] at hStep4
      have hF := (forIn_list_except_ok_iff m.funcs _).mp hStep4 f hf
      obtain ⟨_, hD, hS⟩ := bind_success hF
      exact ⟨hD, hS⟩
  unfold Wasm.Module.validate at hVal
  obtain ⟨_, _, hVal⟩ := bind_success hVal
  obtain ⟨_, hIndices, hVal⟩ := bind_success hVal
  obtain ⟨_, _, hVal⟩ := bind_success hVal
  obtain ⟨_, _, hVal⟩ := bind_success hVal
  refine ⟨?_, ?_⟩
  · unfold Wasm.Module.checkValueTypeIndices at hIndices
    obtain ⟨_, _, hIndices⟩ := bind_success hIndices
    obtain ⟨_, _, hIndices⟩ := bind_success hIndices
    obtain ⟨_, _, hIndices⟩ := bind_success hIndices
    obtain ⟨_, _, hIndices⟩ := bind_success hIndices
    obtain ⟨_, hFuncs, _⟩ := bind_success hIndices
    exact (forIn_list_except_ok_iff m.funcs _).mp hFuncs
  cases hDWM : m.dataWithoutMemory
  · simp only [hDWM, Bool.false_eq_true, ↓reduceIte] at hVal
    cases hMem : m.memory with
    | none =>
        simp only [hMem] at hVal
        exact hFromElems hVal
    | some memory =>
        simp only [hMem] at hVal
        obtain ⟨_, _, hVal⟩ := bind_success hVal
        exact hFromElems hVal
  · simp only [hDWM, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVal
    cases hVal

private theorem checkValueTypeIndices_of_sameSig {m1 m2 : Wasm.Module}
    (h : ModuleSameSig m1 m2) (h2 : m2.checkValueTypeIndices = .ok ())
    (hTypes : ∀ f ∈ m1.funcs, m1.checkValueTypeRefs (f.params ++ f.locals ++ f.results) = .ok ()) :
    m1.checkValueTypeIndices = .ok () := by
  unfold Wasm.Module.checkValueTypeIndices at h2 ⊢
  simp only [h.checkValueTypeRefs_eq] at hTypes
  simp only [h.types_eq, h.tags_eq, h.gcTypes_eq, h.imports_eq, h.globals_eq, h.tables_eq,
    h.elements_eq, h.memory_eq, h.checkValueTypeRefs_eq, h.checkValueTypeRef_eq,
    h.recGroupEnd_eq, h.checkDefaultInit_eq]
  obtain ⟨_, hSigs, h2⟩ := bind_success h2
  obtain ⟨_, hOrder, h2⟩ := bind_success h2
  obtain ⟨_, hGc, h2⟩ := bind_success h2
  obtain ⟨_, hImports, h2⟩ := bind_success h2
  obtain ⟨_, _, h2⟩ := bind_success h2
  exact bind_ok hSigs (bind_ok hOrder (bind_ok hGc (bind_ok hImports
    (bind_ok ((forIn_list_except_ok_iff m1.funcs _).mpr hTypes) h2))))

/-- Transfer `m2.validate = .ok ()` to `m1.validate = .ok ()` under `ModuleSameSig`,
given the value-type check, Step 2, Step 4a, and Step 4b for `m1.funcs`. -/
private theorem validate_of_sameSig {m1 m2 : Wasm.Module}
    (h : ModuleSameSig m1 m2) (hVal2 : m2.validate = .ok ())
    (hTypes : ∀ f ∈ m1.funcs, m1.checkValueTypeRefs (f.params ++ f.locals ++ f.results) = .ok ())
    (hImms : ∀ f ∈ m1.funcs, ∀ i ∈ f.body.allInstrs,
      checkInstrImmediates m1 (f.params.length + f.locals.length) i = .ok ())
    (hDepth : ∀ f ∈ m1.funcs, Wasm.Program.checkBranchDepth 0 f.body = .ok ())
    (hStraight : ∀ f ∈ m1.funcs, m1.checkFuncStraight f = .ok ()) :
    m1.validate = .ok () := by
  have hCheckIf : m1.checkInterface = m2.checkInterface := by
    have hStart : m1.checkStart = m2.checkStart := by
      unfold Wasm.Module.checkStart
      simp only [h.startFunc_eq, h.sigEq]
    unfold Wasm.Module.checkInterface
    simp only [h.exports_eq, h.globalExports_eq, h.tableExports_eq, h.memoryExports_eq,
      h.tagExports_eq, h.tags_eq,
      h.globals_eq, h.sigEq, h.tableDecl?_eq, h.memoryDecl?_eq, hStart]
  have hSegMem : ∀ seg : Wasm.DataSegment, seg.checkMemoryRef m1 = seg.checkMemoryRef m2 := by
    intro seg; simp [Wasm.DataSegment.checkMemoryRef, h.memoryDecl?_eq]
  have hElemTab : ∀ seg : Wasm.ElementSegment, seg.checkTableRef m1 = seg.checkTableRef m2 := by
    intro seg; simp [Wasm.ElementSegment.checkTableRef, h.tableDecl?_eq]
  have hTail : validateFromElements m2 = .ok () → validateFromElements m1 = .ok () := by
    intro hRest
    unfold validateFromElements at hRest ⊢
    obtain ⟨u5, h5, hRest⟩ := bind_success hRest
    obtain ⟨u6, h6, hRest⟩ := bind_success hRest
    obtain ⟨u7, h7, hRest⟩ := bind_success hRest
    obtain ⟨u8, h8, hRest⟩ := bind_success hRest
    obtain ⟨_, _, hRest⟩ := bind_success hRest
    obtain ⟨u10, h10, _⟩ := bind_success hRest
    have hBindOk : ∀ {e : Except String Unit} {k : Unit → Except String Unit} {u : Unit},
        e = .ok u → k u = .ok () → (e >>= k) = .ok () := by
      intro e k u he hk; simp [bind, Except.bind, he, hk]
    have hDoUnit : ∀ e : Except String Unit, (do e; pure ()) = e := by
      intro e; cases e with | error _ => rfl | ok u => cases u; rfl
    refine hBindOk (u := u5) ?_ (hBindOk (u := u6) ?_ (hBindOk (u := u7) ?_
      (hBindOk (u := u8) ?_ (hBindOk (u := ()) ?_ (hBindOk (u := u10) ?_ ?_)))))
    · rw [h.elements_eq]
      exact forIn_list_congr_eq (fun seg _ _ => by
        simp only [hElemTab, h.sigEq, checkConstProgram_sameSig h, h.tableDecl?_eq,
          plainItemsFit_sameSig h, h.storedRefCompat_eq, checkSegmentOffset_sameSig h]) h5
    · rw [h.globals_eq]
      exact forIn_list_congr_eq (fun g _ _ => by
        simp only [vtCompat_sameSig h, h.sigEq]) h6
    · rw [h.globals_eq]
      exact forIn_list_congr_eq (fun p _ _ => by
        simp only [checkFuncStraight_sameSig h]) h7
    · simpa only [h.gcTypes_eq] using h8
    · rw [forIn_list_except_ok_iff]
      intro f hf
      rw [forIn_list_congr f.body.allInstrs PUnit.unit _ _
        (fun i _ _ => step2_body_eq_checkInstrImmediates m1 (f.params.length + f.locals.length) i)]
      rw [forIn_list_except_ok_iff]
      exact hImms f hf
    · simpa only [h.globals_eq] using h10
    · rw [hDoUnit]
      have hAssoc : (forIn (m := Except String) m1.funcs PUnit.unit fun f _ => do
          Wasm.Program.checkBranchDepth 0 f.body
          m1.checkFuncStraight f
          pure (ForInStep.yield PUnit.unit)) =
        (forIn (m := Except String) m1.funcs PUnit.unit fun f _ => do
          (do Wasm.Program.checkBranchDepth 0 f.body; m1.checkFuncStraight f)
          pure (ForInStep.yield PUnit.unit)) :=
        forIn_list_congr m1.funcs PUnit.unit _ _ (fun g _ _ => by
          cases Wasm.Program.checkBranchDepth 0 g.body with
          | error _ => rfl
          | ok u => cases u; cases m1.checkFuncStraight g with | error _ => rfl | ok v => cases v; rfl)
      rw [hAssoc, forIn_list_except_ok_iff]
      intro f hf
      simp [bind, Except.bind, hDepth f hf, hStraight f hf]
  unfold Wasm.Module.validate at hVal2 ⊢
  obtain ⟨u1, h1, hVal2⟩ := bind_success hVal2
  obtain ⟨_, hIndices, hVal2⟩ := bind_success hVal2
  obtain ⟨u2, h2, hVal2⟩ := bind_success hVal2
  obtain ⟨u3, h3, hVal2⟩ := bind_success hVal2
  have hBindOk : ∀ {e : Except String Unit} {k : Unit → Except String Unit} {u : Unit},
      e = .ok u → k u = .ok () → (e >>= k) = .ok () := by
    intro e k u he hk; simp [bind, Except.bind, he, hk]
  refine hBindOk (u := u1) (by rw [hCheckIf]; exact h1)
    (bind_ok (checkValueTypeIndices_of_sameSig h hIndices hTypes)
      (hBindOk (u := u2) ?_ (hBindOk (u := u3) ?_ ?_)))
  · simpa only [h.tables_eq, h.importedTables_eq] using h2
  · simpa only [h.memory_eq, h.extraMemories_eq] using h3
  · cases hDWM : m2.dataWithoutMemory
    · simp only [hDWM, Bool.false_eq_true, ↓reduceIte] at hVal2
      have hDWM1 : m1.dataWithoutMemory = false := h.dataWithoutMemory_eq.trans hDWM
      simp only [hDWM1, Bool.false_eq_true, ↓reduceIte]
      rw [h.memory_eq]
      cases hMem : m2.memory with
      | none =>
          simp only [hMem] at hVal2 ⊢
          exact hTail hVal2
      | some memory =>
          simp only [hMem] at hVal2 ⊢
          obtain ⟨u4, h4, hVal2⟩ := bind_success hVal2
          refine hBindOk (u := u4) ?_ (hTail hVal2)
          exact forIn_list_congr_eq (fun seg _ _ => by
            simp only [hSegMem, h.memoryDecl?_eq, checkSegmentOffset_sameSig h]) h4
    · simp only [hDWM, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVal2
      cases hVal2

/-! ## 2. `Program.checkBranchDepth` for Adapted Functions -/

private theorem findLabel?_lt {labels : LabelContext} {l : FVarId} {d : Nat}
    (h : findLabel? labels l = some d) : d < labels.length := by
  induction labels generalizing d with
  | nil => simp [findLabel?] at h
  | cons hd tl ih =>
      cases hd with
      | none =>
          simp only [findLabel?, Option.map_eq_some_iff] at h
          obtain ⟨d', hd', rfl⟩ := h
          have := ih hd'; simp; omega
      | some c =>
          simp only [findLabel?] at h
          split at h
          · cases h; simp
          · simp only [Option.map_eq_some_iff] at h
            obtain ⟨d', hd', rfl⟩ := h
            have := ih hd'; simp; omega

private def checkBranchDepthOne (labels : Nat) (instruction : Wasm.Instruction) :
    Except String Unit :=
  match instruction with
  | .block _ _ body _ _ | .loop _ _ body _ _ =>
      Wasm.Program.checkBranchDepth (labels + 1) body
  | .iff _ _ thenBody elseBody _ _ => do
      Wasm.Program.checkBranchDepth (labels + 1) thenBody
      Wasm.Program.checkBranchDepth (labels + 1) elseBody
  | .tryTable _ _ _ body _ _ =>
      Wasm.Program.checkBranchDepth (labels + 1) body
  | .br depth | .br_if depth
  | .brOnNull depth | .brOnNonNull depth =>
      if depth > labels then throw "unknown label" else pure ()
  | .brTable targets defaultTarget =>
      if defaultTarget > labels || targets.any (· > labels) then
        throw "unknown label"
      else pure ()
  | .gc (.brOnCast depth _ _ _) | .gc (.brOnCastFail depth _ _ _) =>
      if depth > labels then throw "unknown label" else pure ()
  | _ => pure ()

private theorem forIn'_list_eq_forIn {α σ : Type} (xs : List α) (init : σ)
    (f : (a : α) → a ∈ xs → σ → Except String (ForInStep σ))
    (g : α → σ → Except String (ForInStep σ))
    (hEq : ∀ a (ha : a ∈ xs) s, f a ha s = g a s) :
    forIn' (m := Except String) xs init f = forIn (m := Except String) xs init g := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
      rw [List.forIn'_cons, forIn_list_cons]
      rw [hEq a List.mem_cons_self init]
      cases g a init with
      | error _ => rfl
      | ok step =>
          cases step with
          | done _ => rfl
          | yield s => exact ih s _ (fun x hx => hEq x (List.mem_cons_of_mem _ hx))

private theorem checkBranchDepth_eq_forIn (labels : Nat) (prog : Wasm.Program) :
    Wasm.Program.checkBranchDepth labels prog =
      forIn (m := Except String) prog PUnit.unit (fun i _ => do
        checkBranchDepthOne labels i; pure (.yield PUnit.unit)) := by
  have hTailUnit : ∀ e : Except String PUnit, (do e; pure ()) = e := by
    intro e; cases e with | error _ => rfl | ok u => cases u; rfl
  rw [Wasm.Program.checkBranchDepth, hTailUnit]
  refine forIn'_list_eq_forIn prog PUnit.unit _ _ fun a _ _ => ?_
  unfold checkBranchDepthOne
  cases a with
  | block _ _ body _ _ | loop _ _ body _ _ | tryTable _ _ _ body _ _ =>
      cases Wasm.Program.checkBranchDepth (labels + 1) body <;> rfl
  | iff _ _ t e _ _ =>
      dsimp only
      cases Wasm.Program.checkBranchDepth (labels + 1) t with
      | error _ => rfl
      | ok _ => cases Wasm.Program.checkBranchDepth (labels + 1) e <;> rfl
  | br d | br_if d | brOnNull d | brOnNonNull d =>
      by_cases h : d > labels <;> simp [h]
  | brTable ts dt =>
      by_cases h : (dt > labels || ts.any (· > labels)) = true <;> simp [h]
  | gc op =>
      cases op with
      | brOnCast d _ _ _ | brOnCastFail d _ _ _ => by_cases h : d > labels <;> simp [h]
      | _ => rfl
  | _ => rfl

private theorem checkBranchDepth_ok_iff (labels : Nat) (prog : Wasm.Program) :
    Wasm.Program.checkBranchDepth labels prog = .ok () ↔
      ∀ i ∈ prog, checkBranchDepthOne labels i = .ok () := by
  rw [checkBranchDepth_eq_forIn]
  exact forIn_list_except_ok_iff prog (checkBranchDepthOne labels)

private theorem checkBranchDepth_nil (d : Nat) :
    Wasm.Program.checkBranchDepth d [] = .ok () := by
  rw [checkBranchDepth_ok_iff]; intro _ h; cases h

private theorem checkBranchDepth_append {d : Nat} {a b : Wasm.Program}
    (ha : Wasm.Program.checkBranchDepth d a = .ok ())
    (hb : Wasm.Program.checkBranchDepth d b = .ok ()) :
    Wasm.Program.checkBranchDepth d (a ++ b) = .ok () := by
  rw [checkBranchDepth_ok_iff] at ha hb ⊢
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact ha i h
  · exact hb i h

private theorem checkBranchDepth_of_instructions (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (labels : LabelContext) (xs : List Fir.Wasm.Instruction) (prog : Wasm.Program)
    (h : FirTalos.instructions n fn labels xs = .ok prog) :
    Wasm.Program.checkBranchDepth labels.length prog = .ok () := by
  match xs with
  | [] =>
      unfold FirTalos.instructions at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst prog; exact checkBranchDepth_nil _
  | ins :: rest =>
      unfold FirTalos.instructions at h
      obtain ⟨w, hw, hRest⟩ := bind_success h
      obtain ⟨ws, hws, hEq⟩ := bind_success hRest
      simp only [pure, Except.pure, Except.ok.injEq] at hEq
      subst prog
      have hTail := checkBranchDepth_of_instructions n fn labels rest ws hws
      rw [checkBranchDepth_ok_iff] at hTail ⊢
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hiRest
      · cases ins with
        | block lbl body =>
            unfold FirTalos.instruction at hw
            obtain ⟨bProg, hb, hEqW⟩ := bind_success hw
            simp only [pure, Except.pure, Except.ok.injEq] at hEqW; subst i
            have hRec := checkBranchDepth_of_instructions n fn (some lbl :: labels) body bProg hb
            simpa [checkBranchDepthOne, List.length_cons] using hRec
        | loop lbl body =>
            unfold FirTalos.instruction at hw
            obtain ⟨bProg, hb, hEqW⟩ := bind_success hw
            simp only [pure, Except.pure, Except.ok.injEq] at hEqW; subst i
            have hRec := checkBranchDepth_of_instructions n fn (some lbl :: labels) body bProg hb
            simpa [checkBranchDepthOne, List.length_cons] using hRec
        | ifElse thn els =>
            unfold FirTalos.instruction at hw
            obtain ⟨tProg, ht, hw⟩ := bind_success hw
            obtain ⟨eProg, he, hEqW⟩ := bind_success hw
            simp only [pure, Except.pure, Except.ok.injEq] at hEqW; subst i
            have hT := checkBranchDepth_of_instructions n fn (none :: labels) thn tProg ht
            have hE := checkBranchDepth_of_instructions n fn (none :: labels) els eProg he
            simp only [checkBranchDepthOne, List.length_cons] at hT hE ⊢
            simp [bind, Except.bind, hT, hE]
        | br lbl =>
            unfold FirTalos.instruction at hw
            cases hLk : findLabel? labels lbl with
            | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hw
            | some idx =>
                simp only [hLk, pure, Except.pure, Except.ok.injEq] at hw; subst i
                have hLt : idx < labels.length := findLabel?_lt hLk
                have hNotGt : ¬ (idx > labels.length) := by omega
                simp [checkBranchDepthOne, hNotGt, pure, Except.pure]
        | localGet f | localGetObject f | localSet f =>
            unfold FirTalos.instruction at hw
            cases hLk : findFVar? (fn.params.toList ++ fn.locals.toList) f with
            | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hw
            | some idx =>
                simp only [hLk, pure, Except.pure, Except.ok.injEq] at hw; subst i; rfl
        | call target =>
            unfold FirTalos.instruction at hw
            cases hLk : callIndex? n target with
            | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hw
            | some idx =>
                simp only [hLk, pure, Except.pure, Except.ok.injEq] at hw; subst i; rfl
        | _ =>
            unfold FirTalos.instruction at hw
            simp only [pure, Except.pure, Except.ok.injEq] at hw; subst i; rfl
      · exact hTail i hiRest
termination_by sizeOf xs

private theorem functionTerminal_eq_nil_or_unreachable (n : Fir.Wasm.Module)
    (fn : Fir.Wasm.Function) :
    functionTerminal n fn = [] ∨ functionTerminal n fn = [.unreachable] := by
  unfold functionTerminal
  cases fn.body.getLast? with
  | none =>
      dsimp only
      cases checkInstructions { module := n, function := fn, locals := (fn.params ++ fn.locals).toList } (some []) fn.body with
      | error _ => exact .inl rfl
      | ok flow => cases hF : flow.fallthrough <;> simp [hF]
  | some ins =>
      cases ins <;> dsimp only
      all_goals
        cases checkInstructions { module := n, function := fn, locals := (fn.params ++ fn.locals).toList } (some []) fn.body with
        | error _ => exact .inl rfl
        | ok flow => cases hF : flow.fallthrough <;> simp [hF]

private theorem checkBranchDepth_of_function {n : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {gf : Wasm.Function} (h : FirTalos.function n fn = .ok gf) :
    Wasm.Program.checkBranchDepth 0 gf.body = .ok () := by
  unfold FirTalos.function at h
  obtain ⟨body, hBody, hEq⟩ := bind_success h
  simp only [pure, Except.pure, Except.ok.injEq] at hEq
  rw [← hEq]
  refine checkBranchDepth_append (checkBranchDepth_of_instructions n fn [] fn.body body hBody) ?_
  rcases functionTerminal_eq_nil_or_unreachable n fn with hT | hT <;> rw [hT]
  · exact checkBranchDepth_nil 0
  · rw [checkBranchDepth_ok_iff]; intro i hi; simp at hi; subst hi; rfl

/-! ## 3. Step 2 (`checkInstrImmediates`) Inversion Across `rewriteFunction` -/

private theorem findFVar?_lt {α : Type} {xs : List (FVarId × α)} {f : FVarId} {idx : Nat}
    (h : findFVar? xs f = some idx) : idx < xs.length := by
  induction xs generalizing idx with
  | nil => simp [findFVar?] at h
  | cons hd tl ih =>
      simp only [findFVar?] at h
      split at h
      · cases h; simp
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨j, hj, rfl⟩ := h
        have := ih hj; simp; omega

private theorem findFVar?_eq_findLocalKind? {xs : LocalKinds} {f : FVarId} {idx : Nat}
    (hIdx : findFVar? xs f = some idx) :
    ∃ (hlt : idx < xs.length), findLocalKind? xs f = some xs[idx].2 := by
  induction xs generalizing idx with
  | nil => simp [findFVar?] at hIdx
  | cons hd tl ih =>
      simp only [findFVar?, findLocalKind?] at hIdx ⊢
      split at hIdx
      · rename_i hCond
        cases hIdx
        exact ⟨by simp, by simp [hCond]⟩
      · rename_i hCond
        simp only [Option.map_eq_some_iff] at hIdx
        obtain ⟨j, hj, rfl⟩ := hIdx
        obtain ⟨hjl, hLk⟩ := ih hj
        exact ⟨by simp; omega, by simp [hCond, hLk]⟩

private theorem findLabel?_append_fresh {labels extra : LabelContext}
    {lbl : FVarId} {d : Nat} (h : findLabel? labels lbl = some d) :
    findLabel? (labels ++ extra) lbl = some d := by
  induction labels generalizing d with
  | nil => simp [findLabel?] at h
  | cons hd tl ih =>
      cases hd with
      | none =>
          simp only [findLabel?, Option.map_eq_some_iff] at h
          obtain ⟨d', hd', rfl⟩ := h
          simp [findLabel?, ih hd']
      | some c =>
          simp only [findLabel?] at h
          split at h
          · rename_i hEq
            cases h
            simp [findLabel?, hEq]
          · rename_i hNe
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨d', hd', rfl⟩ := h
            simp [findLabel?, hNe, ih hd']

private theorem allInstrs_nil : Wasm.Program.allInstrs [] = [] := by
  rw [Wasm.Program.allInstrs]; rfl

private theorem allInstrs_cons (i : Wasm.Instruction) (rest : Wasm.Program) :
    Wasm.Program.allInstrs (i :: rest) =
      (i :: match i with
        | .block _ _ body _ _ | .loop _ _ body _ _ => Wasm.Program.allInstrs body
        | .iff _ _ thn els _ _ => Wasm.Program.allInstrs thn ++ Wasm.Program.allInstrs els
        | .tryTable _ _ _ body _ _ => Wasm.Program.allInstrs body
        | _ => []) ++ Wasm.Program.allInstrs rest := by
  rw [Wasm.Program.allInstrs, List.attach_cons, List.flatMap_cons]
  congr 1
  · dsimp only; cases i <;> rfl
  · rw [List.flatMap_map]
    symm
    rw [Wasm.Program.allInstrs]
    apply List.flatMap_congr
    intro ⟨y, _⟩ _
    cases y <;> rfl

private theorem allInstrs_append (a b : Wasm.Program) :
    Wasm.Program.allInstrs (a ++ b) = Wasm.Program.allInstrs a ++ Wasm.Program.allInstrs b := by
  induction a with
  | nil => simp [allInstrs_nil]
  | cons i rest ih =>
      rw [List.cons_append, allInstrs_cons, allInstrs_cons, ih, List.append_assoc]

private theorem instruction_nonControl_eq_append (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (labels extra : LabelContext) (ins : Fir.Wasm.Instruction) (w : Wasm.Instruction)
    (hNotBlock : ∀ l b, ins ≠ .block l b) (hNotLoop : ∀ l b, ins ≠ .loop l b)
    (hNotIf : ∀ t e, ins ≠ .ifElse t e)
    (hOk : FirTalos.instruction n fn labels ins = .ok w) :
    FirTalos.instruction n fn (labels ++ extra) ins = .ok w := by
  cases ins with
  | block l b => exact False.elim (hNotBlock l b rfl)
  | loop l b => exact False.elim (hNotLoop l b rfl)
  | ifElse t e => exact False.elim (hNotIf t e rfl)
  | br l =>
      unfold FirTalos.instruction at hOk ⊢
      cases hLk : findLabel? labels l with
      | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hOk
      | some d =>
          rw [findLabel?_append_fresh hLk]
          simpa [hLk] using hOk
  | _ => unfold FirTalos.instruction at hOk ⊢; exact hOk

private theorem checkInstrImmediates_trivial_wrappers (m : Wasm.Module) (lc : Nat) :
    checkInstrImmediates m lc .ret = .ok () ∧
    checkInstrImmediates m lc .unreachable = .ok () ∧
    (∀ b, checkInstrImmediates m lc (.block 0 0 b) = .ok ()) ∧
    (∀ b, checkInstrImmediates m lc (.loop 0 0 b) = .ok ()) ∧
    (∀ t e, checkInstrImmediates m lc (.iff 0 0 t e) = .ok ()) := by
  refine ⟨?_, ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_⟩ <;>
    simp [checkInstrImmediates, Wasm.Instruction.gcTypeRefs, Wasm.Instruction.checkBulkMemoryRefs,
      Wasm.Instruction.isScalarMemoryAccess, Wasm.Instruction.isSimdMemoryAccess,
      Wasm.Instruction.checkTableSegmentRefs, Wasm.Instruction.checkGlobalRefs,
      Wasm.Instruction.checkLocalRefs, Wasm.Instruction.checkFunctionRefs,
      Wasm.Instruction.checkSimdImmediates, Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes,
      bind, Except.bind, pure, Except.pure]

private theorem checkInstrImmediates_local_ok (m : Wasm.Module) {lc idx : Nat}
    (hlt : idx < lc) :
    checkInstrImmediates m lc (.localSet idx) = .ok () ∧
    checkInstrImmediates m lc (.localGet idx) = .ok () := by
  have hNotGe : ¬ (idx ≥ lc) := by omega
  constructor <;>
    simp [checkInstrImmediates, Wasm.Instruction.gcTypeRefs, Wasm.Instruction.checkBulkMemoryRefs,
      Wasm.Instruction.isScalarMemoryAccess, Wasm.Instruction.isSimdMemoryAccess,
      Wasm.Instruction.checkTableSegmentRefs, Wasm.Instruction.checkGlobalRefs,
      Wasm.Instruction.checkLocalRefs, Wasm.Instruction.checkFunctionRefs,
      Wasm.Instruction.checkSimdImmediates, Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes,
      hNotGe, bind, Except.bind, pure, Except.pure]

private theorem checkInstrImmediates_call_ok (m : Wasm.Module) (lc selfIdx : Nat)
    (hSig : (m.funcSig? selfIdx).isSome = true) :
    checkInstrImmediates m lc (.call selfIdx) = .ok () := by
  have hNotNone : (m.funcSig? selfIdx).isNone = false := by
    cases h : m.funcSig? selfIdx <;> simp [h] at hSig ⊢
  simp [checkInstrImmediates, Wasm.Instruction.gcTypeRefs, Wasm.Instruction.checkBulkMemoryRefs,
    Wasm.Instruction.isScalarMemoryAccess, Wasm.Instruction.isSimdMemoryAccess,
    Wasm.Instruction.checkTableSegmentRefs, Wasm.Instruction.checkGlobalRefs,
    Wasm.Instruction.checkLocalRefs, Wasm.Instruction.checkFunctionRefs,
    Wasm.Instruction.checkSimdImmediates, Wasm.Instruction.checkSelectAnnotation,
    Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
    Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
    Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes,
    hNotNone, bind, Except.bind, pure, Except.pure]

/-- A property of single instructions that holds throughout the rewritten body also holds
throughout the original one, given it for the instructions the rewrite removes or rebuilds. -/
private theorem allInstrs_of_instructions_rewrite
    (P : Wasm.Instruction → Prop) (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (loopLabel : FVarId) (restart : List Fir.Wasm.Instruction) (labels : LabelContext)
    (xs : List Fir.Wasm.Instruction) (preProg postProg : Wasm.Program)
    (hPre : FirTalos.instructions n fn labels xs = .ok preProg)
    (hPost : FirTalos.instructions n fn (labels ++ [some loopLabel])
      (rewriteInstructions fn loopLabel restart xs).1 = .ok postProg)
    (selfIdx : Nat) (hSelf : callIndex? n (.declaration fn.name) = some selfIdx)
    (hCall : P (.call selfIdx)) (hRet : P .ret)
    (hLocal : ∀ idx < (fn.params.toList ++ fn.locals.toList).length,
      P (.localSet idx) ∧ P (.localGet idx))
    (hBlock : ∀ body, P (.block 0 0 body)) (hLoop : ∀ body, P (.loop 0 0 body))
    (hIff : ∀ thn els, P (.iff 0 0 thn els))
    (hPostOk : ∀ w ∈ postProg.allInstrs,
      P w) :
    ∀ w ∈ preProg.allInstrs,
      P w := by
  cases xs with
  | nil =>
      unfold FirTalos.instructions at hPre
      simp only [pure, Except.pure, Except.ok.injEq] at hPre
      subst preProg; simp [allInstrs_nil]
  | cons ins rest =>
      by_cases hCase2 : ∃ callee, ins = .call (.declaration callee) ∧ rest = [.ret]
      · rcases hCase2 with ⟨callee, rfl, rfl⟩
        by_cases hEq : (callee == fn.name) = true
        · have hCallee : callee = fn.name := beq_iff_eq.mp hEq
          subst hCallee
          simp only [FirTalos.instructions, FirTalos.instruction, hSelf, bind, Except.bind,
            pure, Except.pure, Except.ok.injEq] at hPre
          subst preProg
          intro w hw
          simp [allInstrs_cons, allInstrs_nil] at hw
          rcases hw with rfl | rfl
          · exact hCall
          · exact hRet
        · have hRew : (rewriteInstructions fn loopLabel restart
              [.call (.declaration callee), .ret]).1 = [.call (.declaration callee), .ret] := by
            simp [rewriteInstructions, hEq]
          rw [hRew] at hPost
          simp only [FirTalos.instructions, FirTalos.instruction] at hPre hPost
          cases hC : callIndex? n (.declaration callee) with
          | none => simp [hC, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hPre
          | some cid =>
              simp only [hC, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hPre hPost
              subst preProg; subst postProg
              exact hPostOk
      · by_cases hCase4 : ∃ callee result returned,
            ins = .call (.declaration callee) ∧ rest = [.localSet result, .localGet returned, .ret]
        · rcases hCase4 with ⟨callee, result, returned, rfl, rfl⟩
          by_cases hCond : (callee == fn.name && sameFVar result returned && fn.results.size == 1) = true
          · have hCallee : callee = fn.name := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.1.1
            subst hCallee
            simp only [FirTalos.instructions, FirTalos.instruction, hSelf, bind, Except.bind] at hPre
            cases hL1 : findFVar? (fn.params.toList ++ fn.locals.toList) result with
            | none => simp [hL1, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hPre
            | some r1 =>
                cases hL2 : findFVar? (fn.params.toList ++ fn.locals.toList) returned with
                | none => simp [hL1, hL2, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hPre
                | some r2 =>
                    simp only [hL1, hL2, pure, Except.pure, Except.ok.injEq] at hPre
                    subst preProg
                    intro w hw
                    simp [allInstrs_cons, allInstrs_nil] at hw
                    rcases hw with rfl | rfl | rfl | rfl
                    · exact hCall
                    · exact (hLocal _ (findFVar?_lt hL1)).1
                    · exact (hLocal _ (findFVar?_lt hL2)).2
                    · exact hRet
          · have hRew : (rewriteInstructions fn loopLabel restart
                [.call (.declaration callee), .localSet result, .localGet returned, .ret]).1 =
                [.call (.declaration callee), .localSet result, .localGet returned, .ret] := by
              simp [rewriteInstructions, hCond]
            rw [hRew] at hPost
            simp only [FirTalos.instructions, FirTalos.instruction, bind, Except.bind] at hPre hPost
            cases hC : callIndex? n (.declaration callee) with
            | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hPre
            | some cid =>
                cases hL1 : findFVar? (fn.params.toList ++ fn.locals.toList) result with
                | none => simp [hC, hL1, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hPre
                | some r1 =>
                    cases hL2 : findFVar? (fn.params.toList ++ fn.locals.toList) returned with
                    | none => simp [hC, hL1, hL2, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hPre
                    | some r2 =>
                        simp only [hC, hL1, hL2, pure, Except.pure, Except.ok.injEq] at hPre hPost
                        subst preProg; subst postProg
                        exact hPostOk
        · have hSplit : (rewriteInstructions fn loopLabel restart (ins :: rest)).1 =
              (rewriteInstruction fn loopLabel restart ins).1 ::
                (rewriteInstructions fn loopLabel restart rest).1 := by
            rw [rewriteInstructions.eq_def]
            split
            · rename_i c hE; cases hE; exact False.elim (hCase2 ⟨c, rfl, rfl⟩)
            · rename_i c r r' hE; cases hE; exact False.elim (hCase4 ⟨c, r, r', rfl, rfl⟩)
            · rename_i i r _ _ hE; cases hE; rfl
            · rename_i hE; cases hE
          rw [hSplit] at hPost
          unfold FirTalos.instructions at hPre hPost
          obtain ⟨w1, hw1, hPreR⟩ := bind_success hPre
          obtain ⟨ws1, hws1, hEq1⟩ := bind_success hPreR
          simp only [pure, Except.pure, Except.ok.injEq] at hEq1
          subst preProg
          obtain ⟨w2, hw2, hPostR⟩ := bind_success hPost
          obtain ⟨ws2, hws2, hEq2⟩ := bind_success hPostR
          simp only [pure, Except.pure, Except.ok.injEq] at hEq2
          subst postProg
          have hPostTail : ∀ w ∈ Wasm.Program.allInstrs ws2, P w :=
            fun w hw => hPostOk w (by rw [allInstrs_cons, List.mem_append]; exact .inr hw)
          have hRecRest := allInstrs_of_instructions_rewrite P n fn loopLabel restart
            labels rest ws1 ws2 hws1 hws2 selfIdx hSelf hCall hRet hLocal hBlock hLoop hIff hPostTail
          intro w hw
          rw [allInstrs_cons, List.mem_append] at hw
          rcases hw with hHead | hTail
          · cases ins with
            | block lbl body =>
                simp only [rewriteInstruction, FirTalos.instruction] at hw1 hw2
                obtain ⟨b1, hb1, hEqB1⟩ := bind_success hw1
                obtain ⟨b2, hb2, hEqB2⟩ := bind_success hw2
                simp only [pure, Except.pure, Except.ok.injEq] at hEqB1 hEqB2
                subst w1; subst w2
                simp only [List.mem_cons] at hHead
                rcases hHead with rfl | hInB
                · exact hBlock b1
                · have hPostB : ∀ u ∈ Wasm.Program.allInstrs b2, P u :=
                    fun u hu => hPostOk u (by
                      rw [allInstrs_cons, List.mem_append]; exact .inl (List.mem_cons_of_mem _ hu))
                  exact allInstrs_of_instructions_rewrite P n fn loopLabel restart
                    (some lbl :: labels) body b1 b2 hb1 hb2 selfIdx hSelf hCall hRet hLocal hBlock hLoop hIff hPostB w hInB
            | loop lbl body =>
                simp only [rewriteInstruction, FirTalos.instruction] at hw1 hw2
                obtain ⟨b1, hb1, hEqB1⟩ := bind_success hw1
                obtain ⟨b2, hb2, hEqB2⟩ := bind_success hw2
                simp only [pure, Except.pure, Except.ok.injEq] at hEqB1 hEqB2
                subst w1; subst w2
                simp only [List.mem_cons] at hHead
                rcases hHead with rfl | hInB
                · exact hLoop b1
                · have hPostB : ∀ u ∈ Wasm.Program.allInstrs b2, P u :=
                    fun u hu => hPostOk u (by
                      rw [allInstrs_cons, List.mem_append]; exact .inl (List.mem_cons_of_mem _ hu))
                  exact allInstrs_of_instructions_rewrite P n fn loopLabel restart
                    (some lbl :: labels) body b1 b2 hb1 hb2 selfIdx hSelf hCall hRet hLocal hBlock hLoop hIff hPostB w hInB
            | ifElse thn els =>
                simp only [rewriteInstruction, FirTalos.instruction] at hw1 hw2
                obtain ⟨t1, ht1, hw1⟩ := bind_success hw1
                obtain ⟨e1, he1, hEq1'⟩ := bind_success hw1
                obtain ⟨t2, ht2, hw2⟩ := bind_success hw2
                obtain ⟨e2, he2, hEq2'⟩ := bind_success hw2
                simp only [pure, Except.pure, Except.ok.injEq] at hEq1' hEq2'
                subst w1; subst w2
                simp only [List.mem_cons, List.mem_append] at hHead
                rcases hHead with rfl | hInT | hInE
                · exact hIff t1 e1
                · have hPostT : ∀ u ∈ Wasm.Program.allInstrs t2, P u :=
                    fun u hu => hPostOk u (by
                      rw [allInstrs_cons, List.mem_append]
                      exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ hu)))
                  exact allInstrs_of_instructions_rewrite P n fn loopLabel restart
                    (none :: labels) thn t1 t2 ht1 ht2 selfIdx hSelf hCall hRet hLocal hBlock hLoop hIff hPostT w hInT
                · have hPostE : ∀ u ∈ Wasm.Program.allInstrs e2, P u :=
                    fun u hu => hPostOk u (by
                      rw [allInstrs_cons, List.mem_append]
                      exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ hu)))
                  exact allInstrs_of_instructions_rewrite P n fn loopLabel restart
                    (none :: labels) els e1 e2 he1 he2 selfIdx hSelf hCall hRet hLocal hBlock hLoop hIff hPostE w hInE
            | _ =>
                simp only [rewriteInstruction] at hw2
                have hEqW : w1 = w2 := Except.ok.inj
                  ((instruction_nonControl_eq_append n fn labels [some loopLabel] _ w1
                    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                    hw1).symm.trans hw2)
                subst hEqW
                exact hPostOk w (by rw [allInstrs_cons, List.mem_append]; exact .inl hHead)
          · exact hRecRest w hTail
termination_by sizeOf xs

/-! ## 4. Round-Trip Self-Tail Local-Kind Agreement (`RoundTripMatch`) -/

/-- Every `[.call (.declaration callee), .localSet result, .localGet returned, .ret]` tail
matching `rewriteInstructions`'s self-tail guard inside `xs` has `result`'s local kind
equal to `fn.results[0]`. -/
private def RoundTripMatch (fn : Fir.Wasm.Function) : List Fir.Wasm.Instruction → Prop
  | [] => True
  | [.call (.declaration callee), .localSet result, .localGet returned, .ret] =>
      (callee == fn.name && (result.name == returned.name) && fn.results.size == 1) = true →
      ∀ resKind, fn.results = #[resKind] →
        findLocalKind? (fn.params.toList ++ fn.locals.toList) result = some resKind
  | ins :: rest =>
      (match ins with
        | .block _ body | .loop _ body => RoundTripMatch fn body
        | .ifElse thn els => RoundTripMatch fn thn ∧ RoundTripMatch fn els
        | _ => True) ∧ RoundTripMatch fn rest
termination_by xs => sizeOf xs

private def NoRet : List Fir.Wasm.Instruction → Prop
  | [] => True
  | ins :: rest =>
      ins ≠ .ret ∧
      (match ins with
        | .block _ body | .loop _ body => NoRet body
        | .ifElse thn els => NoRet thn ∧ NoRet els
        | _ => True) ∧
      NoRet rest
termination_by xs => sizeOf xs

private theorem noRet_nil : NoRet [] := by
  rw [NoRet.eq_def]; trivial

private theorem noRet_cons {ins : Fir.Wasm.Instruction} {rest : List Fir.Wasm.Instruction} :
    NoRet (ins :: rest) ↔
      ins ≠ .ret ∧
      (match ins with
        | .block _ body | .loop _ body => NoRet body
        | .ifElse thn els => NoRet thn ∧ NoRet els
        | _ => True) ∧
      NoRet rest := by
  rw [NoRet.eq_def]

private theorem roundTripMatch_nil (fn : Fir.Wasm.Function) : RoundTripMatch fn [] := by
  rw [RoundTripMatch.eq_def]; trivial

private theorem noRet_append {a b : List Fir.Wasm.Instruction}
    (ha : NoRet a) (hb : NoRet b) : NoRet (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons ins rest ih =>
      rw [List.cons_append, noRet_cons]
      rw [noRet_cons] at ha
      exact ⟨ha.1, ha.2.1, ih ha.2.2⟩

private theorem roundTripMatch_of_noRet {fn : Fir.Wasm.Function} {xs : List Fir.Wasm.Instruction}
    (h : NoRet xs) : RoundTripMatch fn xs := by
  cases xs with
  | nil => exact roundTripMatch_nil fn
  | cons ins rest =>
      by_cases hCase4 : ∃ c r r',
          ins = .call (.declaration c) ∧ rest = [.localSet r, .localGet r', .ret]
      · rcases hCase4 with ⟨c, r, r', rfl, rfl⟩
        simp [noRet_cons] at h
      · have hM : RoundTripMatch fn (ins :: rest) ↔
            (match ins with
              | .block _ body | .loop _ body => RoundTripMatch fn body
              | .ifElse thn els => RoundTripMatch fn thn ∧ RoundTripMatch fn els
              | _ => True) ∧ RoundTripMatch fn rest := by
          rw [RoundTripMatch.eq_def]
          split
          · rename_i hE; cases hE
          · rename_i c r r' hE; cases hE; exact False.elim (hCase4 ⟨c, r, r', rfl, rfl⟩)
          · rename_i i r _ hE; cases hE; cases ins <;> rfl
        rw [hM]
        rw [noRet_cons] at h
        refine ⟨?_, roundTripMatch_of_noRet h.2.2⟩
        cases ins with
        | block _ body => exact roundTripMatch_of_noRet h.2.1
        | loop _ body => exact roundTripMatch_of_noRet h.2.1
        | ifElse thn els => exact ⟨roundTripMatch_of_noRet h.2.1.1, roundTripMatch_of_noRet h.2.1.2⟩
        | _ => trivial
termination_by sizeOf xs

private theorem noRet_flatMap {α : Type} (xs : List α) (f : α → List Fir.Wasm.Instruction)
    (h : ∀ x ∈ xs, NoRet (f x)) : NoRet (xs.flatMap f) := by
  induction xs with
  | nil => exact noRet_nil
  | cons a rest ih =>
      rw [List.flatMap_cons]
      exact noRet_append (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem noTopLocalSet_append {a b : List Fir.Wasm.Instruction}
    (ha : ∀ r, .localSet r ∉ a) (hb : ∀ r, .localSet r ∉ b) :
    ∀ r, .localSet r ∉ a ++ b := fun r h =>
  (List.mem_append.mp h).elim (ha r) (hb r)

private theorem noRet_noTopLocalSet_compileArg {ctx : Fir.Wasm.Context}
    {a : LCNF.Arg .impure} {c : List Fir.Wasm.Instruction} {k : AbiKind}
    (hArg : compileArg ctx a = .ok (c, k)) :
    NoRet c ∧ ∀ r, .localSet r ∉ c := by
  cases a with
  | erased =>
      simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hArg
      rw [← hArg.1]; exact ⟨by simp [noRet_cons, noRet_nil], by simp⟩
  | type _ hN => nomatch hN
  | fvar fv =>
      unfold compileArg at hArg
      cases hLk : findLocalKind? ctx.localKinds fv with
      | none => simp [hLk] at hArg
      | some _ =>
          simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hArg
          rw [← hArg.1]; exact ⟨by simp [noRet_cons, noRet_nil], by simp⟩

private theorem noRet_noTopLocalSet_compileDeclarationArgument {ctx : Fir.Wasm.Context}
    {p : LCNF.Param .impure} {a : LCNF.Arg .impure}
    {c : List Fir.Wasm.Instruction} {k : AbiKind}
    (hCA : compileDeclarationArgument ctx p a = .ok (c, k)) :
    NoRet c ∧ ∀ r, .localSet r ∉ c := by
  unfold compileDeclarationArgument at hCA
  obtain ⟨⟨c0, a0⟩, hArg, hCA⟩ := bind_success hCA
  obtain ⟨optK, _, hCA⟩ := bind_success hCA
  cases optK with
  | none =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCA
      rw [← hCA.1]; exact ⟨by simp [noRet_cons, noRet_nil], by simp⟩
  | some _ =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCA
      rw [← hCA.1]
      exact noRet_noTopLocalSet_compileArg hArg

private theorem noRet_noTopLocalSet_compileArgs {ctx : Fir.Wasm.Context}
    {args : Array (LCNF.Arg .impure)} {code : List Fir.Wasm.Instruction} {kinds : Array AbiKind}
    (h : compileArgs ctx args = .ok (code, kinds)) :
    NoRet code ∧ ∀ r, .localSet r ∉ code := by
  unfold compileArgs at h
  rw [← Array.foldlM_toList] at h
  have go : ∀ (xs : List (LCNF.Arg .impure)) (acc out : List Fir.Wasm.Instruction × Array AbiKind),
      xs.foldlM (fun (ins, ks) a => do
        let (c, k) ← compileArg ctx a
        return (ins ++ c, ks.push k)) acc = .ok out →
      (NoRet acc.1 ∧ ∀ r, .localSet r ∉ acc.1) →
      (NoRet out.1 ∧ ∀ r, .localSet r ∉ out.1) := by
    intro xs
    induction xs with
    | nil => intro acc out hF hA; simp [pure, Except.pure] at hF; subst out; exact hA
    | cons a rest ih =>
        intro acc out hF hA
        rw [List.foldlM_cons] at hF
        obtain ⟨mid, hSt, hR⟩ := bind_success hF
        obtain ⟨⟨c, k⟩, hArg, hEq⟩ := bind_success hSt
        simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst mid
        have hC := noRet_noTopLocalSet_compileArg hArg
        exact ih _ out hR ⟨noRet_append hA.1 hC.1, noTopLocalSet_append hA.2 hC.2⟩
  exact go args.toList ([], #[]) (code, kinds) h ⟨noRet_nil, by simp⟩

private theorem noRet_noTopLocalSet_compileDeclarationArguments {ctx : Fir.Wasm.Context}
    {target : LCNF.Decl .impure} {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction} {kinds : Array AbiKind}
    (h : compileDeclarationArguments ctx target args = .ok (code, kinds)) :
    NoRet code ∧ ∀ r, .localSet r ∉ code := by
  unfold compileDeclarationArguments at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rw [← Array.foldlM_toList] at h
    have go : ∀ (pairs : List (Spec.Param × Spec.Arg))
        (acc out : List Fir.Wasm.Instruction × Array AbiKind),
        pairs.foldlM (fun (ins, ks) p => do
          let exp ← checkedDeclarationParamKind ctx.program target p.1
          let (c, act) ← compileDeclarationArgument ctx p.1 p.2
          unless act.leanCompatible exp do
            throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
          return (ins ++ c, ks.push act)) acc = .ok out →
        (NoRet acc.1 ∧ ∀ r, .localSet r ∉ acc.1) →
        (NoRet out.1 ∧ ∀ r, .localSet r ∉ out.1) := by
      intro pairs
      induction pairs with
      | nil => intro acc out hF hA; simp [pure, Except.pure] at hF; subst out; exact hA
      | cons pr rest ih =>
          intro acc out hF hA
          rw [List.foldlM_cons] at hF
          obtain ⟨mid, hSt, hR⟩ := bind_success hF
          obtain ⟨_, _, hSt⟩ := bind_success hSt
          obtain ⟨⟨c, act⟩, hCA, hSt⟩ := bind_success hSt
          dsimp only at hSt
          split at hSt
          · simp only [pure, Except.pure, Except.ok.injEq] at hSt; subst mid
            have hC := noRet_noTopLocalSet_compileDeclarationArgument hCA
            exact ih _ out hR ⟨noRet_append hA.1 hC.1, noTopLocalSet_append hA.2 hC.2⟩
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hSt
    exact go (target.params.zip args).toList ([], #[]) (code, kinds) h ⟨noRet_nil, by simp⟩

private theorem noRet_noTopLocalSet_compilePartialArguments {ctx : Fir.Wasm.Context}
    {target : LCNF.Decl .impure} {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction} {kinds : Array AbiKind}
    (h : compilePartialArguments ctx target args = .ok (code, kinds)) :
    NoRet code ∧ ∀ r, .localSet r ∉ code := by
  unfold compilePartialArguments at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · dsimp only at h
    obtain ⟨expectedKinds, _, h⟩ := bind_success h
    rw [← Array.foldlM_toList] at h
    have go : ∀ (triples : List ((LCNF.Param .impure × LCNF.Arg .impure) × AbiKind))
        (acc out : List Fir.Wasm.Instruction × Array AbiKind),
        triples.foldlM (fun (ins, ks) pair => do
          let (c, act) ← compilePartialArgument ctx pair.1.1 pair.2 pair.1.2
          return (ins ++ c, ks.push act)) acc = .ok out →
        (NoRet acc.1 ∧ ∀ r, .localSet r ∉ acc.1) →
        (NoRet out.1 ∧ ∀ r, .localSet r ∉ out.1) := by
      intro triples
      induction triples with
      | nil => intro acc out hF hA; simp [pure, Except.pure] at hF; subst out; exact hA
      | cons tr rest ih =>
          intro acc out hF hA
          rw [List.foldlM_cons] at hF
          obtain ⟨mid, hSt, hR⟩ := bind_success hF
          obtain ⟨⟨c, act⟩, hPA, hEq⟩ := bind_success hSt
          simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst mid
          have hC : NoRet c ∧ ∀ r, .localSet r ∉ c := by
            unfold compilePartialArgument at hPA
            obtain ⟨⟨c0, act0⟩, hDA, hPA⟩ := bind_success hPA
            dsimp only at hPA
            split at hPA
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hPA
            · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPA
              rw [← hPA.1]
              exact noRet_noTopLocalSet_compileDeclarationArgument hDA
          exact ih _ out hR ⟨noRet_append hA.1 hC.1, noTopLocalSet_append hA.2 hC.2⟩
    exact go (((target.params.extract 0 args.size).zip args).zip (expectedKinds.extract 0 args.size)).toList
      ([], #[]) (code, kinds) h ⟨noRet_nil, by simp⟩

private theorem noRet_passed {argCode : List Fir.Wasm.Instruction} (h : NoRet argCode)
    (kinds : List AbiKind) :
    NoRet ((argCode.zip kinds).map fun (instruction, kind) =>
      if kind == .erased then .i32Const .tobject 0 else instruction) := by
  induction argCode generalizing kinds with
  | nil => exact noRet_nil
  | cons i rest ih =>
    cases kinds with
    | nil => exact noRet_nil
    | cons k ks =>
      rw [noRet_cons] at h
      rw [List.zip_cons_cons, List.map_cons, noRet_cons]
      dsimp only
      split
      · exact ⟨by simp, trivial, ih h.2.2 ks⟩
      · exact ⟨h.1, h.2.1, ih h.2.2 ks⟩

private theorem noRet_compileClosureFallback (ctx : Fir.Wasm.Context)
    (declId closureId : FVarId) (rk : AbiKind)
    (argCode : List Fir.Wasm.Instruction) (argKinds : Array AbiKind) (hArg : NoRet argCode) :
    NoRet (compileClosureFallback ctx declId closureId rk argCode argKinds) := by
  unfold compileClosureFallback
  split
  · exact noRet_append (noRet_append (by simp [noRet_cons, noRet_nil]) (noRet_passed hArg _))
      (by simp [noRet_cons, noRet_nil])
  · simp [noRet_cons, noRet_nil]

private theorem noRet_compileClosureCandidateAt {declId closureId : FVarId} {rk : AbiKind}
    {argCode : List Fir.Wasm.Instruction} {argKinds paramKinds : Array AbiKind}
    {target : LCNF.Decl .impure} {fixed : Nat}
    {p : List Fir.Wasm.Instruction × List Fir.Wasm.Instruction} (hArg : NoRet argCode)
    (hOpt : compileClosureCandidateAt declId closureId rk argCode argKinds target paramKinds fixed =
      some p) :
    NoRet p.1 ∧ (∀ c, .call (.declaration c) ∉ p.1) ∧ NoRet p.2 := by
  unfold compileClosureCandidateAt at hOpt
  by_cases h1 : (fixed ≥ paramKinds.size || fixed + argKinds.size > paramKinds.size) = true
  · simp [h1] at hOpt
  · simp only [h1] at hOpt
    by_cases h2 : (!kindsLeanCompatible argKinds (paramKinds.extract fixed (fixed + argKinds.size))) = true
    · simp [h2] at hOpt
    · simp only [h2] at hOpt
      have hFieldsNoRet : NoRet (compileFixedClosureFields closureId target paramKinds.size
          fixed paramKinds ++ argCode) := by
        refine noRet_append ?_ hArg
        unfold compileFixedClosureFields
        apply noRet_flatMap
        intro idx _
        unfold compileFixedClosureField
        cases hAt : paramKinds[idx]? with
        | none => exact noRet_nil
        | some k => cases k <;> simp [noRet_cons, noRet_nil]
      by_cases h3 : fixed + argKinds.size < paramKinds.size
      · simp only [h3, ↓reduceIte] at hOpt
        by_cases h4 : (!rk.isObjectLike) = true
        · simp [h4] at hOpt
        · simp only [h4, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hOpt; subst p
          exact ⟨by simp [noRet_cons, noRet_nil], by simp,
            noRet_append hFieldsNoRet (by simp [noRet_cons, noRet_nil])⟩
      · simp only [h3, ↓reduceIte] at hOpt
        cases hEff : effectiveDeclarationResultKind? target with
        | none => simp [hEff, bind, Option.bind] at hOpt
        | some tr =>
            simp only [hEff, bind, Option.bind] at hOpt
            by_cases h4 : (!tr.leanCompatible rk) = true
            · simp [h4] at hOpt
            · simp only [h4, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hOpt; subst p
              exact ⟨by simp [noRet_cons, noRet_nil], by simp,
                noRet_append hFieldsNoRet (by simp [noRet_cons, noRet_nil])⟩

private theorem noRet_compileClosureDispatch (ctx : Fir.Wasm.Context)
    (declId closureId : FVarId) (rk : AbiKind)
    (argCode : List Fir.Wasm.Instruction) (argKinds : Array AbiKind) (hArg : NoRet argCode) :
    NoRet (compileClosureDispatch ctx declId closureId rk argCode argKinds) := by
  unfold compileClosureDispatch
  dsimp only
  have hChain : ∀ final cs, NoRet final → (∀ p ∈ cs, NoRet p.1 ∧ NoRet p.2) →
      NoRet (compileClosureCandidateChainFrom final cs) := by
    intro final cs hFinal
    induction cs with
    | nil => exact fun _ => hFinal
    | cons p rest ih =>
        intro hAll
        have hP := hAll p List.mem_cons_self
        have hR := ih (fun q hq => hAll q (List.mem_cons_of_mem _ hq))
        exact noRet_append hP.1 (noRet_cons.mpr ⟨by simp, ⟨hP.2, hR⟩, noRet_nil⟩)
  have hC := hChain _
    (ctx.closureTargets.toList.flatMap fun target =>
      compileClosureCandidatesForTarget ctx.program declId closureId rk argCode argKinds target)
    (noRet_compileClosureFallback ctx declId closureId rk argCode argKinds hArg)
    (by
    intro p hp
    simp only [List.mem_flatMap] at hp
    obtain ⟨target, _, hMem⟩ := hp
    unfold compileClosureCandidatesForTarget at hMem
    cases hPK : declarationParameterKinds? ctx.program target with
    | none => simp [hPK] at hMem
    | some paramKinds =>
        simp only [hPK] at hMem
        split at hMem
        · simp at hMem
        · simp only [List.mem_filterMap] at hMem
          obtain ⟨fixed, _, hOpt⟩ := hMem
          have hR := noRet_compileClosureCandidateAt hArg hOpt
          exact ⟨hR.1, hR.2.2⟩)
  exact noRet_append hC (by simp [noRet_cons, noRet_nil])

private theorem noRet_compileLetValue {ctx : Fir.Wasm.Context} {d : LCNF.LetDecl .impure}
    {valCode : List Fir.Wasm.Instruction}
    (h : compileLetValue ctx d = .ok valCode) :
    NoRet valCode ∧
    ∀ pfx callee, valCode = pfx ++ [.call (.declaration callee)] →
      ∃ args, d.value = .fap callee args := by
  unfold compileLetValue at h
  obtain ⟨rk, _, h⟩ := bind_success h
  cases hV : d.value with
  | lit l =>
      rw [hV] at h; dsimp only at h
      cases hAcc : rk.acceptsLiteral l with
      | false =>
          simp [hAcc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
          simp only [hAcc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst valCode
          cases l <;> refine ⟨by simp [compileLiteral, noRet_cons, noRet_nil],
            fun pfx callee hE => ?_⟩
          all_goals
            have hL := congrArg List.getLast? hE
            simp [compileLiteral] at hL
  | erased =>
      rw [hV] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
      exact ⟨by simp [noRet_cons, noRet_nil], fun pfx callee hE => by
        have hL := congrArg List.getLast? hE; simp at hL⟩
  | proj _ _ _ hN => nomatch hN
  | const _ _ _ hN => nomatch hN
  | fvar fv args =>
      rw [hV] at h
      obtain ⟨⟨fIns, _⟩, hGet, h⟩ := bind_success h
      obtain ⟨⟨argCode, argKinds⟩, hArgs, h⟩ := bind_success h
      have hFIns : fIns = .localGet fv := by
        unfold getLocal at hGet
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
      subst fIns
      dsimp only at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
        exact ⟨by simp [noRet_cons, noRet_nil], fun pfx callee hE => by
          have hL := congrArg List.getLast? hE; simp at hL⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
        have hD := noRet_compileClosureDispatch ctx d.fvarId fv rk argCode argKinds
          (noRet_noTopLocalSet_compileArgs hArgs).1
        refine ⟨hD, fun pfx callee hE => ?_⟩
        have hL := congrArg List.getLast? hE
        simp [compileClosureDispatch] at hL
  | ctor info args =>
      rw [hV] at h; dsimp only at h
      cases hFit : constructorTagFitsI32 info with
      | false =>
          simp [hFit, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
          simp only [hFit, ↓reduceIte] at h
          obtain ⟨⟨argCode, _⟩, hArgs, h⟩ := bind_success h
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
          have hA := noRet_noTopLocalSet_compileArgs hArgs
          exact ⟨noRet_append hA.1 (by simp [noRet_cons, noRet_nil]),
            fun pfx callee hE => by have hL := congrArg List.getLast? hE; simp at hL⟩
  | oproj idx fv =>
      rw [hV] at h
      obtain ⟨⟨obj, _⟩, hGet, h⟩ := bind_success h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
      have hObj : obj = .localGet fv := by
        unfold getLocal at hGet
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
      subst obj
      exact ⟨by simp [noRet_cons, noRet_nil], fun pfx callee hE => by
        have hL := congrArg List.getLast? hE; simp at hL⟩
  | uproj idx fv =>
      rw [hV] at h
      obtain ⟨⟨obj, _⟩, hGet, h⟩ := bind_success h
      dsimp only at h
      cases hUs : (rk == .usize) with
      | false =>
          simp [hUs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
          simp only [hUs, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst valCode
          have hObj : obj = .localGet fv := by
            unfold getLocal at hGet
            cases hLk : findLocalKind? ctx.localKinds fv with
            | none => simp [hLk] at hGet
            | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
          subst obj
          exact ⟨by simp [noRet_cons, noRet_nil], fun pfx callee hE => by
            have hL := congrArg List.getLast? hE; simp at hL⟩
  | sproj w off fv =>
      rw [hV] at h
      obtain ⟨⟨obj, _⟩, hGet, h⟩ := bind_success h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
      have hObj : obj = .localGet fv := by
        unfold getLocal at hGet
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
      subst obj
      exact ⟨by simp [noRet_cons, noRet_nil], fun pfx callee hE => by
        have hL := congrArg List.getLast? hE; simp at hL⟩
  | fap name args =>
      rw [hV] at h
      cases hFind : ctx.program.findDecl? name with
      | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at h
      | some target =>
          simp only [hFind] at h
          split at h
          · cases hEff : effectiveDeclarationResultKind? target with
            | none => simp [hEff, throw, throwThe, MonadExceptOf.throw] at h
            | some trk =>
                cases hIdx : ctx.cachedDeclarations.findIdx? (· == name) with
                | none => simp [hEff, hIdx, throw, throwThe, MonadExceptOf.throw] at h
                | some cIdx =>
                    simp only [hEff, hIdx, pure, Except.pure, Except.ok.injEq] at h; subst valCode
                    exact ⟨by simp [noRet_cons, noRet_nil], fun pfx callee hE => by
                      have hL := congrArg List.getLast? hE; simp at hL⟩
          · obtain ⟨⟨argCode, _⟩, hArgs, h⟩ := bind_success h
            simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
            have hA := noRet_noTopLocalSet_compileDeclarationArguments hArgs
            refine ⟨noRet_append hA.1 (by simp [noRet_cons, noRet_nil]),
              fun pfx callee hE => ?_⟩
            have hL := congrArg List.getLast? hE
            simp at hL
            exact ⟨args, hL ▸ rfl⟩
  | pap name args =>
      rw [hV] at h
      cases hFind : ctx.program.findDecl? name with
      | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at h
      | some target =>
          simp only [hFind] at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · obtain ⟨⟨argCode, _⟩, hArgs, h⟩ := bind_success h
            simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
            have hA := noRet_noTopLocalSet_compilePartialArguments hArgs
            exact ⟨noRet_append hA.1 (by simp [noRet_cons, noRet_nil]),
              fun pfx callee hE => by have hL := congrArg List.getLast? hE; simp at hL⟩
  | reset cnt fv =>
      rw [hV] at h
      obtain ⟨⟨obj, _⟩, hGet, h⟩ := bind_success h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
      have hObj : obj = .localGet fv := by
        unfold getLocal at hGet
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
      subst obj
      exact ⟨by simp [noRet_cons, noRet_nil], fun pfx callee hE => by
        have hL := congrArg List.getLast? hE; simp at hL⟩
  | reuse fv info upd args =>
      rw [hV] at h
      obtain ⟨⟨tok, _⟩, hGet, h⟩ := bind_success h
      obtain ⟨⟨argCode, argKinds⟩, hArgs, h⟩ := bind_success h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
      have hTok : tok = .localGet fv := by
        unfold getLocal at hGet
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
      subst tok
      have hA := noRet_noTopLocalSet_compileArgs hArgs
      refine ⟨?_, ?_⟩
      · rw [List.cons_append]
        exact noRet_cons.mpr ⟨by simp, trivial, noRet_append hA.1 (by simp [noRet_cons, noRet_nil])⟩
      · intro pfx callee hE
        have hE' : (Instruction.localGet fv :: argCode) ++
            [Instruction.call (CallTarget.runtime (RuntimeOp.reuse info upd argKinds rk))] =
            pfx ++ [Instruction.call (CallTarget.declaration callee)] := by
          simpa [List.cons_append] using hE
        have hL := congrArg List.getLast? hE'
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hL
        simp at hL
  | box ty fv =>
      rw [hV] at h
      obtain ⟨⟨sc, _⟩, hGet, h⟩ := bind_success h
      obtain ⟨_, _, h⟩ := bind_success h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
        have hSc : sc = .localGet fv := by
          unfold getLocal at hGet
          cases hLk : findLocalKind? ctx.localKinds fv with
          | none => simp [hLk] at hGet
          | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
        subst sc
        exact ⟨by simp [noRet_cons, noRet_nil], fun pfx callee hE => by
          have hL := congrArg List.getLast? hE; simp at hL⟩
  | unbox fv =>
      rw [hV] at h
      obtain ⟨⟨obj, _⟩, hGet, h⟩ := bind_success h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst valCode
      have hObj : obj = .localGet fv := by
        unfold getLocal at hGet
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
      subst obj
      exact ⟨by simp [noRet_cons, noRet_nil], fun pfx callee hE => by
        have hL := congrArg List.getLast? hE; simp at hL⟩
  | isShared fv =>
      rw [hV] at h
      obtain ⟨⟨obj, _⟩, hGet, h⟩ := bind_success h
      dsimp only at h
      cases hU8 : (rk == .uint8) with
      | false =>
          simp [hU8, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
          simp only [hU8, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst valCode
          have hObj : obj = .localGet fv := by
            unfold getLocal at hGet
            cases hLk : findLocalKind? ctx.localKinds fv with
            | none => simp [hLk] at hGet
            | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
          subst obj
          exact ⟨by simp [noRet_cons, noRet_nil], fun pfx callee hE => by
            have hL := congrArg List.getLast? hE; simp at hL⟩

private theorem roundTripMatch_cons {fn : Fir.Wasm.Function}
    {x : Fir.Wasm.Instruction} {ys : List Fir.Wasm.Instruction}
    (h4 : ∀ r r', x = .call (.declaration fn.name) → ys = [.localSet r, .localGet r', .ret] →
      ((r.name == r'.name) && fn.results.size == 1) = true →
      ∀ resKind, fn.results = #[resKind] →
        findLocalKind? (fn.params.toList ++ fn.locals.toList) r = some resKind)
    (hHead : match x with
      | .block _ body | .loop _ body => RoundTripMatch fn body
      | .ifElse thn els => RoundTripMatch fn thn ∧ RoundTripMatch fn els
      | _ => True)
    (hTail : RoundTripMatch fn ys) :
    RoundTripMatch fn (x :: ys) := by
  rw [RoundTripMatch.eq_def]
  cases x with
  | call tgt =>
      cases tgt with
      | runtime _ => exact ⟨trivial, hTail⟩
      | declaration callee =>
          cases ys with
          | nil => exact ⟨trivial, hTail⟩
          | cons y0 ys0 =>
              cases y0 with
              | localSet r =>
                  cases ys0 with
                  | nil => exact ⟨trivial, hTail⟩
                  | cons y1 ys1 =>
                      cases y1 with
                      | localGet r' =>
                          cases ys1 with
                          | nil => exact ⟨trivial, hTail⟩
                          | cons y2 ys2 =>
                              cases y2 with
                              | ret =>
                                  cases ys2 with
                                  | nil =>
                                      intro hCond resKind hRes
                                      have hCal : callee = fn.name := by
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                                        exact hCond.1.1
                                      subst hCal
                                      have hRest : ((r.name == r'.name) && fn.results.size == 1) = true := by
                                        simp only [Bool.and_eq_true] at hCond ⊢
                                        exact ⟨hCond.1.2, hCond.2⟩
                                      exact h4 r r' rfl rfl hRest resKind hRes
                                  | cons _ _ => exact ⟨trivial, hTail⟩
                              | _ => exact ⟨trivial, hTail⟩
                      | _ => exact ⟨trivial, hTail⟩
              | _ => exact ⟨trivial, hTail⟩
  | _ => exact ⟨hHead, hTail⟩

private theorem roundTripMatch_append_localSet {fn : Fir.Wasm.Function}
    {a b : List Fir.Wasm.Instruction} (hNoRet : NoRet a) (hSet : ∃ r t, b = .localSet r :: t)
    (hb : RoundTripMatch fn b)
    (hCross : ∀ pfx r r', a = pfx ++ [.call (.declaration fn.name)] →
      b = [.localSet r, .localGet r', .ret] →
      ((r.name == r'.name) && fn.results.size == 1) = true →
      ∀ resKind, fn.results = #[resKind] →
        findLocalKind? (fn.params.toList ++ fn.locals.toList) r = some resKind) :
    RoundTripMatch fn (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x rest ih =>
      rw [List.cons_append]
      rw [noRet_cons] at hNoRet
      refine roundTripMatch_cons ?_ ?_ ?_
      · intro r r' hX hEq hCond resKind hRes
        cases rest with
        | nil =>
            simp only [List.nil_append] at hEq
            exact hCross [] r r' (by simp [hX]) hEq hCond resKind hRes
        | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            obtain ⟨r0, t, rfl⟩ := hSet
            have hMem : Instruction.localSet r0 ∈ ys ++ .localSet r0 :: t := by simp
            rw [hEq.2] at hMem
            simp at hMem
      · cases x with
        | block _ body => exact roundTripMatch_of_noRet hNoRet.2.1
        | loop _ body => exact roundTripMatch_of_noRet hNoRet.2.1
        | ifElse thn els => exact ⟨roundTripMatch_of_noRet hNoRet.2.1.1, roundTripMatch_of_noRet hNoRet.2.1.2⟩
        | _ => trivial
      · exact ih hNoRet.2.2
          (fun pfx r r' hR => hCross (x :: pfx) r r' (by simp [hR]))

private theorem roundTripMatch_append_noDeclCall {fn : Fir.Wasm.Function}
    {a b : List Fir.Wasm.Instruction} (hNoRet : NoRet a)
    (hNoDecl : ∀ c, .call (.declaration c) ∉ a) (hb : RoundTripMatch fn b) :
    RoundTripMatch fn (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x rest ih =>
      rw [List.cons_append]
      rw [noRet_cons] at hNoRet
      refine roundTripMatch_cons ?_ ?_ ?_
      · intro _ _ hX
        exact False.elim (hNoDecl fn.name (by rw [hX]; exact List.mem_cons_self))
      · cases x with
        | block _ body => exact roundTripMatch_of_noRet hNoRet.2.1
        | loop _ body => exact roundTripMatch_of_noRet hNoRet.2.1
        | ifElse thn els => exact ⟨roundTripMatch_of_noRet hNoRet.2.1.1, roundTripMatch_of_noRet hNoRet.2.1.2⟩
        | _ => trivial
      · exact ih hNoRet.2.2 (fun c hM => hNoDecl c (List.mem_cons_of_mem _ hM))

private theorem findLocalKind?_of_selfFap_subCode
    {mod : Spec.Module} {decl : Spec.Decl} {declBody : Spec.Code} {fn : Fir.Wasm.Function}
    {d : LCNF.LetDecl .impure} {tail : Spec.Code} {args : Array Spec.Arg} {resKind : AbiKind}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hDeclMem : decl ∈ mod.program.decls)
    (hFindSelf : mod.program.findDecl? decl.name = some decl)
    (hDeclCode : decl.value = .code declBody)
    (hLowerDecl : lowerDeclWithClosureCandidates mod.program (cachedDeclarationNames mod.program)
      none decl = .ok (some fn))
    (hRes : fn.results = #[resKind])
    (hSub : SubCode (.let d tail) declBody)
    (hVal : d.value = .fap decl.name args) :
    findLocalKind? (fn.params.toList ++ fn.locals.toList) d.fvarId = some resKind := by
  obtain ⟨paramLocals, bodyLocals0, bodyLocals, _, results, hParams, hCollect, hRefine, _,
    hResShape, _, hFnParams, hResultsEq, hFnLocals, _⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_fields hDeclCode hLowerDecl
  unfold collectLocals at hCollect
  obtain ⟨insertions, hIns, hBody0Eq⟩ := bind_success hCollect
  simp only [pure, Except.pure, Except.ok.injEq] at hBody0Eq; subst bodyLocals0
  unfold refineNamedCallLocalKinds at hRefine
  obtain ⟨updates, hUpd, hBodyEq⟩ := bind_success hRefine
  simp only [pure, Except.pure, Except.ok.injEq] at hBodyEq; subst bodyLocals
  have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
    (Spec.checkModule_sound hChecked).typed.hygiene decl hDeclMem
  have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
  simp only [ImpureHygiene.declBinders, hDeclCode] at hBNU
  have hBodyHyg : ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders declBody) :=
    ImpureHygiene.BinderNamesUnique.right_of_append hBNU
  have hDInBody : d.fvarId ∈ ImpureHygiene.codeBinders declBody :=
    subCode_codeBinders_subset hSub d.fvarId (by simp [ImpureHygiene.codeBinders])
  have hDNotParam : ∀ p ∈ paramLocals.reverse, p.fst.name ≠ d.fvarId.name := by
    intro p hp hEq
    have hInP := addDeclarationParams_names_subset hParams p (List.mem_reverse.mp hp)
    obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hInP
    exact (List.pairwise_append.mp hBNU).2.2 q hq d.fvarId hDInBody (hqEq.trans hEq)
  have hBodyNd : ((applyEffectiveLocalKindUpdates
      (applyLocalKindInsertions [] insertions) updates).map (·.fst.name)).Nodup := by
    rw [applyEffectiveLocalKindUpdates_names]
    exact applyLocalKindInsertions_names_nodup [] insertions List.nodup_nil
  obtain ⟨cUpds, hCUpds, hSubUpds⟩ := subCode_collectEffectiveUpdates hSub hUpd
  unfold collectEffectiveLocalKindUpdates at hCUpds
  obtain ⟨effKind, hEffKind, hCUpds⟩ := bind_success hCUpds
  obtain ⟨_, _, hCUpdsEq⟩ := bind_success hCUpds
  simp only [pure, Except.pure, Except.ok.injEq] at hCUpdsEq
  have hMemUpd : (d.fvarId, effKind) ∈ updates :=
    hSubUpds (d.fvarId, effKind) (hCUpdsEq ▸ List.mem_cons_self)
  have hEffFound : findLocalKind?
      (applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] insertions) updates) d.fvarId =
      some effKind :=
    findLocalKind?_of_collected_effective_mem mod.program declBody [] insertions updates
      hIns hUpd hBodyHyg d.fvarId effKind hMemUpd
  have hEffEqRes : effKind = resKind := by
    unfold effectiveLetValueKind at hEffKind
    obtain ⟨declared, _, hEffKind⟩ := bind_success hEffKind
    simp only [hVal, hFindSelf] at hEffKind
    cases hAct : effectiveDeclarationResultKind? decl with
    | none => simp [hAct, throw, throwThe, MonadExceptOf.throw] at hEffKind
    | some actual =>
        simp only [hAct] at hEffKind
        split at hEffKind
        · simp only [pure, Except.pure, Except.ok.injEq] at hEffKind
          subst effKind
          simp only [hAct] at hResShape
          have hEq : #[actual] = #[resKind] := hResShape.symm.trans (hResultsEq.symm.trans hRes)
          exact (List.cons.inj (congrArg Array.toList hEq)).1
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hEffKind
  rw [hFnParams, hFnLocals]
  rw [findLocalKind?_append_of_avoids _ _ _ hDNotParam,
    findLocalKind?_reverse_of_nodup _ _ hBodyNd, hEffFound, hEffEqRes]

private theorem roundTripMatch_of_compileCodeCore
    {mod : Spec.Module} {decl : Spec.Decl} {declBody : Spec.Code} {fn : Fir.Wasm.Function}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hDeclMem : decl ∈ mod.program.decls)
    (hFindSelf : mod.program.findDecl? decl.name = some decl)
    (hDeclCode : decl.value = .code declBody)
    (hLowerDecl : lowerDeclWithClosureCandidates mod.program (cachedDeclarationNames mod.program)
      none decl = .ok (some fn))
    (hName : fn.name = decl.name)
    (ctx : Fir.Wasm.Context) (code : Spec.Code) (xs : List Fir.Wasm.Instruction)
    (hSub : SubCode code declBody)
    (hComp : compileCodeCore ctx code = some (.ok xs)) :
    RoundTripMatch fn xs := by
  match code with
  | .let d k =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨valCode, hVal, hComp⟩ := compileM_lift_bind_ok hComp
      obtain ⟨restCode, hRest, hEq⟩ := compileM_bind_ok hComp
      cases hEq
      have hV := noRet_compileLetValue hVal
      have hRec := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
        hLowerDecl hName ctx k restCode (.letTail hSub) hRest
      rw [List.append_assoc]
      refine roundTripMatch_append_localSet hV.1 ⟨_, _, rfl⟩ ?_ ?_
      · exact roundTripMatch_cons (fun _ _ hX => by cases hX) trivial hRec
      · intro pfx r r' hValEnd hTail _ resKind hRes
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hTail
        obtain ⟨hREq, _⟩ := hTail
        cases hREq
        obtain ⟨args, hFap⟩ := hV.2 pfx fn.name hValEnd
        rw [hName] at hFap
        exact findLocalKind?_of_selfFap_subCode hChecked hDeclMem hFindSelf hDeclCode
          hLowerDecl hRes hSub hFap
  | .fun _ _ hN => nomatch hN
  | .jp d k =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨entryCode, hEntry, hComp⟩ := compileM_bind_ok hComp
      obtain ⟨bodyCode, hBody, hEq⟩ := compileM_bind_ok hComp
      cases hEq
      have hRecE := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
        hLowerDecl hName _ k entryCode (.jpCont hSub) hEntry
      have _ : sizeOf d.value < sizeOf (LCNF.Code.jp d k) := by
        rcases d with ⟨a, b, c, t, v⟩
        rw [Fir.LeanIR.CoreBodies.funDecl_value_mk]
        simp; omega
      have hRecB := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
        hLowerDecl hName _ d.value bodyCode (.jpBody hSub) hBody
      exact roundTripMatch_cons (fun _ _ hX => by cases hX) hRecE hRecB
  | .jmp fv args =>
      rw [compileCodeCore.eq_def] at hComp
      have hJmp : compileJump ctx fv args = .ok xs := by
        change some (compileJump ctx fv args) = some (.ok xs) at hComp
        exact Option.some.inj hComp
      have hNoRetJmp : NoRet xs := by
        unfold compileJump at hJmp
        cases hJP : findJoinPoint? ctx.joins fv with
        | none => simp [hJP, throw, throwThe, MonadExceptOf.throw] at hJmp
        | some jpDecl =>
            simp only [hJP] at hJmp
            split at hJmp
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hJmp
            · obtain ⟨argCode, hFold, hEq⟩ := bind_success hJmp
              simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst xs
              have hNoRetFold : NoRet argCode := by
                rw [← Array.foldlM_toList] at hFold
                have go : ∀ (pairs : List (LCNF.Param .impure × LCNF.Arg .impure))
                    (acc out : List Fir.Wasm.Instruction),
                    NoRet acc →
                    pairs.foldlM (init := acc) (fun instructions pair => do
                      let expected ← checkedJoinParamKind jpDecl pair.fst
                      let (argument, actual) ←
                        match pair.snd, expected with
                        | .erased, .object =>
                            pure ([Fir.Wasm.Instruction.i32Const AbiKind.object 0], AbiKind.object)
                        | arg@(.fvar fvarId), .object => do
                            let compiled@(_, actual) ← compileArg ctx arg
                            if actual == AbiKind.tobject && guardedObjectJoinParam jpDecl pair.fst then
                              pure ([Fir.Wasm.Instruction.localGetObject fvarId], AbiKind.object)
                            else
                              pure compiled
                        | arg, _ => compileArg ctx arg
                      unless actual.leanCompatible expected do
                        throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
                      return instructions ++ argument) = .ok out →
                    NoRet out := by
                  intro pairs
                  induction pairs with
                  | nil =>
                      intro acc out hA hF
                      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
                      rw [← hF]; exact hA
                  | cons pr rest ih =>
                      intro acc out hA hF
                      simp only [List.foldlM_cons] at hF
                      obtain ⟨acc', hStep, hRest⟩ := bind_success hF
                      obtain ⟨expected, _, hStep⟩ := bind_success hStep
                      have hArgStep : ∃ argC, NoRet argC ∧ acc' = acc ++ argC := by
                        rcases pr with ⟨p0, a⟩
                        dsimp only at hStep
                        have hClose : ∀ (argC : List Fir.Wasm.Instruction) (actual : AbiKind),
                            NoRet argC →
                            (if actual.leanCompatible expected = true then pure (acc ++ argC)
                              else do
                                throw (CompileError.malformed
                                  "jump argument is not Lean-compatible with its join parameter ABI")
                                pure (acc ++ argC)) = (Except.ok acc' : Except CompileError (List Fir.Wasm.Instruction)) →
                            ∃ argC', NoRet argC' ∧ acc' = acc ++ argC' := by
                          intro argC actual hNR hIf
                          split at hIf
                          · simp only [pure, Except.pure, Except.ok.injEq] at hIf
                            exact ⟨argC, hNR, hIf.symm⟩
                          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hIf
                        cases a with
                        | type _ hN => nomatch hN
                        | erased =>
                            cases expected with
                            | object =>
                                dsimp only [bind, Except.bind, pure, Except.pure] at hStep
                                exact hClose _ _ (by simp [noRet_cons, noRet_nil]) hStep
                            | _ =>
                                obtain ⟨⟨argC, actual⟩, hCA, hStep⟩ := bind_success hStep
                                exact hClose argC actual (noRet_noTopLocalSet_compileArg hCA).1 hStep
                        | fvar fv' =>
                            cases expected with
                            | object =>
                                obtain ⟨⟨argC, actual⟩, hCA, hStep⟩ := bind_success hStep
                                split at hStep
                                · dsimp only [bind, Except.bind, pure, Except.pure] at hStep
                                  exact hClose _ _ (by simp [noRet_cons, noRet_nil]) hStep
                                · dsimp only [bind, Except.bind, pure, Except.pure] at hStep
                                  exact hClose argC actual (noRet_noTopLocalSet_compileArg hCA).1 hStep
                            | _ =>
                                obtain ⟨⟨argC, actual⟩, hCA, hStep⟩ := bind_success hStep
                                exact hClose argC actual (noRet_noTopLocalSet_compileArg hCA).1 hStep
                      obtain ⟨argC, hArgNoRet, rfl⟩ := hArgStep
                      exact ih _ out (noRet_append hA hArgNoRet) hRest
                exact go (jpDecl.params.zip args).toList [] argCode noRet_nil hFold
              refine noRet_append (noRet_append hNoRetFold ?_) (by simp [noRet_cons, noRet_nil])
              clear hFold hNoRetFold
              induction jpDecl.params.toList.reverse with
              | nil => exact noRet_nil
              | cons _ _ ih => exact noRet_cons.mpr ⟨by simp, trivial, ih⟩
      exact roundTripMatch_of_noRet hNoRetJmp
  | .cases cs =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨fbCode, hFb, hChain⟩ := compileM_bind_ok hComp
      have hRecFb : RoundTripMatch fn fbCode := by
        have goFb : ∀ (alts : List (LCNF.Alt .impure)) (code' : List Fir.Wasm.Instruction),
            (∀ a ∈ alts, a ∈ cs.alts.toList) →
            compileCaseFallbackWithM (compileCodeCore ctx) alts = some (.ok code') →
            RoundTripMatch fn code' := by
          intro alts
          induction alts with
          | nil =>
              intro code' _ hF
              simp only [compileCaseFallbackWithM] at hF
              cases hF
              exact roundTripMatch_of_noRet (by simp [noRet_cons, noRet_nil])
          | cons a rest ih =>
              intro code' hMem hF
              cases a with
              | default k =>
                  simp only [compileCaseFallbackWithM] at hF
                  have _ : sizeOf k < sizeOf (LCNF.Code.cases cs) := by
                    have := sizeOf_alt_lt_cases cs (hMem _ List.mem_cons_self)
                    simp at this ⊢; omega
                  exact roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
                    hLowerDecl hName ctx k code'
                    (Fir.LeanIR.CoreBodies.alt_getCode_default k ▸
                      .casesAlt (hMem _ List.mem_cons_self) hSub) hF
              | alt _ _ _ =>
                  simp only [compileCaseFallbackWithM] at hF
                  exact ih code' (fun x hx => hMem x (List.mem_cons_of_mem _ hx)) hF
              | ctorAlt _ _ =>
                  simp only [compileCaseFallbackWithM] at hF
                  exact ih code' (fun x hx => hMem x (List.mem_cons_of_mem _ hx)) hF
        exact goFb cs.alts.toList fbCode (fun _ h => h) hFb
      have goChain : ∀ (alts : List (LCNF.Alt .impure)) (code' : List Fir.Wasm.Instruction),
          (∀ a ∈ alts, a ∈ cs.alts.toList) →
          compileCaseChainWithM (compileCodeCore ctx)
            (caseDiscriminatorMode ctx cs.discr) cs.discr alts fbCode = some (.ok code') →
          RoundTripMatch fn code' := by
        intro alts
        induction alts with
        | nil =>
            intro code' _ hC
            simp only [compileCaseChainWithM] at hC
            cases hC; exact hRecFb
        | cons a rest ih =>
            intro code' hMem hC
            cases a with
            | default _ =>
                simp only [compileCaseChainWithM] at hC
                exact ih code' (fun x hx => hMem x (List.mem_cons_of_mem _ hx)) hC
            | alt _ _ _ hN => nomatch hN
            | ctorAlt info k =>
                simp only [compileCaseChainWithM] at hC
                cases hFits : caseConstructorTagFits (caseDiscriminatorMode ctx cs.discr) info with
                | false =>
                    simp only [hFits, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
                      MonadExceptOf.throw, MonadExcept.throw, bind, ExceptT.bind, ExceptT.mk,
                      Option.bind] at hC
                    cases hC
                | true =>
                    simp only [hFits, ↓reduceIte] at hC
                    obtain ⟨thnCode, hThn, hC⟩ := compileM_bind_ok hC
                    obtain ⟨elsCode, hEls, hEq⟩ := compileM_bind_ok hC
                    cases hEq
                    have _ : sizeOf k < sizeOf (LCNF.Code.cases cs) := by
                      have := sizeOf_alt_lt_cases cs (hMem _ List.mem_cons_self)
                      simp at this ⊢; omega
                    have hRThn := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf
                      hDeclCode hLowerDecl hName ctx k thnCode
                      (Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt _ k _ ▸
                        .casesAlt (hMem _ List.mem_cons_self) hSub) hThn
                    have hREls := ih elsCode (fun x hx => hMem x (List.mem_cons_of_mem _ hx)) hEls
                    cases caseDiscriminatorMode ctx cs.discr with
                    | scalarUInt8 =>
                        simp only [caseTagTest, caseTagEq, List.cons_append, List.nil_append]
                        refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
                        refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
                        refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
                        exact roundTripMatch_cons (fun _ _ hX => by cases hX) ⟨hRThn, hREls⟩ (roundTripMatch_nil fn)
                    | objectTag =>
                        simp only [caseTagTest, caseTagEq, List.cons_append, List.nil_append]
                        refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
                        refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
                        refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
                        refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
                        exact roundTripMatch_cons (fun _ _ hX => by cases hX) ⟨hRThn, hREls⟩ (roundTripMatch_nil fn)
      exact goChain cs.alts.toList xs (fun _ h => h) hChain
  | .return fv =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨⟨vIns, _⟩, hGet, hEq⟩ := compileM_lift_bind_ok hComp
      cases hEq
      have hV : vIns = .localGet fv := by
        unfold getLocal at hGet
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
      subst vIns; simp [RoundTripMatch]
  | .unreach _ =>
      rw [compileCodeCore.eq_def] at hComp
      cases hComp; simp [RoundTripMatch]
  | .oset fv idx arg k =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨⟨obj, _⟩, hGet, hComp⟩ := compileM_lift_bind_ok hComp
      obtain ⟨⟨fld, _⟩, hArg, hComp⟩ := compileM_lift_bind_ok hComp
      obtain ⟨restCode, hRest, hEq⟩ := compileM_bind_ok hComp
      cases hEq
      have hObj : obj = .localGet fv := by
        unfold getLocal at hGet
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
      subst obj
      have hFld : NoRet fld ∧ ∀ c, .call (.declaration c) ∉ fld := by
        cases arg with
        | erased =>
            simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hArg
            rw [← hArg.1]; exact ⟨by simp [noRet_cons, noRet_nil], by simp⟩
        | type _ hN => nomatch hN
        | fvar fv' =>
            unfold compileArg at hArg
            cases hLk : findLocalKind? ctx.localKinds fv' with
            | none => simp [hLk] at hArg
            | some _ =>
                simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hArg
                rw [← hArg.1]; exact ⟨by simp [noRet_cons, noRet_nil], by simp⟩
      have hRec := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
        hLowerDecl hName ctx k restCode (.osetTail hSub) hRest
      refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
      change RoundTripMatch fn ((fld ++ _) ++ restCode)
      rw [List.append_assoc]
      exact roundTripMatch_append_noDeclCall hFld.1 hFld.2
        (roundTripMatch_cons (fun _ _ hX => by cases hX) trivial hRec)
  | .uset fv idx fld k =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨⟨obj, _⟩, hGet1, hComp⟩ := compileM_lift_bind_ok hComp
      obtain ⟨⟨val, _⟩, hGet2, hComp⟩ := compileM_lift_bind_ok hComp
      obtain ⟨restCode, hRest, hEq⟩ := compileM_bind_ok hComp
      cases hEq
      have hObj : obj = .localGet fv := by
        unfold getLocal at hGet1
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet1
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet1; exact hGet1.1.symm
      have hVal : val = .localGet fld := by
        unfold getLocal at hGet2
        cases hLk : findLocalKind? ctx.localKinds fld with
        | none => simp [hLk] at hGet2
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet2; exact hGet2.1.symm
      subst obj; subst val
      have hRec := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
        hLowerDecl hName ctx k restCode (.usetTail hSub) hRest
      refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
      refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
      exact roundTripMatch_cons (fun _ _ hX => by cases hX) trivial hRec
  | .sset fv w off fld _ k =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨⟨obj, _⟩, hGet1, hComp⟩ := compileM_lift_bind_ok hComp
      obtain ⟨⟨val, _⟩, hGet2, hComp⟩ := compileM_lift_bind_ok hComp
      obtain ⟨restCode, hRest, hEq⟩ := compileM_bind_ok hComp
      cases hEq
      have hObj : obj = .localGet fv := by
        unfold getLocal at hGet1
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet1
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet1; exact hGet1.1.symm
      have hVal : val = .localGet fld := by
        unfold getLocal at hGet2
        cases hLk : findLocalKind? ctx.localKinds fld with
        | none => simp [hLk] at hGet2
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet2; exact hGet2.1.symm
      subst obj; subst val
      have hRec := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
        hLowerDecl hName ctx k restCode (.ssetTail hSub) hRest
      refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
      refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
      exact roundTripMatch_cons (fun _ _ hX => by cases hX) trivial hRec
  | .setTag fv tag k =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨⟨obj, _⟩, hGet, hComp⟩ := compileM_lift_bind_ok hComp
      obtain ⟨restCode, hRest, hEq⟩ := compileM_bind_ok hComp
      cases hEq
      have hObj : obj = .localGet fv := by
        unfold getLocal at hGet
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
      subst obj
      have hRec := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
        hLowerDecl hName ctx k restCode (.setTagTail hSub) hRest
      refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
      exact roundTripMatch_cons (fun _ _ hX => by cases hX) trivial hRec
  | .inc fv nCnt check pers k =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨restCode, hRest, hComp⟩ := compileM_bind_ok hComp
      have hRec := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
        hLowerDecl hName ctx k restCode (.incTail hSub) hRest
      cases pers with
      | true =>
          simp only [↓reduceIte] at hComp
          cases hComp; exact hRec
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hComp
          obtain ⟨⟨obj, _⟩, hGet, hEq⟩ := compileM_lift_bind_ok hComp
          cases hEq
          have hObj : obj = .localGet fv := by
            unfold getLocal at hGet
            cases hLk : findLocalKind? ctx.localKinds fv with
            | none => simp [hLk] at hGet
            | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
          subst obj
          refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
          exact roundTripMatch_cons (fun _ _ hX => by cases hX) trivial hRec
  | .dec fv nCnt check pers _ k =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨restCode, hRest, hComp⟩ := compileM_bind_ok hComp
      have hRec := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
        hLowerDecl hName ctx k restCode (.decTail hSub) hRest
      cases pers with
      | true =>
          simp only [↓reduceIte] at hComp
          cases hComp; exact hRec
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hComp
          obtain ⟨⟨obj, _⟩, hGet, hEq⟩ := compileM_lift_bind_ok hComp
          cases hEq
          have hObj : obj = .localGet fv := by
            unfold getLocal at hGet
            cases hLk : findLocalKind? ctx.localKinds fv with
            | none => simp [hLk] at hGet
            | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
          subst obj
          refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
          exact roundTripMatch_cons (fun _ _ hX => by cases hX) trivial hRec
  | .del fv k =>
      rw [compileCodeCore.eq_def] at hComp
      obtain ⟨⟨obj, _⟩, hGet, hComp⟩ := compileM_lift_bind_ok hComp
      obtain ⟨restCode, hRest, hEq⟩ := compileM_bind_ok hComp
      cases hEq
      have hObj : obj = .localGet fv := by
        unfold getLocal at hGet
        cases hLk : findLocalKind? ctx.localKinds fv with
        | none => simp [hLk] at hGet
        | some _ => simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hGet; exact hGet.1.symm
      subst obj
      have hRec := roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDeclCode
        hLowerDecl hName ctx k restCode (.delTail hSub) hRest
      refine roundTripMatch_cons (fun _ _ hX => by cases hX) trivial ?_
      exact roundTripMatch_cons (fun _ _ hX => by cases hX) trivial hRec
termination_by sizeOf code

private theorem checkInstructions_no_unknown_declCall
    {ctx : Fir.Wasm.CheckContext} {callee : Name}
    (hNoSig : ctx.callSignature? (.declaration callee) = none) :
    ∀ (xs : List Fir.Wasm.Instruction) (stk : Option OperandStack) (fl : Flow),
      checkInstructions ctx stk xs = .ok fl →
      ∀ (fn : Fir.Wasm.Function), fn.name = callee →
        containsDirectSelfTailCall fn xs = false := by
  intro xs
  cases xs with
  | nil => intro _ _ _ _ _; rfl
  | cons ins rest =>
      by_cases hCase2 : ∃ c, ins = .call (.declaration c) ∧ rest = [.ret]
      · rcases hCase2 with ⟨c, rfl, rfl⟩
        intro stk fl hChk fn hNm
        obtain ⟨f1, _, hC1, _, _⟩ := checkInstructions_cons_ok hChk
        by_cases hEq : (c == fn.name) = true
        · exfalso
          have hC : c = callee := (beq_iff_eq.mp hEq).trans hNm
          subst hC
          simp [checkInstruction, hNoSig, throw, throwThe, MonadExceptOf.throw] at hC1
        · simp [containsDirectSelfTailCall, hEq]
      · by_cases hCase4 : ∃ c r r',
            ins = .call (.declaration c) ∧ rest = [.localSet r, .localGet r', .ret]
        · rcases hCase4 with ⟨c, r, r', rfl, rfl⟩
          intro stk fl hChk fn hNm
          obtain ⟨f1, _, hC1, _, _⟩ := checkInstructions_cons_ok hChk
          by_cases hEq : (c == fn.name) = true
          · exfalso
            have hC : c = callee := (beq_iff_eq.mp hEq).trans hNm
            subst hC
            simp [checkInstruction, hNoSig, throw, throwThe, MonadExceptOf.throw] at hC1
          · simp [containsDirectSelfTailCall, hEq]
        · intro stk fl hChk fn hNm
          obtain ⟨f1, f2, hC1, hC2, _⟩ := checkInstructions_cons_ok hChk
          have hSplit : containsDirectSelfTailCall fn (ins :: rest) =
              (instructionContainsDirectSelfTailCall fn ins || containsDirectSelfTailCall fn rest) := by
            rw [containsDirectSelfTailCall.eq_def]
            split
            · rename_i c hE; cases hE; exact False.elim (hCase2 ⟨c, rfl, rfl⟩)
            · rename_i c r r' hE; cases hE; exact False.elim (hCase4 ⟨c, r, r', rfl, rfl⟩)
            · rename_i i r _ _ hE; cases hE; rfl
            · rename_i hE; cases hE
          rw [hSplit, checkInstructions_no_unknown_declCall hNoSig rest f1.fallthrough f2 hC2 fn hNm,
            Bool.or_false]
          cases ins with
          | block lbl body =>
              unfold checkInstruction at hC1
              obtain ⟨flB, hCB, _⟩ := bind_success hC1
              exact checkInstructions_no_unknown_declCall (ctx := { ctx with labels := _ })
                (by simpa [CheckContext.callSignature?] using hNoSig) body stk flB hCB fn hNm
          | loop lbl body =>
              unfold checkInstruction at hC1
              obtain ⟨flB, hCB, _⟩ := bind_success hC1
              exact checkInstructions_no_unknown_declCall (ctx := { ctx with labels := _ })
                (by simpa [CheckContext.callSignature?] using hNoSig) body stk flB hCB fn hNm
          | ifElse thn els =>
              unfold checkInstruction at hC1
              obtain ⟨bIn, _, hC1⟩ := bind_success hC1
              obtain ⟨flT, hCT, hC1⟩ := bind_success hC1
              obtain ⟨flE, hCE, _⟩ := bind_success hC1
              simp [instructionContainsDirectSelfTailCall,
                checkInstructions_no_unknown_declCall (ctx := { ctx with labels := _ })
                  (by simpa [CheckContext.callSignature?] using hNoSig) thn bIn flT hCT fn hNm,
                checkInstructions_no_unknown_declCall (ctx := { ctx with labels := _ })
                  (by simpa [CheckContext.callSignature?] using hNoSig) els bIn flE hCE fn hNm]
          | _ => rfl
termination_by xs => sizeOf xs

private theorem noRet_applyCandidateAt {n : Nat} {target : LCNF.Decl .impure}
    {paramKinds : Array AbiKind} {fixed : Nat}
    {p : List Fir.Wasm.Instruction × List Fir.Wasm.Instruction}
    (row : applyCandidateAt n target paramKinds fixed = some p) :
    NoRet p.1 ∧ (∀ c, .call (.declaration c) ∉ p.1) ∧ NoRet p.2 := by
  have flat : ∀ {expected code kinds}, applyArguments expected = some (code, kinds) →
      NoRet code := by
    intro expected code kinds made
    have all := fun i => applyArguments_mem (i := i) made
    clear made row
    induction code with
    | nil => exact noRet_nil
    | cons i rest ih =>
      rw [noRet_cons]
      have rest' := ih fun j mem => all j (List.mem_cons_of_mem _ mem)
      rcases all i List.mem_cons_self with rfl | ⟨_, rfl⟩ <;> exact ⟨by simp, trivial, rest'⟩
  have gets : ∀ l : List Nat, NoRet (l.map fun i => .localGet (applyArgId (min n (paramKinds.size - fixed) + i))) := by
    intro l
    induction l with
    | nil => exact noRet_nil
    | cons _ _ ih => exact noRet_cons.mpr ⟨by simp, trivial, ih⟩
  unfold applyCandidateAt at row
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at row
  obtain ⟨⟨code, kinds⟩, arguments, row⟩ := row
  have hArg := flat arguments
  dsimp only at row
  have excess : NoRet (applyExcess n (min n (paramKinds.size - fixed))) :=
    noRet_append (noRet_append (by simp [noRet_cons, noRet_nil]) (gets _)) (by simp [noRet_cons, noRet_nil])
  split at row
  · obtain ⟨⟨matcher, body⟩, made, ok⟩ := Option.bind_eq_some_iff.mp row
    have h := noRet_compileClosureCandidateAt hArg made
    have full : NoRet (body ++ [.i32Const .tobject 0, .localSet applyResultId]) :=
      noRet_append h.2.2 (by simp [noRet_cons, noRet_nil])
    dsimp only at ok
    split at ok
    · cases ok; exact ⟨h.1, h.2.1, noRet_append full excess⟩
    · cases ok; exact ⟨h.1, h.2.1, full⟩
  · obtain ⟨⟨matcher, body⟩, made, ok⟩ := Option.bind_eq_some_iff.mp row
    have h := noRet_compileClosureCandidateAt hArg made
    dsimp only at ok
    split at ok
    · cases ok; exact ⟨h.1, h.2.1, noRet_append h.2.2 excess⟩
    · cases ok; exact h

/-- An apply function returns only at its end, after a branch and not after a call. -/
private theorem roundTripMatch_applyFunction (fn : Fir.Wasm.Function)
    (program : Fir.LeanIR.ImpureProgram) (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    RoundTripMatch fn (applyFunction program targets n).body := by
  have rows : ∀ p ∈ applyCandidates program targets n,
      NoRet p.1 ∧ (∀ c, .call (.declaration c) ∉ p.1) ∧ NoRet p.2 := by
    intro p mem
    obtain ⟨d, _, mem⟩ := List.mem_flatMap.mp mem
    split at mem
    · cases mem
    · obtain ⟨_, _, row⟩ := List.mem_filterMap.mp mem
      exact noRet_applyCandidateAt row
  have chain : ∀ cs, (∀ p ∈ cs, NoRet p.1 ∧ (∀ c, .call (.declaration c) ∉ p.1) ∧ NoRet p.2) →
      NoRet (compileClosureCandidateChain cs) ∧
        ∀ c, .call (.declaration c) ∉ compileClosureCandidateChain cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => ⟨by simp [compileClosureCandidateChain, noRet_cons, noRet_nil],
        by simp [compileClosureCandidateChain]⟩
    | cons p rest ih =>
      intro all
      have hP := all p List.mem_cons_self
      have hR := ih fun q mem => all q (List.mem_cons_of_mem _ mem)
      refine ⟨noRet_append hP.1 (noRet_cons.mpr ⟨by simp, ⟨hP.2.2, hR.1⟩, noRet_nil⟩), ?_⟩
      intro c mem
      rcases List.mem_append.mp mem with mem | mem
      · exact hP.2.1 c mem
      · simp at mem
  have h := chain _ rows
  refine roundTripMatch_append_noDeclCall h.1 h.2 ?_
  exact roundTripMatch_cons (fun _ _ hX => by cases hX) trivial
    (roundTripMatch_cons (fun _ _ hX => by cases hX) trivial (roundTripMatch_nil fn))

private theorem roundTripMatch_of_routed_fn
    {mod : Spec.Module} {entries : Array Name} {m n : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValidM : validateModule m = .ok ())
    (hValidN : validateModule n = .ok ())
    (hRouted : route m entries = .ok n)
    (hFnMem : fn ∈ n.functions)
    (hHasTail : containsDirectSelfTailCall fn fn.body = true) :
    RoundTripMatch fn fn.body := by
  obtain ⟨img, _⟩ := route_image hValidM hRouted
  obtain ⟨j, hj, hAtJ⟩ := Array.mem_iff_getElem.mp hFnMem
  have hRow := img.row j hj
  cases hPRow : (plan m entries).row j with
  | cached s aliasName =>
      exfalso
      rw [hPRow] at hRow
      have hBodyEq : fn.body = loadBody s.name s.slot s.kind aliasName := by
        rw [← hAtJ]
        have hBang : n.functions[j]! = n.functions[j] := getElem!_pos n.functions j hj
        rw [← hBang, hRow]; rfl
      rw [hBodyEq] at hHasTail
      simp [loadBody, containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] at hHasTail
  | original origIdx =>
      rw [hPRow] at hRow
      have hValidRow := img.valid j hj
      rw [hPRow] at hValidRow
      have hOrigLt : origIdx < m.functions.size := hValidRow
      have hOrigMem : m.functions[origIdx] ∈ m.functions := Array.getElem_mem hOrigLt
      have hRTM : m.functions[origIdx].name = fn.name →
          RoundTripMatch m.functions[origIdx] m.functions[origIdx].body := by
        intro _
        rcases Fir.Compiler.Coverage.lower_success_function_source hLower hOrigMem with
          ⟨decl, hDeclMem, hLowerD'⟩ | ⟨k, hApply, _⟩
        · cases hDV : decl.value with
          | extern _ => simp [lowerDeclWithClosureCandidates, hDV, pure, Except.pure] at hLowerD'
          | code declBody =>
              obtain ⟨params, _, refined, bodyIns, _, _, _, _, hComp, _, hNameM, hParamsM, hResM,
                hLocalsM, hBodyM⟩ :=
                Fir.Compiler.Coverage.lowerDecl_code_success_fields hDV hLowerD'
              have hFindSelf : mod.program.findDecl? decl.name = some decl :=
                findDecl_of_nameUnique_mem (Spec.checkModule_sound hChecked).typed.names hDeclMem rfl
              rw [hBodyM]
              exact roundTripMatch_of_compileCodeCore hChecked hDeclMem hFindSelf hDV hLowerD'
                hNameM _ declBody bodyIns (.refl declBody) (finishCompileResult_eq_ok_iff.mp hComp)
        · rw [hApply]
          exact roundTripMatch_applyFunction _ _ _ _
      have hBangN : n.functions[j]! = fn := by rw [getElem!_pos n.functions j hj, hAtJ]
      have hBangM : m.functions[origIdx]! = m.functions[origIdx] :=
        getElem!_pos m.functions origIdx hOrigLt
      have hFnEq : fn = { m.functions[origIdx] with name := fn.name } := by
        rw [← hBangN, hRow, Row.symbolic, hBangM]
      by_cases hNmEq : fn.name = m.functions[origIdx].name
      · have hFullEq : fn = m.functions[origIdx] := by
          rw [hFnEq, hNmEq]
        rw [hFullEq]; exact hRTM (congrArg _ hFullEq.symm)
      · exfalso
        have hGe : m.functions.size ≤ j := by
          by_contra hLt
          have hLt' : j < m.functions.size := Nat.lt_of_not_le hLt
          have hSh := shallowPlan_plan m entries
          rcases hSh.2 j hLt' with hOrigJ | ⟨_, _, hC, _⟩
          · rw [hOrigJ] at hPRow; cases hPRow
            have hNName : n.functions[j]!.name = m.functions[j]!.name := img.stable.names j hLt'
            rw [hBangN, hBangM] at hNName
            exact hNmEq hNName
          · rw [hC] at hPRow; cases hPRow
        have hDeclNdN := declarationNames_nodup hValidN
        rw [Array.toList_append, Array.toList_filterMap, Array.toList_map,
          List.nodup_append] at hDeclNdN
        have hInFnN : fn.name ∈ n.functions.toList.map (·.name) :=
          List.mem_map.mpr ⟨fn, Array.mem_toList_iff.mpr hFnMem, rfl⟩
        have hNoImpM : m.imports.find? (fun imp => imp.declaration? == some fn.name) = none := by
          rw [Array.find?_eq_none]
          intro imp hImpMem
          by_contra hT
          have hEqI : imp.declaration? = some fn.name := by simpa using hT
          have hImpInN : imp ∈ n.imports := by rw [img.stable.imports]; exact hImpMem
          have hInImpN : fn.name ∈ n.imports.toList.filterMap (·.declaration?) :=
            List.mem_filterMap.mpr ⟨imp, Array.mem_toList_iff.mpr hImpInN, hEqI⟩
          exact hDeclNdN.2.2 fn.name hInImpN fn.name hInFnN rfl
        have hNoFnM : m.functions.find? (·.name == fn.name) = none := by
          rw [Array.find?_eq_none]
          intro g hg
          by_contra hT
          have hEqG : g.name = fn.name := by simpa using hT
          obtain ⟨k, hk, hAtK⟩ := Array.mem_iff_getElem.mp hg
          have hKLtN : k < n.functions.size := Nat.lt_of_lt_of_le hk img.stable.size
          have hNameK : n.functions[k]!.name = fn.name := by
            rw [img.stable.names k hk, getElem!_pos m.functions k hk, hAtK, hEqG]
          have hLenK : k < (n.functions.toList.map (·.name)).length := by simpa using hKLtN
          have hLenJ : j < (n.functions.toList.map (·.name)).length := by simpa using hj
          have hMapEq : (n.functions.toList.map (·.name))[k]'hLenK =
              (n.functions.toList.map (·.name))[j]'hLenJ := by
            rw [List.getElem_map, List.getElem_map, Array.getElem_toList, Array.getElem_toList,
              ← getElem!_pos n.functions k hKLtN, hNameK, hAtJ]
          have hKJ : k = j := (List.Nodup.getElem_inj_iff hDeclNdN.2.1).mp hMapEq
          omega
        have hNoSigM : (validationContext m.checkIndex m m.functions[origIdx]).callSignature?
            (.declaration fn.name) = none := by
          simp only [validationContext, CheckContext.callSignature?]
          rw [FirTalos.ValidateLaws.checkIndex_callSignature_eq]
          simp [Fir.Wasm.Module.callSignature?, hNoImpM, hNoFnM]
        have hValOrig := validateFunction_ok_of_validateModule m m.functions[origIdx] hValidM
          (Array.mem_toList_iff.mpr hOrigMem)
        obtain ⟨_, _, fl, hChkOrig, _, _⟩ := validateFunction_facts hValOrig
        have hNoTail := checkInstructions_no_unknown_declCall hNoSigM m.functions[origIdx].body
          (some []) fl hChkOrig fn rfl
        have hBodySame : fn.body = m.functions[origIdx].body := by rw [hFnEq]
        rw [hBodySame, hNoTail] at hHasTail
        cases hHasTail

/-! ## 5. `Program.checkTypes` Lockstep Inversion & Stack-Height Agreement -/

/-- State equivalence ignoring `initialized` (irrelevant for numeric locals) and `transfers` (write-only). -/
private def StateEq (s1 s2 : Wasm.CheckState) : Prop :=
  s1.stack = s2.stack ∧ s1.unreachable = s2.unreachable

private def OptStateEq : Option Wasm.CheckState → Option Wasm.CheckState → Prop
  | none, none => True
  | some s1, some s2 => StateEq s1 s2
  | _, _ => False

private theorem abiKind_isDefaultable (k : AbiKind) : (abiKind k).isDefaultable = true := by
  cases k <;> rfl

private theorem abiKind_vtCompat_self (m : Wasm.Module) (k : AbiKind) :
    m.vtCompat (abiKind k) (abiKind k) = true := by
  cases k <;> rfl

private theorem vtCompat_self_of_defaultable (m : Wasm.Module) (t : Wasm.ValueType)
    (hNum : t = .i32 ∨ t = .i64 ∨ t = .f32 ∨ t = .f64) :
    m.vtCompat t t = true := by
  rcases hNum with rfl | rfl | rfl | rfl <;> rfl

private theorem popExpected_stateEq (m : Wasm.Module) {s1 s2 : Wasm.CheckState}
    (h : StateEq s1 s2) (t : Wasm.ValueType) :
    (∀ e, s1.popExpected m t = .error e ↔ s2.popExpected m t = .error e) ∧
    (∀ s2', s2.popExpected m t = .ok s2' →
      ∃ s1', s1.popExpected m t = .ok s1' ∧ StateEq s1' s2') := by
  unfold Wasm.CheckState.popExpected
  cases hSt : s2.stack with
  | nil =>
      cases hU : s2.unreachable
      · exact ⟨fun _ => by simp [h.1, h.2, hSt, hU], fun _ hOk => by simp at hOk⟩
      · exact ⟨fun _ => by simp [h.1, h.2, hSt, hU], fun s2' hOk => by
          simp only [↓reduceIte, Except.ok.injEq] at hOk
          subst s2'
          exact ⟨s1, by simp [h.1, h.2, hSt, hU], h⟩⟩
  | cons a rest =>
      cases hC : Wasm.checkedCompat m a t with
      | false =>
          exact ⟨fun _ => by simp [h.1, hSt, hC], fun _ hOk => by simp [hC] at hOk⟩
      | true =>
          exact ⟨fun _ => by simp [h.1, hSt, hC], fun s2' hOk => by
            simp only [hC, ↓reduceIte, Except.ok.injEq] at hOk
            subst s2'
            exact ⟨{ s1 with stack := rest }, by simp [h.1, hSt, hC], ⟨rfl, h.2⟩⟩⟩

private theorem applySig_stateEq (m : Wasm.Module) {s1 s2 : Wasm.CheckState}
    (h : StateEq s1 s2) (sig : List Wasm.ValueType × List Wasm.ValueType) :
    (∀ s2', s2.applySig m sig = .ok s2' →
      ∃ s1', s1.applySig m sig = .ok s1' ∧ StateEq s1' s2') := by
  unfold Wasm.CheckState.applySig
  have go : ∀ (xs : List Wasm.ValueType) (c1 c2 : Wasm.CheckState),
      StateEq c1 c2 →
      ∀ c2', (forIn (m := Except String) xs c2 (fun t c => do
        let c' ← c.popExpected m t; pure (.yield c'))) = .ok c2' →
      ∃ c1', (forIn (m := Except String) xs c1 (fun t c => do
        let c' ← c.popExpected m t; pure (.yield c'))) = .ok c1' ∧ StateEq c1' c2' := by
    intro xs
    induction xs with
    | nil =>
        intro c1 c2 hC c2' hOk
        simp only [forIn_list_nil, pure, Except.pure,
          Except.ok.injEq] at hOk ⊢
        subst c2'; exact ⟨c1, rfl, hC⟩
    | cons t rest ih =>
        intro c1 c2 hC c2' hOk
        simp only [forIn_list_cons, bind, Except.bind,
          pure, Except.pure] at hOk ⊢
        cases hP2 : c2.popExpected m t with
        | error _ => rw [hP2] at hOk; cases hOk
        | ok next2 =>
            rw [hP2] at hOk
            obtain ⟨next1, hP1, hEqN⟩ := (popExpected_stateEq m hC t).2 next2 hP2
            rw [hP1]
            exact ih next1 next2 hEqN c2' hOk
  intro s2' hOk
  obtain ⟨c2', hLoop2, hEq2⟩ := bind_success hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hEq2
  obtain ⟨c1', hLoop1, hEqC⟩ := go sig.1 s1 s2 h c2' hLoop2
  refine ⟨{ c1' with stack := sig.2.reverse.map some ++ c1'.stack }, ?_, ?_⟩
  · dsimp only; rw [hLoop1]; rfl
  · rw [← hEq2]; exact ⟨by simp [hEqC.1], hEqC.2⟩

private theorem applySig_push_pop_self (m : Wasm.Module) (s : Wasm.CheckState)
    (ts : List Wasm.ValueType)
    (hNum : ∀ t ∈ ts, t = .i32 ∨ t = .i64 ∨ t = .f32 ∨ t = .f64) :
    ∃ s', ({ s with stack := ts.reverse.map some ++ s.stack } : Wasm.CheckState).applySig m
        (ts.reverse, []) = .ok s' ∧ StateEq s' s := by
  unfold Wasm.CheckState.applySig
  have go : ∀ (xs : List Wasm.ValueType) (base : Wasm.CheckState),
      (∀ t ∈ xs, t = .i32 ∨ t = .i64 ∨ t = .f32 ∨ t = .f64) →
      ∃ c', (forIn (m := Except String) xs { base with stack := xs.map some ++ base.stack }
        (fun t c => do let c' ← c.popExpected m t; pure (.yield c'))) = .ok c' ∧
        StateEq c' base := by
    intro xs
    induction xs with
    | nil =>
        intro base _
        exact ⟨base, rfl, ⟨rfl, rfl⟩⟩
    | cons t rest ih =>
        intro base hN
        have hCompat : Wasm.checkedCompat m (some t) t = true :=
          vtCompat_self_of_defaultable m t (hN t List.mem_cons_self)
        have hPop : ({ base with stack := some t :: (rest.map some ++ base.stack) } :
            Wasm.CheckState).popExpected m t =
            .ok { base with stack := rest.map some ++ base.stack } := by
          simp [Wasm.CheckState.popExpected, hCompat]
        obtain ⟨c', hRec, hEq⟩ := ih base (fun x hx => hN x (List.mem_cons_of_mem _ hx))
        refine ⟨c', ?_, hEq⟩
        simp only [forIn_list_cons, List.map_cons,
          List.cons_append, bind, Except.bind, pure, Except.pure]
        rw [hPop]
        exact hRec
  obtain ⟨c', hLoop, hEq⟩ := go ts.reverse s (fun t ht => hNum t (List.mem_reverse.mp ht))
  exact ⟨{ c' with stack := [].reverse.map some ++ c'.stack },
    by dsimp only; rw [hLoop]; rfl,
    ⟨by simpa using hEq.1, hEq.2⟩⟩

private theorem checkTypes_append (m : Wasm.Module) (locals results : List Wasm.ValueType)
    (ls : List Wasm.LabelType) (a b : Wasm.Program) (s : Wasm.CheckState) :
    Wasm.Program.checkTypes m locals results ls (a ++ b) s =
      (do match ← Wasm.Program.checkTypes m locals results ls a s with
        | none => return none
        | some s' => Wasm.Program.checkTypes m locals results ls b s') := by
  induction a generalizing s with
  | nil =>
      rw [List.nil_append]
      conv => rhs; rw [Wasm.Program.checkTypes.eq_def]
      simp [bind, Except.bind, pure, Except.pure]
  | cons i rest ih =>
      rw [List.cons_append, Wasm.Program.checkTypes.eq_def]
      conv => rhs; rw [Wasm.Program.checkTypes.eq_def]
      dsimp only
      have hStep : ∀ (e : Except String (Option Wasm.CheckState)),
          (e >>= fun next? =>
            match next? with
            | none => pure none
            | some next => Wasm.Program.checkTypes m locals results ls (rest ++ b) next) =
          ((e >>= fun next? =>
            match next? with
            | none => pure none
            | some next => Wasm.Program.checkTypes m locals results ls rest next) >>= fun res =>
            match res with
            | none => pure none
            | some s' => Wasm.Program.checkTypes m locals results ls b s') := by
        intro e
        cases e with
        | error _ => rfl
        | ok opt => cases opt with | none => rfl | some next => exact ih next
      have hBind : ∀ {α : Type} (e : Except String α)
          (k1 k2 : α → Except String (Option Wasm.CheckState)),
          (∀ x, k1 x = (k2 x >>= fun res =>
            match res with
            | none => pure none
            | some s' => Wasm.Program.checkTypes m locals results ls b s')) →
          (e >>= k1) =
          ((e >>= k2) >>= fun res =>
            match res with
            | none => pure none
            | some s' => Wasm.Program.checkTypes m locals results ls b s') := by
        intro α e k1 k2 hk
        cases e with
        | error _ => rfl
        | ok x => exact hk x
      split
      all_goals
        repeat (first
          | exact hStep _
          | refine hBind _ _ _ fun _ => ?_
          | (split <;> try rfl))

private theorem branchTo_stateEq_some (m : Wasm.Module) {s1 s2 : Wasm.CheckState}
    (h : StateEq s1 s2) {ls1 ls2 : List Wasm.LabelType} {d arity : Nat} {ts : List Wasm.ValueType}
    (hLbl1 : ls1[d]? = some (arity, some ts)) (hLbl2 : ls2[d]? = some (arity, some ts))
    {s2' : Wasm.CheckState} (hOk : s2.branchTo m ls2 d = .ok s2') :
    ∃ s1', s1.branchTo m ls1 d = .ok s1' ∧ StateEq s1' s2' := by
  unfold Wasm.CheckState.branchTo at hOk ⊢
  rw [hLbl2] at hOk; rw [hLbl1]
  dsimp only at hOk ⊢
  obtain ⟨c2, hSig2, hEq2⟩ := bind_success hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hEq2
  obtain ⟨c1, hSig1, _⟩ := applySig_stateEq m h (ts.reverse, []) c2 hSig2
  refine ⟨{ s1 with stack := [], unreachable := true, transfers := d :: s1.transfers }, ?_, ?_⟩
  · simp [hSig1, bind, Except.bind, pure, Except.pure]
  · rw [← hEq2]; exact ⟨rfl, rfl⟩

private theorem requireTypes_stateEq (m : Wasm.Module) {s1 s2 : Wasm.CheckState}
    (h : StateEq s1 s2) (ts : List Wasm.ValueType) :
    s1.requireTypes m ts = s2.requireTypes m ts := by
  have hAr : s1.requireArity ts.length = s2.requireArity ts.length := by
    simp [Wasm.CheckState.requireArity, h.1, h.2]
  simp [Wasm.CheckState.requireTypes, hAr]

/-- Check that `FirTalos.instructions` on `parameterAssignments fn` matches `applySig (params.reverse, [])`. -/
private theorem checkTypes_parameterAssignments (m : Wasm.Module)
    (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function) (labels : LabelContext)
    (results : List Wasm.ValueType) (ls : List Wasm.LabelType)
    (hNodup : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup)
    (prog : Wasm.Program)
    (hAdapt : FirTalos.instructions n fn labels (parameterAssignments fn) = .ok prog)
    (s : Wasm.CheckState) (opt : Option Wasm.CheckState)
    (hCT : Wasm.Program.checkTypes m
      ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
      results ls prog s = .ok opt) :
    ∃ s', opt = some s' ∧ ∃ sSig,
      s.applySig m ((fn.params.toList.map fun e => abiKind e.2).reverse, []) = .ok sSig ∧
      StateEq s' sSig := by
  let allLocs := fn.params.toList ++ fn.locals.toList
  let locTypes := allLocs.map fun e => abiKind e.2
  -- For every `(fv, k)` in `fn.params.toList`, `findFVar? allLocs fv = some idx` with `locTypes[idx]? = some (abiKind k)`
  have hParamLookup : ∀ p ∈ fn.params.toList,
      ∃ idx, findFVar? allLocs p.1 = some idx ∧ locTypes[idx]? = some (abiKind p.2) := by
    intro p hp
    have hNodupAll : (allLocs.map (·.1.name)).Nodup := by
      have h1 : (allLocs.map (·.1)).Nodup := by simpa [allLocs] using hNodup
      have h2 := h1.map (f := FVarId.name) (fun a b h => by cases a; cases b; simp at h; subst h; rfl)
      simpa only [List.map_map, Function.comp_def] using h2
    obtain ⟨idx, hIdxLt, hAtIdx⟩ := List.mem_iff_getElem.mp (List.mem_append_left fn.locals.toList hp)
    have hFind : findFVar? allLocs p.1 = some idx := by
      have go : ∀ (xs : List (FVarId × AbiKind)) (i : Nat) (hi : i < xs.length),
          (xs.map (·.1.name)).Nodup → findFVar? xs xs[i].1 = some i := by
        intro xs
        induction xs with
        | nil => intro _ hi; simp at hi
        | cons hd tl ih =>
            intro i hi hNd
            simp only [List.map_cons, List.nodup_cons] at hNd
            cases i with
            | zero => simp [findFVar?]
            | succ j =>
                have hj : j < tl.length := by simp at hi; omega
                have hNe : (hd.1.name == (tl[j]'hj).1.name) = false := by
                  rw [beq_eq_false_iff_ne]
                  intro hEq
                  exact hNd.1 (List.mem_map.mpr ⟨tl[j]'hj, List.getElem_mem hj, hEq.symm⟩)
                simp [findFVar?, hNe, ih j hj hNd.2]
      simpa only [allLocs, hAtIdx] using go allLocs idx hIdxLt hNodupAll
    refine ⟨idx, hFind, ?_⟩
    rw [show locTypes = allLocs.map (fun e => abiKind e.2) from rfl,
      List.getElem?_map, List.getElem?_eq_getElem hIdxLt, hAtIdx]; rfl
  -- Induction over the reversed parameter list
  have go : ∀ (ps : List (FVarId × AbiKind)) (pProg : Wasm.Program) (cur : Wasm.CheckState)
      (opt' : Option Wasm.CheckState),
      (∀ p ∈ ps, p ∈ fn.params.toList) →
      FirTalos.instructions n fn labels (ps.map fun e => .localSet e.1) = .ok pProg →
      Wasm.Program.checkTypes m locTypes results ls pProg cur = .ok opt' →
      ∃ s', opt' = some s' ∧ ∃ c',
        (forIn (m := Except String) (ps.map fun e => abiKind e.2) cur
          (fun t c => do let c' ← c.popExpected m t; pure (.yield c'))) = .ok c' ∧
        StateEq s' c' := by
    intro ps
    induction ps with
    | nil =>
        intro pProg cur opt' _ hAd hC
        unfold FirTalos.instructions at hAd
        simp only [List.map_nil, pure, Except.pure, Except.ok.injEq] at hAd; subst pProg
        rw [Wasm.Program.checkTypes] at hC
        simp only [pure, Except.pure, Except.ok.injEq] at hC; subst opt'
        exact ⟨cur, rfl, cur, rfl, ⟨rfl, rfl⟩⟩
    | cons p rest ih =>
        intro pProg cur opt' hMem hAd hC
        simp only [List.map_cons] at hAd
        unfold FirTalos.instructions at hAd
        obtain ⟨w, hw, hAdR⟩ := bind_success hAd
        obtain ⟨ws, hws, hEq⟩ := bind_success hAdR
        simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst pProg
        obtain ⟨idx, hIdx, hLocTy⟩ := hParamLookup p (hMem p List.mem_cons_self)
        unfold FirTalos.instruction at hw
        dsimp only at hw
        simp only [show findFVar? (fn.params.toList ++ fn.locals.toList) p.1 = some idx from hIdx,
          pure, Except.pure, Except.ok.injEq] at hw
        subst w
        rw [Wasm.Program.checkTypes] at hC
        simp only [hLocTy, bind, Except.bind, pure, Except.pure] at hC
        cases hSig1 : cur.applySig m ([abiKind p.2], []) with
        | error _ => rw [hSig1] at hC; cases hC
        | ok mid =>
            rw [hSig1] at hC
            have hPop1 : cur.popExpected m (abiKind p.2) = .ok mid := by
              unfold Wasm.CheckState.applySig at hSig1
              simp only [forIn_list_nil, forIn_list_cons,
                bind, Except.bind, pure, Except.pure] at hSig1
              cases hP : cur.popExpected m (abiKind p.2) with
              | error _ => rw [hP] at hSig1; cases hSig1
              | ok nxt =>
                  rw [hP] at hSig1
                  simp only [List.reverse_nil, List.map_nil, List.nil_append, Except.ok.injEq] at hSig1
                  rw [← hSig1]
            obtain ⟨s', hOpt', c', hLoop', hEq'⟩ := ih ws (mid.initialize idx) opt'
              (fun q hq => hMem q (List.mem_cons_of_mem _ hq)) hws hC
            -- `mid.initialize idx` has `StateEq` with `mid`
            have hStateMid : StateEq mid (mid.initialize idx) := by
              unfold Wasm.CheckState.initialize; split <;> exact ⟨rfl, rfl⟩
            -- Transport `hLoop'` from `mid.initialize idx` to `mid`
            have hLoopMid : ∃ c'',
                (forIn (m := Except String) (rest.map fun e => abiKind e.2) mid
                  (fun t c => do let c' ← c.popExpected m t; pure (.yield c'))) = .ok c'' ∧
                StateEq c'' c' := by
              have hStep : ∀ (ts : List Wasm.ValueType) (a b : Wasm.CheckState), StateEq a b →
                  ∀ b', (forIn (m := Except String) ts b
                    (fun t c => do let c' ← c.popExpected m t; pure (.yield c'))) = .ok b' →
                  ∃ a', (forIn (m := Except String) ts a
                    (fun t c => do let c' ← c.popExpected m t; pure (.yield c'))) = .ok a' ∧
                    StateEq a' b' := by
                intro ts
                induction ts with
                | nil =>
                    intro a b hAB b' hL
                    simp only [forIn_list_nil, pure, Except.pure,
                      Except.ok.injEq] at hL ⊢
                    subst b'; exact ⟨a, rfl, hAB⟩
                | cons t ts' ihT =>
                    intro a b hAB b' hL
                    simp only [forIn_list_cons, bind, Except.bind,
                      pure, Except.pure] at hL ⊢
                    cases hPB : b.popExpected m t with
                    | error _ => rw [hPB] at hL; cases hL
                    | ok nb =>
                        rw [hPB] at hL
                        obtain ⟨na, hPA, hEqN⟩ := (popExpected_stateEq m hAB t).2 nb hPB
                        rw [hPA]
                        exact ihT na nb hEqN b' hL
              exact hStep _ mid (mid.initialize idx) hStateMid c' hLoop'
            obtain ⟨c'', hLM, hEqCC⟩ := hLoopMid
            refine ⟨s', hOpt', c'', ?_, ⟨hEq'.1.trans hEqCC.1.symm, hEq'.2.trans hEqCC.2.symm⟩⟩
            simp only [List.map_cons, forIn_list_cons,
              bind, Except.bind, pure, Except.pure, hPop1]
            exact hLM
  obtain ⟨s', hOpt', c', hLoop, hEq⟩ := go fn.params.toList.reverse prog s opt
    (fun p hp => List.mem_reverse.mp hp) hAdapt hCT
  refine ⟨s', hOpt', { c' with stack := [].reverse.map some ++ c'.stack }, ?_,
    ⟨by simpa using hEq.1, hEq.2⟩⟩
  unfold Wasm.CheckState.applySig
  dsimp only
  rw [← List.map_reverse, hLoop]
  rfl

/-- `localInitializations fn` preserves `(stack, unreachable)` and never bails out to `none`. -/
private theorem checkTypes_localInitializations (m : Wasm.Module)
    (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function) (labels : LabelContext)
    (results : List Wasm.ValueType) (ls : List Wasm.LabelType)
    (hNodup : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup)
    (prog : Wasm.Program)
    (hAdapt : FirTalos.instructions n fn labels (localInitializations fn) = .ok prog)
    (s : Wasm.CheckState) (opt : Option Wasm.CheckState)
    (hCT : Wasm.Program.checkTypes m
      ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
      results ls prog s = .ok opt) :
    ∃ s', opt = some s' ∧ StateEq s' s := by
  let allLocs := fn.params.toList ++ fn.locals.toList
  let locTypes := allLocs.map fun e => abiKind e.2
  have hLocLookup : ∀ p ∈ fn.locals.toList,
      ∃ idx, findFVar? allLocs p.1 = some idx ∧ locTypes[idx]? = some (abiKind p.2) := by
    intro p hp
    have hNodupAll : (allLocs.map (·.1.name)).Nodup := by
      have h1 : (allLocs.map (·.1)).Nodup := by simpa [allLocs] using hNodup
      have h2 := h1.map (f := FVarId.name) (fun a b h => by cases a; cases b; simp at h; subst h; rfl)
      simpa only [List.map_map, Function.comp_def] using h2
    obtain ⟨idx, hIdxLt, hAtIdx⟩ := List.mem_iff_getElem.mp (List.mem_append_right fn.params.toList hp)
    have hFind : findFVar? allLocs p.1 = some idx := by
      have go : ∀ (xs : List (FVarId × AbiKind)) (i : Nat) (hi : i < xs.length),
          (xs.map (·.1.name)).Nodup → findFVar? xs xs[i].1 = some i := by
        intro xs
        induction xs with
        | nil => intro _ hi; simp at hi
        | cons hd tl ih =>
            intro i hi hNd
            simp only [List.map_cons, List.nodup_cons] at hNd
            cases i with
            | zero => simp [findFVar?]
            | succ j =>
                have hj : j < tl.length := by simp at hi; omega
                have hNe : (hd.1.name == (tl[j]'hj).1.name) = false := by
                  rw [beq_eq_false_iff_ne]
                  intro hEq
                  exact hNd.1 (List.mem_map.mpr ⟨tl[j]'hj, List.getElem_mem hj, hEq.symm⟩)
                simp [findFVar?, hNe, ih j hj hNd.2]
      simpa only [allLocs, hAtIdx] using go allLocs idx hIdxLt hNodupAll
    refine ⟨idx, hFind, ?_⟩
    rw [show locTypes = allLocs.map (fun e => abiKind e.2) from rfl,
      List.getElem?_map, List.getElem?_eq_getElem hIdxLt, hAtIdx]; rfl
  unfold localInitializations at hAdapt
  generalize _needed : (localsNeedingInitialization fn) = needed at hAdapt
  have go : ∀ (xs : List (FVarId × AbiKind)) (pProg : Wasm.Program) (cur : Wasm.CheckState)
      (opt' : Option Wasm.CheckState),
      (∀ p ∈ xs, p ∈ fn.locals.toList) →
      FirTalos.instructions n fn labels
        (xs.flatMap fun (fv, k) => if containsFVar needed fv then tcZeroValue k ++ [Fir.Wasm.Instruction.localSet fv] else []) =
        .ok pProg →
      Wasm.Program.checkTypes m locTypes results ls pProg cur = .ok opt' →
      ∃ s', opt' = some s' ∧ StateEq s' cur := by
    intro xs
    induction xs with
    | nil =>
        intro pProg cur opt' _ hAd hC
        simp only [List.flatMap_nil, FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hAd
        subst pProg
        rw [Wasm.Program.checkTypes] at hC
        simp only [pure, Except.pure, Except.ok.injEq] at hC; subst opt'
        exact ⟨cur, rfl, ⟨rfl, rfl⟩⟩
    | cons p rest ih =>
        intro pProg cur opt' hMem hAd hC
        rw [List.flatMap_cons, instructions_append] at hAd
        obtain ⟨p1, hp1, hAd⟩ := bind_success hAd
        obtain ⟨p2, hp2, hEqP⟩ := bind_success hAd
        simp only [pure, Except.pure, Except.ok.injEq] at hEqP; subst pProg
        rw [checkTypes_append] at hC
        rcases p with ⟨fv, k⟩
        dsimp only at hp1
        split at hp1
        · obtain ⟨idx, hIdx, hLocTy⟩ := hLocLookup (fv, k) (hMem (fv, k) List.mem_cons_self)
          have hIdx' : findFVar? (fn.params.toList ++ fn.locals.toList) fv = some idx := hIdx
          have hStep : ∃ mid, Wasm.Program.checkTypes m locTypes results ls p1 cur = .ok (some mid) ∧
              StateEq mid cur := by
            cases k <;>
              simp only [tcZeroValue_eq, List.cons_append, List.nil_append,
                FirTalos.instructions, FirTalos.instruction, hIdx',
                bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp1
            all_goals
              subst p1
              simp [Wasm.Program.checkTypes, Wasm.Instruction.straightSig, Wasm.CheckState.applySig,
                Wasm.CheckState.popExpected, Wasm.checkedCompat, Wasm.Module.vtCompat, hLocTy,
                abiKind, valueType, Fir.Wasm.AbiKind.valueType,
                bind, Except.bind, pure, Except.pure]
              unfold Wasm.CheckState.initialize; split <;> exact ⟨rfl, rfl⟩
          obtain ⟨mid, hMid, hEqMid⟩ := hStep
          rw [hMid] at hC
          simp only [bind, Except.bind] at hC
          obtain ⟨s', hOpt', hEq'⟩ := ih p2 mid opt' (fun q hq => hMem q (List.mem_cons_of_mem _ hq)) hp2 hC
          exact ⟨s', hOpt', ⟨hEq'.1.trans hEqMid.1, hEq'.2.trans hEqMid.2⟩⟩
        · simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hp1
          subst p1
          rw [Wasm.Program.checkTypes] at hC
          simp only [bind, Except.bind, pure, Except.pure] at hC
          exact ih p2 cur opt' (fun q hq => hMem q (List.mem_cons_of_mem _ hq)) hp2 hC
  exact go fn.locals.toList prog s opt (fun _ h => h) hAdapt hCT

/-- Running `checkTypes` on adapted `restartInstructions fn loopLabel` requires `applySig (params.reverse, [])`
and ends at `some sPostEnd` with `stack = [] ∧ unreachable = true`. -/
private theorem checkTypes_restart (m : Wasm.Module)
    (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function) (loopLabel : FVarId)
    (labels : LabelContext) (talosLabels : List Wasm.LabelType)
    (results : List Wasm.ValueType)
    (hNodup : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup)
    (hFresh : ∀ l, some l ∈ labels → l.name ≠ loopLabel.name)
    (hLen : talosLabels.length = labels.length)
    (prog : Wasm.Program)
    (hAdapt : FirTalos.instructions n fn (labels ++ [some loopLabel])
      (restartInstructions fn loopLabel) = .ok prog)
    (s : Wasm.CheckState) (opt : Option Wasm.CheckState)
    (hCT : Wasm.Program.checkTypes m
      ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
      results (talosLabels ++ [(0, some []), (results.length, some results)]) prog s = .ok opt) :
    ∃ sSig sEnd,
      s.applySig m ((fn.params.toList.map fun e => abiKind e.2).reverse, []) = .ok sSig ∧
      opt = some sEnd ∧ sEnd.stack = [] ∧ sEnd.unreachable = true := by
  unfold restartInstructions at hAdapt
  rw [instructions_append, instructions_append] at hAdapt
  obtain ⟨p12, hp12, hAdapt⟩ := bind_success hAdapt
  obtain ⟨p1, hp1, hp12⟩ := bind_success hp12
  obtain ⟨p2, hp2, hEq12⟩ := bind_success hp12
  simp only [pure, Except.pure, Except.ok.injEq] at hEq12; subst p12
  obtain ⟨p3, hp3, hEqP⟩ := bind_success hAdapt
  simp only [pure, Except.pure, Except.ok.injEq] at hEqP; subst prog
  rw [checkTypes_append] at hCT
  obtain ⟨opt12, hCT12, hCT3⟩ := bind_success hCT
  rw [checkTypes_append] at hCT12
  obtain ⟨opt1, hCT1, hCT2⟩ := bind_success hCT12
  obtain ⟨s1, rfl, sSig, hApplySig, _⟩ :=
    checkTypes_parameterAssignments m n fn (labels ++ [some loopLabel]) results _ hNodup p1 hp1 s opt1 hCT1
  dsimp only at hCT2
  obtain ⟨s2, rfl, _⟩ :=
    checkTypes_localInitializations m n fn (labels ++ [some loopLabel]) results _ hNodup p2 hp2 s1 opt12 hCT2
  dsimp only at hCT3
  -- `p3` is `[.br labels.length]`
  have hFindLoop : findLabel? (labels ++ [some loopLabel]) loopLabel = some labels.length := by
    have go : ∀ (ls : LabelContext), (∀ l, some l ∈ ls → l.name ≠ loopLabel.name) →
        findLabel? (ls ++ [some loopLabel]) loopLabel = some ls.length := by
      intro ls
      induction ls with
      | nil => intro _; simp [findLabel?]
      | cons hd tl ih =>
          intro hF
          cases hd with
          | none =>
              simp only [List.cons_append, findLabel?, List.length_cons]
              rw [ih (fun l hl => hF l (List.mem_cons_of_mem _ hl))]
              rfl
          | some c =>
              have hNe : (c.name == loopLabel.name) = false :=
                beq_eq_false_iff_ne.mpr (hF c List.mem_cons_self)
              simp only [List.cons_append, findLabel?, hNe, List.length_cons]
              rw [ih (fun l hl => hF l (List.mem_cons_of_mem _ hl))]
              rfl
    exact go labels hFresh
  simp only [FirTalos.instructions, FirTalos.instruction, hFindLoop, bind, Except.bind,
    pure, Except.pure, Except.ok.injEq] at hp3
  subst p3
  have hAtLoop : (talosLabels ++ [(0, some []), (results.length, some results)])[labels.length]? =
      some (0, some []) := by
    rw [List.getElem?_append_right (by omega), hLen, Nat.sub_self]; rfl
  rw [Wasm.Program.checkTypes] at hCT3
  simp only [Wasm.CheckState.branchTo, hAtLoop, Wasm.CheckState.applySig,
    forIn_list_nil, List.reverse_nil, List.map_nil, List.nil_append,
    bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at hCT3
  rw [Wasm.Program.checkTypes] at hCT3
  simp only [pure, Except.pure, Except.ok.injEq] at hCT3
  subst opt
  exact ⟨sSig, _, hApplySig, rfl, rfl, rfl⟩

/-- Instructions that hit the wildcard `straightSig` arm of `Wasm.Program.checkTypes`. -/
private def isStraightWasmInstr : Wasm.Instruction → Bool
  | .nop | .unreachable | .drop | .select _ | .refIsNull | .refAsNonNull
  | .brOnNull _ | .brOnNonNull _ | .tryTable _ _ _ _ _ _
  | .block _ _ _ _ _ | .loop _ _ _ _ _ | .iff _ _ _ _ _ _
  | .br _ | .br_if _ | .brTable _ _ | .ret | .throwI _ | .throwRef
  | .returnCall _ | .returnCallIndirect _ _ | .returnCallRef _
  | .localGet _ | .localSet _ | .localTee _
  | .gc (.refTest _ _) | .gc (.refCast _ _)
  | .gc (.brOnCast _ _ _ _) | .gc (.brOnCastFail _ _ _ _) => false
  | _ => true

private theorem checkTypes_single_straight (m : Wasm.Module)
    (locTypes results : List Wasm.ValueType) (ls : List Wasm.LabelType)
    (w : Wasm.Instruction) (s : Wasm.CheckState)
    (h : isStraightWasmInstr w = true) :
    Wasm.Program.checkTypes m locTypes results ls [w] s =
      match w.straightSig m locTypes with
      | none => pure none
      | some sig => some <$> s.applySig m sig := by
  rw [Wasm.Program.checkTypes.eq_def]
  dsimp only
  split
  all_goals
    first
    | (simp [isStraightWasmInstr] at h; done)
    | (cases w.straightSig m locTypes with
       | none => rfl
       | some sig =>
           dsimp only
           cases hA : s.applySig m sig with
           | error _ => simp [bind, Except.bind, Functor.map, Except.map]
           | ok nxt =>
               simp only [bind, Except.bind, Functor.map, Except.map]
               rw [Wasm.Program.checkTypes.eq_def]; rfl)

private theorem isStraightWasmInstr_of_instruction
    (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function) (labels : LabelContext)
    (ins : Fir.Wasm.Instruction) (w : Wasm.Instruction)
    (hNotBlock : ∀ l b, ins ≠ .block l b) (hNotLoop : ∀ l b, ins ≠ .loop l b)
    (hNotIf : ∀ t e, ins ≠ .ifElse t e) (hNotBr : ∀ l, ins ≠ .br l)
    (hNotRet : ins ≠ .ret) (hNotUnr : ins ≠ .unreachable)
    (hNotLG : ∀ f, ins ≠ .localGet f) (hNotLGO : ∀ f, ins ≠ .localGetObject f)
    (hNotLS : ∀ f, ins ≠ .localSet f)
    (hAd : FirTalos.instruction n fn labels ins = .ok w) :
    isStraightWasmInstr w = true := by
  cases ins with
  | block l b => exact False.elim (hNotBlock l b rfl)
  | loop l b => exact False.elim (hNotLoop l b rfl)
  | ifElse t e => exact False.elim (hNotIf t e rfl)
  | br l => exact False.elim (hNotBr l rfl)
  | ret => exact False.elim (hNotRet rfl)
  | unreachable => exact False.elim (hNotUnr rfl)
  | localGet f => exact False.elim (hNotLG f rfl)
  | localGetObject f => exact False.elim (hNotLGO f rfl)
  | localSet f => exact False.elim (hNotLS f rfl)
  | call target =>
      unfold FirTalos.instruction at hAd
      cases hLk : callIndex? n target with
      | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hAd
      | some cid => simp only [hLk, pure, Except.pure, Except.ok.injEq] at hAd; subst w; rfl
  | _ =>
      unfold FirTalos.instruction at hAd
      simp only [pure, Except.pure, Except.ok.injEq] at hAd; subst w; rfl

/-- Single-step `StateEq` congruence for any non-structured instruction emitted by `FirTalos.instruction`. -/
private theorem checkTypes_single_nonControl_stateEq (m : Wasm.Module)
    (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function) (labels : LabelContext)
    (ins : Fir.Wasm.Instruction) (w : Wasm.Instruction)
    (hNotBlock : ∀ l b, ins ≠ .block l b) (hNotLoop : ∀ l b, ins ≠ .loop l b)
    (hNotIf : ∀ t e, ins ≠ .ifElse t e)
    (hAd : FirTalos.instruction n fn labels ins = .ok w)
    (results : List Wasm.ValueType)
    (ls1 ls2 : List Wasm.LabelType)
    (hLblEq : ∀ d < labels.length, ls1[d]? = some (0, some []) ∧ ls2[d]? = some (0, some []))
    {s1 s2 : Wasm.CheckState} (hSt : StateEq s1 s2)
    (opt2 : Option Wasm.CheckState)
    (hCT2 : Wasm.Program.checkTypes m
      ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
      results ls2 [w] s2 = .ok opt2) :
    ∃ opt1, Wasm.Program.checkTypes m
      ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
      results ls1 [w] s1 = .ok opt1 ∧ OptStateEq opt1 opt2 := by
  let locTypes := (fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2
  have hAllDef : ∀ (idx : Nat) (t : Wasm.ValueType), locTypes[idx]? = some t → t.isDefaultable = true := by
    intro idx t hAt
    simp only [locTypes, List.getElem?_map, Option.map_eq_some_iff] at hAt
    obtain ⟨e, _, rfl⟩ := hAt
    exact abiKind_isDefaultable e.2
  by_cases hBr : ∃ lbl, ins = .br lbl
  · rcases hBr with ⟨lbl, rfl⟩
    unfold FirTalos.instruction at hAd
    cases hLk : findLabel? labels lbl with
    | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hAd
    | some d =>
        simp only [hLk, pure, Except.pure, Except.ok.injEq] at hAd; subst w
        obtain ⟨hL1, hL2⟩ := hLblEq d (findLabel?_lt hLk)
        rw [Wasm.Program.checkTypes.eq_def] at hCT2 ⊢
        dsimp only [bind, Except.bind, Functor.map, Except.map] at hCT2 ⊢
        cases hBr2 : s2.branchTo m ls2 d with
        | error _ => rw [hBr2] at hCT2; cases hCT2
        | ok next2 =>
            rw [hBr2] at hCT2; dsimp only at hCT2
            rw [Wasm.Program.checkTypes.eq_def] at hCT2
            simp only [pure, Except.pure, Except.ok.injEq] at hCT2; subst opt2
            obtain ⟨next1, hBr1, hEqN⟩ := branchTo_stateEq_some m hSt hL1 hL2 hBr2
            rw [hBr1]; dsimp only; rw [Wasm.Program.checkTypes.eq_def]
            exact ⟨some next1, rfl, hEqN⟩
  by_cases hRet : ins = .ret
  · subst hRet
    unfold FirTalos.instruction at hAd
    simp only [pure, Except.pure, Except.ok.injEq] at hAd; subst w
    rw [Wasm.Program.checkTypes.eq_def] at hCT2 ⊢
    dsimp only [bind, Except.bind, pure, Except.pure] at hCT2 ⊢
    cases hSig2 : s2.applySig m (results.reverse, []) with
    | error _ => rw [hSig2] at hCT2; cases hCT2
    | ok next2 =>
        rw [hSig2] at hCT2; dsimp only at hCT2
        rw [Wasm.Program.checkTypes.eq_def] at hCT2
        simp only [pure, Except.pure, Except.ok.injEq] at hCT2; subst opt2
        obtain ⟨next1, hSig1, _⟩ := applySig_stateEq m hSt (results.reverse, []) next2 hSig2
        rw [hSig1]; dsimp only; rw [Wasm.Program.checkTypes.eq_def]
        exact ⟨some { next1 with stack := [], unreachable := true, transfers := 0 :: next1.transfers },
          rfl, ⟨rfl, rfl⟩⟩
  by_cases hUnr : ins = .unreachable
  · subst hUnr
    unfold FirTalos.instruction at hAd
    simp only [pure, Except.pure, Except.ok.injEq] at hAd; subst w
    rw [Wasm.Program.checkTypes.eq_def] at hCT2 ⊢
    dsimp only [bind, Except.bind, pure, Except.pure] at hCT2 ⊢
    rw [Wasm.Program.checkTypes.eq_def] at hCT2 ⊢
    simp only [pure, Except.pure, Except.ok.injEq] at hCT2; subst opt2
    exact ⟨some { s1 with stack := [], unreachable := true }, rfl, ⟨rfl, rfl⟩⟩
  by_cases hLG : ∃ f, ins = .localGet f ∨ ins = .localGetObject f
  · rcases hLG with ⟨f, rfl | rfl⟩ <;>
    · unfold FirTalos.instruction at hAd
      cases hLk : findFVar? (fn.params.toList ++ fn.locals.toList) f with
      | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hAd
      | some idx =>
          simp only [hLk, pure, Except.pure, Except.ok.injEq] at hAd; subst w
          rw [Wasm.Program.checkTypes.eq_def] at hCT2 ⊢
          dsimp only at hCT2 ⊢
          cases hT : locTypes[idx]? with
          | none =>
              simp only [locTypes] at hT
              simp only [hT, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hCT2 ⊢
              subst opt2; exact ⟨none, rfl, trivial⟩
          | some lt =>
              have hDef := hAllDef idx lt hT
              simp only [locTypes] at hT
              simp only [hT, hDef, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                bind, Except.bind, Functor.map, Except.map] at hCT2 ⊢
              cases hSig2 : s2.applySig m ([], [lt]) with
              | error _ => rw [hSig2] at hCT2; cases hCT2
              | ok next2 =>
                  rw [hSig2] at hCT2; dsimp only at hCT2
                  rw [Wasm.Program.checkTypes.eq_def] at hCT2
                  simp only [pure, Except.pure, Except.ok.injEq] at hCT2; subst opt2
                  obtain ⟨next1, hSig1, hEqN⟩ := applySig_stateEq m hSt ([], [lt]) next2 hSig2
                  rw [hSig1]; dsimp only; rw [Wasm.Program.checkTypes.eq_def]
                  exact ⟨some next1, rfl, hEqN⟩
  by_cases hLS : ∃ f, ins = .localSet f
  · rcases hLS with ⟨f, rfl⟩
    unfold FirTalos.instruction at hAd
    cases hLk : findFVar? (fn.params.toList ++ fn.locals.toList) f with
    | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hAd
    | some idx =>
        simp only [hLk, pure, Except.pure, Except.ok.injEq] at hAd; subst w
        rw [Wasm.Program.checkTypes.eq_def] at hCT2 ⊢
        dsimp only at hCT2 ⊢
        cases hT : locTypes[idx]? with
        | none =>
            simp only [locTypes] at hT
            simp only [hT, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hCT2 ⊢
            subst opt2; exact ⟨none, rfl, trivial⟩
        | some lt =>
            simp only [locTypes] at hT
            simp only [hT, bind, Except.bind, pure, Except.pure] at hCT2 ⊢
            cases hSig2 : s2.applySig m ([lt], []) with
            | error _ => rw [hSig2] at hCT2; cases hCT2
            | ok next2 =>
                rw [hSig2] at hCT2; dsimp only at hCT2
                rw [Wasm.Program.checkTypes.eq_def] at hCT2
                simp only [pure, Except.pure, Except.ok.injEq] at hCT2; subst opt2
                obtain ⟨next1, hSig1, hEqN⟩ := applySig_stateEq m hSt ([lt], []) next2 hSig2
                rw [hSig1]; dsimp only; rw [Wasm.Program.checkTypes.eq_def]
                refine ⟨some (next1.initialize idx), rfl, ?_⟩
                unfold Wasm.CheckState.initialize
                split <;> split <;> exact hEqN
  · have hStr : isStraightWasmInstr w = true :=
      isStraightWasmInstr_of_instruction n fn labels ins w hNotBlock hNotLoop hNotIf
        (fun l h => hBr ⟨l, h⟩) hRet hUnr (fun f h => hLG ⟨f, .inl h⟩)
        (fun f h => hLG ⟨f, .inr h⟩) (fun f h => hLS ⟨f, h⟩) hAd
    rw [checkTypes_single_straight m locTypes results ls2 w s2 hStr] at hCT2
    rw [checkTypes_single_straight m locTypes results ls1 w s1 hStr]
    cases hSS : w.straightSig m locTypes with
    | none =>
        rw [hSS] at hCT2
        simp only [pure, Except.pure, Except.ok.injEq] at hCT2
        subst opt2; exact ⟨none, rfl, trivial⟩
    | some sig =>
        rw [hSS] at hCT2
        simp only [Functor.map, Except.map] at hCT2 ⊢
        cases hSig2 : s2.applySig m sig with
        | error _ => rw [hSig2] at hCT2; cases hCT2
        | ok next2 =>
            rw [hSig2] at hCT2; cases hCT2
            obtain ⟨next1, hSig1, hEqN⟩ := applySig_stateEq m hSt sig next2 hSig2
            rw [hSig1]; exact ⟨some next1, rfl, hEqN⟩

set_option maxHeartbeats 800000 in
/-- **Lockstep backward inversion of `Wasm.Program.checkTypes` across `TailCall.rewriteInstructions`:**
If the rewritten program succeeds under `Program.checkTypes`, then the pre-tail program succeeds
in exact lockstep (`OptStateEq`). -/
private theorem checkTypes_invert_rewrite
    (m : Wasm.Module) (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (loopLabel : FVarId)
    (hNodup : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup)
    (selfIdx : Nat) (hSelf : callIndex? n (.declaration fn.name) = some selfIdx)
    (hSelfSig : m.funcSig? selfIdx = some
      { params := fn.params.toList.map (fun e => abiKind e.2)
        results := fn.results.toList.map abiKind })
    (labels : LabelContext) (talosLabels : List Wasm.LabelType)
    (hFreshLbl : ∀ l, some l ∈ labels → l.name ≠ loopLabel.name)
    (hLen : talosLabels.length = labels.length)
    (hAllZero : ∀ d < labels.length, talosLabels[d]? = some (0, some []))
    (xs : List Fir.Wasm.Instruction) (preProg postProg : Wasm.Program)
    (hFreshXs : ∀ l ∈ boundLabels xs, l.name ≠ loopLabel.name)
    (hRTM : RoundTripMatch fn xs)
    (hPre : FirTalos.instructions n fn labels xs = .ok preProg)
    (hPost : FirTalos.instructions n fn (labels ++ [some loopLabel])
      (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel) xs).1 = .ok postProg)
    (sPre sPost : Wasm.CheckState) (hSt : StateEq sPre sPost)
    (optPost : Option Wasm.CheckState)
    (hCTPost : Wasm.Program.checkTypes m
      ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
      (fn.results.toList.map abiKind)
      (talosLabels ++ [(0, some []), (fn.results.size, some (fn.results.toList.map abiKind))])
      postProg sPost = .ok optPost) :
    ∃ optPre, Wasm.Program.checkTypes m
      ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
      (fn.results.toList.map abiKind)
      (talosLabels ++ [(fn.results.size, some (fn.results.toList.map abiKind))])
      preProg sPre = .ok optPre ∧ OptStateEq optPre optPost := by
  let locTypes := (fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2
  let resTypes := fn.results.toList.map abiKind
  let lsPre := talosLabels ++ [(fn.results.size, some resTypes)]
  let lsPost := talosLabels ++ [(0, some []), (fn.results.size, some resTypes)]
  have hResNum : ∀ t ∈ resTypes, t = .i32 ∨ t = .i64 ∨ t = .f32 ∨ t = .f64 := by
    intro t ht
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
    cases k <;> simp [abiKind, valueType, Fir.Wasm.AbiKind.valueType]
  have hLblEq : ∀ d < labels.length, lsPre[d]? = some (0, some []) ∧ lsPost[d]? = some (0, some []) := by
    intro d hd
    have hLt : d < talosLabels.length := by omega
    rw [List.getElem?_append_left hLt, List.getElem?_append_left hLt]
    exact ⟨hAllZero d hd, hAllZero d hd⟩
  have hResLen : resTypes.length = fn.results.size := by simp [resTypes]
  cases xs with
  | nil =>
      unfold FirTalos.instructions at hPre
      simp only [pure, Except.pure, Except.ok.injEq] at hPre; subst preProg
      have hRew : (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel) []).1 = [] := by
        simp [rewriteInstructions]
      rw [hRew] at hPost
      unfold FirTalos.instructions at hPost
      simp only [pure, Except.pure, Except.ok.injEq] at hPost; subst postProg
      rw [Wasm.Program.checkTypes] at hCTPost ⊢
      simp only [pure, Except.pure, Except.ok.injEq] at hCTPost; subst optPost
      exact ⟨some sPre, rfl, hSt⟩
  | cons ins rest =>
      by_cases hCase2 : ∃ callee, ins = .call (.declaration callee) ∧ rest = [.ret]
      · rcases hCase2 with ⟨callee, rfl, rfl⟩
        by_cases hEq : (callee == fn.name) = true
        · have hCallee : callee = fn.name := beq_iff_eq.mp hEq
          subst hCallee
          have hRew : (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel)
              [.call (.declaration fn.name), .ret]).1 = restartInstructions fn loopLabel := by
            simp [rewriteInstructions]
          rw [hRew] at hPost
          rw [← hResLen] at hCTPost
          obtain ⟨sSig, sEnd, hApplyPost, rfl, hEndSt, hEndUnr⟩ :=
            checkTypes_restart m n fn loopLabel labels talosLabels resTypes hNodup hFreshLbl hLen
              postProg hPost sPost optPost hCTPost
          simp only [FirTalos.instructions, FirTalos.instruction, hSelf, bind, Except.bind,
            pure, Except.pure, Except.ok.injEq] at hPre; subst preProg
          obtain ⟨sSigPre, hApplyPre, hEqSig⟩ :=
            applySig_stateEq m hSt ((fn.params.toList.map fun e => abiKind e.2).reverse, []) sSig hApplyPost
          have hCallPre : sPre.applySig m
              ((fn.params.toList.map fun e => abiKind e.2).reverse, resTypes) =
              .ok { sSigPre with stack := resTypes.reverse.map some ++ sSigPre.stack } := by
            unfold Wasm.CheckState.applySig at hApplyPre ⊢
            obtain ⟨c, hL, hE⟩ := bind_success hApplyPre
            simp only [pure, Except.pure, Except.ok.injEq] at hE
            have hEqC : sSigPre = c := by simpa using hE.symm
            subst hEqC
            dsimp only [bind, Except.bind, pure, Except.pure] at hL ⊢
            rw [hL]
          obtain ⟨sAfterRet, hRetPre, _⟩ := applySig_push_pop_self m sSigPre resTypes hResNum
          have hSS : (Wasm.Instruction.call selfIdx).straightSig m locTypes =
              some ((fn.params.toList.map fun e => abiKind e.2).reverse, resTypes) := by
            simp [Wasm.Instruction.straightSig, hSelfSig, resTypes]
          rw [show [Wasm.Instruction.call selfIdx, .ret] = [.call selfIdx] ++ [.ret] from rfl,
            checkTypes_append, checkTypes_single_straight _ _ _ _ _ _ rfl]
          simp only [locTypes] at hSS
          simp only [hSS, hCallPre, bind, Except.bind, Functor.map, Except.map]
          rw [Wasm.Program.checkTypes.eq_def]
          dsimp only [bind, Except.bind, pure, Except.pure]
          rw [hRetPre]; dsimp only
          rw [Wasm.Program.checkTypes.eq_def]
          exact ⟨some { sAfterRet with stack := [], unreachable := true, transfers := 0 :: sAfterRet.transfers },
            rfl, ⟨hEndSt.symm, hEndUnr.symm⟩⟩
        · have hRew : (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel)
              [.call (.declaration callee), .ret]).1 = [.call (.declaration callee), .ret] := by
            simp [rewriteInstructions, hEq]
          rw [hRew] at hPost
          simp only [FirTalos.instructions, FirTalos.instruction] at hPre hPost
          cases hC : callIndex? n (.declaration callee) with
          | none => simp [hC, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hPre
          | some cid =>
              simp only [hC, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hPre hPost
              subst preProg; subst postProg
              have hStep1 : FirTalos.instruction n fn labels (.call (.declaration callee)) = .ok (.call cid) := by
                simp [FirTalos.instruction, hC, pure, Except.pure]
              have hStep2 : FirTalos.instruction n fn labels .ret = .ok .ret := by
                simp [FirTalos.instruction, pure, Except.pure]
              rw [show [Wasm.Instruction.call cid, .ret] = [.call cid] ++ [.ret] from rfl,
                checkTypes_append] at hCTPost ⊢
              obtain ⟨optMid, hM2, hRest2⟩ := bind_success hCTPost
              obtain ⟨optMid1, hM1, hEqM⟩ := checkTypes_single_nonControl_stateEq m n fn labels
                (.call (.declaration callee)) (.call cid) (fun _ _ h => by cases h)
                (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStep1 resTypes lsPre lsPost
                hLblEq hSt optMid hM2
              rw [hM1]; simp only [bind, Except.bind]
              cases optMid with
              | none =>
                  cases optMid1 with
                  | none =>
                      simp only [pure, Except.pure, Except.ok.injEq] at hRest2 ⊢
                      subst optPost; exact ⟨none, rfl, trivial⟩
                  | some _ => cases hEqM
              | some sm2 =>
                  cases optMid1 with
                  | none => cases hEqM
                  | some sm1 =>
                      exact checkTypes_single_nonControl_stateEq m n fn labels .ret .ret
                        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                        hStep2 resTypes lsPre lsPost hLblEq hEqM optPost hRest2
      · by_cases hCase4 : ∃ callee result returned,
            ins = .call (.declaration callee) ∧ rest = [.localSet result, .localGet returned, .ret]
        · rcases hCase4 with ⟨callee, result, returned, rfl, rfl⟩
          by_cases hCond : (callee == fn.name && sameFVar result returned && fn.results.size == 1) = true
          · have hCallee : callee = fn.name := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.1.1
            have hSameR : result.name = returned.name := by
              simp only [Bool.and_eq_true, sameFVar, beq_iff_eq] at hCond; exact hCond.1.2
            have hSz1 : fn.results.size = 1 := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.2
            subst hCallee
            have hResSingle : ∃ resKind, fn.results = #[resKind] := by
              have hLenR : fn.results.toList.length = 1 := by simpa using hSz1
              cases hR : fn.results.toList with
              | nil => rw [hR] at hLenR; cases hLenR
              | cons rk tl =>
                  cases tl with
                  | nil => exact ⟨rk, by rw [← Array.toArray_toList (xs := fn.results), hR]⟩
                  | cons _ _ => rw [hR] at hLenR; cases hLenR
            obtain ⟨resKind, hResEq⟩ := hResSingle
            have hLocKind : findLocalKind? (fn.params.toList ++ fn.locals.toList) result = some resKind := by
              rw [RoundTripMatch.eq_def] at hRTM
              exact hRTM hCond resKind hResEq
            have hRew : (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel)
                [.call (.declaration fn.name), .localSet result, .localGet returned, .ret]).1 =
                restartInstructions fn loopLabel := by
              simp [rewriteInstructions, sameFVar, hSameR, hSz1]
            rw [hRew] at hPost
            rw [← hResLen] at hCTPost
            obtain ⟨sSig, sEnd, hApplyPost, rfl, hEndSt, hEndUnr⟩ :=
              checkTypes_restart m n fn loopLabel labels talosLabels resTypes hNodup hFreshLbl hLen
                postProg hPost sPost optPost hCTPost
            simp only [FirTalos.instructions, FirTalos.instruction, hSelf] at hPre
            cases hL1 : findFVar? (fn.params.toList ++ fn.locals.toList) result with
            | none => simp [hL1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hPre
            | some r1 =>
                have hL2 : findFVar? (fn.params.toList ++ fn.locals.toList) returned = some r1 := by
                  have hEqFV : ∀ (xs : LocalKinds), findFVar? xs result = findFVar? xs returned := by
                    intro xs; induction xs with
                    | nil => rfl
                    | cons hd tl ih => simp [findFVar?, hSameR, ih]
                  rw [← hEqFV, hL1]
                simp only [hL1, hL2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hPre
                subst preProg
                obtain ⟨hR1Lt, hLk1⟩ := findFVar?_eq_findLocalKind? hL1
                have hAtR1 : locTypes[r1]? = some (abiKind resKind) := by
                  have hK : (fn.params.toList ++ fn.locals.toList)[r1].2 = resKind :=
                    Option.some.inj (hLk1.symm.trans hLocKind)
                  rw [show locTypes = (fn.params.toList ++ fn.locals.toList).map (fun e => abiKind e.2) from rfl,
                    List.getElem?_map, List.getElem?_eq_getElem hR1Lt]
                  simp only [Option.map_some, hK]
                have hResTypesEq : resTypes = [abiKind resKind] := by simp [resTypes, hResEq]
                obtain ⟨sSigPre, hApplyPre, _⟩ :=
                  applySig_stateEq m hSt ((fn.params.toList.map fun e => abiKind e.2).reverse, []) sSig hApplyPost
                have hCallPre : sPre.applySig m
                    ((fn.params.toList.map fun e => abiKind e.2).reverse, resTypes) =
                    .ok { sSigPre with stack := some (abiKind resKind) :: sSigPre.stack } := by
                  unfold Wasm.CheckState.applySig at hApplyPre ⊢
                  obtain ⟨c, hL, hE⟩ := bind_success hApplyPre
                  simp only [pure, Except.pure, Except.ok.injEq] at hE
                  have hEqC : sSigPre = c := by simpa using hE.symm
                  subst hEqC
                  dsimp only [bind, Except.bind, pure, Except.pure] at hL ⊢
                  rw [hL, hResTypesEq]; rfl
                have hCompat : Wasm.checkedCompat m (some (abiKind resKind)) (abiKind resKind) = true :=
                  abiKind_vtCompat_self m resKind
                have hSetPop : ({ sSigPre with stack := some (abiKind resKind) :: sSigPre.stack } :
                    Wasm.CheckState).applySig m ([abiKind resKind], []) = .ok sSigPre := by
                  simp [Wasm.CheckState.applySig, Wasm.CheckState.popExpected, hCompat,
                    bind, Except.bind, pure, Except.pure]
                have hDef := abiKind_isDefaultable resKind
                have hSS : (Wasm.Instruction.call selfIdx).straightSig m locTypes =
                    some ((fn.params.toList.map fun e => abiKind e.2).reverse, resTypes) := by
                  simp [Wasm.Instruction.straightSig, hSelfSig, resTypes]
                rw [show [Wasm.Instruction.call selfIdx, .localSet r1, .localGet r1, .ret] =
                    [.call selfIdx] ++ [.localSet r1, .localGet r1, .ret] from rfl,
                  checkTypes_append, checkTypes_single_straight _ _ _ _ _ _ rfl]
                simp only [locTypes] at hSS hAtR1
                simp only [hSS, hCallPre, bind, Except.bind, Functor.map, Except.map]
                rw [Wasm.Program.checkTypes.eq_def]
                dsimp only [bind, Except.bind, pure, Except.pure]
                simp only [hAtR1, hSetPop]
                rw [Wasm.Program.checkTypes.eq_def]
                dsimp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
                simp only [hAtR1, hDef, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  Wasm.CheckState.applySig, forIn_list_nil, List.reverse_cons,
                  List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
                  bind, Except.bind, pure, Except.pure]
                rw [Wasm.Program.checkTypes.eq_def]
                dsimp only [bind, Except.bind, pure, Except.pure]
                simp only [resTypes] at hResTypesEq
                simp only [hResTypesEq, Wasm.CheckState.applySig, Wasm.CheckState.popExpected, hCompat,
                  ↓reduceIte, forIn_list_nil, forIn_list_cons, List.reverse_cons, List.reverse_nil,
                  List.nil_append, List.map_nil, List.nil_append, bind, Except.bind, pure, Except.pure]
                rw [Wasm.Program.checkTypes.eq_def]
                exact ⟨some _, rfl, ⟨hEndSt.symm, hEndUnr.symm⟩⟩
          · have hRew : (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel)
                [.call (.declaration callee), .localSet result, .localGet returned, .ret]).1 =
                [.call (.declaration callee), .localSet result, .localGet returned, .ret] := by
              simp [rewriteInstructions, hCond]
            rw [hRew] at hPost
            simp only [FirTalos.instructions, FirTalos.instruction] at hPre hPost
            cases hC : callIndex? n (.declaration callee) with
            | none => simp [hC, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hPre
            | some cid =>
                cases hL1 : findFVar? (fn.params.toList ++ fn.locals.toList) result with
                | none => simp [hC, hL1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hPre
                | some r1 =>
                    cases hL2 : findFVar? (fn.params.toList ++ fn.locals.toList) returned with
                    | none => simp [hC, hL1, hL2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hPre
                    | some r2 =>
                        simp only [hC, hL1, hL2, bind, Except.bind, pure, Except.pure,
                          Except.ok.injEq] at hPre hPost
                        subst preProg; subst postProg
                        have hChain : ∀ (is : List Fir.Wasm.Instruction) (ws : Wasm.Program),
                            (∀ i ∈ is, (∀ l b, i ≠ .block l b) ∧ (∀ l b, i ≠ .loop l b) ∧ (∀ t e, i ≠ .ifElse t e)) →
                            FirTalos.instructions n fn labels is = .ok ws →
                            ∀ (a b : Wasm.CheckState) (optB : Option Wasm.CheckState), StateEq a b →
                              Wasm.Program.checkTypes m locTypes resTypes lsPost ws b = .ok optB →
                              ∃ optA, Wasm.Program.checkTypes m locTypes resTypes lsPre ws a = .ok optA ∧
                                OptStateEq optA optB := by
                          intro is
                          induction is with
                          | nil =>
                              intro ws _ hI a b optB hAB hCB
                              simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hI
                              subst ws; rw [Wasm.Program.checkTypes] at hCB ⊢
                              simp only [pure, Except.pure, Except.ok.injEq] at hCB; subst optB
                              exact ⟨some a, rfl, hAB⟩
                          | cons i0 ir ihI =>
                              intro ws hNC hI a b optB hAB hCB
                              unfold FirTalos.instructions at hI
                              obtain ⟨w0, hw0, hI⟩ := bind_success hI
                              obtain ⟨wr, hwr, hEq⟩ := bind_success hI
                              simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst ws
                              rw [show w0 :: wr = [w0] ++ wr from rfl, checkTypes_append] at hCB ⊢
                              obtain ⟨om2, hM2, hR2⟩ := bind_success hCB
                              have hNC0 := hNC i0 List.mem_cons_self
                              obtain ⟨om1, hM1, hEqM⟩ := checkTypes_single_nonControl_stateEq m n fn labels
                                i0 w0 hNC0.1 hNC0.2.1 hNC0.2.2 hw0 resTypes lsPre lsPost hLblEq hAB om2 hM2
                              rw [hM1]; simp only [bind, Except.bind]
                              cases om2 with
                              | none =>
                                  cases om1 with
                                  | none =>
                                      simp only [pure, Except.pure, Except.ok.injEq] at hR2 ⊢
                                      subst optB; exact ⟨none, rfl, trivial⟩
                                  | some _ => cases hEqM
                              | some sb =>
                                  cases om1 with
                                  | none => cases hEqM
                                  | some sa =>
                                      exact ihI wr (fun x hx => hNC x (List.mem_cons_of_mem _ hx)) hwr
                                        sa sb optB hEqM hR2
                        exact hChain [.call (.declaration callee), .localSet result, .localGet returned, .ret]
                          [.call cid, .localSet r1, .localGet r2, .ret]
                          (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;>
                                exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩)
                          (by simp [FirTalos.instructions, FirTalos.instruction, hC, hL1, hL2,
                                bind, Except.bind, pure, Except.pure])
                          sPre sPost optPost hSt hCTPost
        · have hSplit : (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel) (ins :: rest)).1 =
              (rewriteInstruction fn loopLabel (restartInstructions fn loopLabel) ins).1 ::
                (rewriteInstructions fn loopLabel (restartInstructions fn loopLabel) rest).1 := by
            rw [rewriteInstructions.eq_def]
            split
            · rename_i c hE; cases hE; exact False.elim (hCase2 ⟨c, rfl, rfl⟩)
            · rename_i c r r' hE; cases hE; exact False.elim (hCase4 ⟨c, r, r', rfl, rfl⟩)
            · rename_i i r _ _ hE; cases hE; rfl
            · rename_i hE; cases hE
          rw [hSplit] at hPost
          unfold FirTalos.instructions at hPre hPost
          obtain ⟨w1, hw1, hPreR⟩ := bind_success hPre
          obtain ⟨ws1, hws1, hEq1⟩ := bind_success hPreR
          simp only [pure, Except.pure, Except.ok.injEq] at hEq1; subst preProg
          obtain ⟨w2, hw2, hPostR⟩ := bind_success hPost
          obtain ⟨ws2, hws2, hEq2⟩ := bind_success hPostR
          simp only [pure, Except.pure, Except.ok.injEq] at hEq2; subst postProg
          have hRTMUnf : (match ins with
              | .block _ body | .loop _ body => RoundTripMatch fn body
              | .ifElse thn els => RoundTripMatch fn thn ∧ RoundTripMatch fn els
              | _ => True) ∧ RoundTripMatch fn rest := by
            rw [RoundTripMatch.eq_def] at hRTM
            split at hRTM
            · rename_i hE; cases hE
            · rename_i c r r' hE; cases hE; exact False.elim (hCase4 ⟨c, r, r', rfl, rfl⟩)
            · rename_i i r _ hE; cases hE; cases ins <;> exact hRTM
          have hFreshRest : ∀ l ∈ boundLabels rest, l.name ≠ loopLabel.name := by
            intro l hl
            apply hFreshXs l
            cases ins <;> simp [boundLabels, hl]
          rw [show w1 :: ws1 = [w1] ++ ws1 from rfl, checkTypes_append]
          rw [show w2 :: ws2 = [w2] ++ ws2 from rfl, checkTypes_append] at hCTPost
          obtain ⟨optMidPost, hCTHeadPost, hCTRestPost⟩ := bind_success hCTPost
          have hHeadStep : ∃ optMidPre,
              Wasm.Program.checkTypes m locTypes resTypes lsPre [w1] sPre = .ok optMidPre ∧
              OptStateEq optMidPre optMidPost := by
            cases ins with
            | block lbl body =>
                simp only [rewriteInstruction, FirTalos.instruction] at hw1 hw2
                obtain ⟨b1, hb1, hEqB1⟩ := bind_success hw1
                obtain ⟨b2, hb2, hEqB2⟩ := bind_success hw2
                simp only [pure, Except.pure, Except.ok.injEq] at hEqB1 hEqB2
                subst w1; subst w2
                have hLblFresh : lbl.name ≠ loopLabel.name :=
                  hFreshXs lbl (by simp [boundLabels])
                have hFreshBody : ∀ l ∈ boundLabels body, l.name ≠ loopLabel.name :=
                  fun l hl => hFreshXs l (by simp [boundLabels, hl])
                have hFreshLbl' : ∀ l, some l ∈ (some lbl :: labels) → l.name ≠ loopLabel.name := by
                  intro l hl
                  rcases List.mem_cons.mp hl with h1 | h2
                  · cases h1; exact hLblFresh
                  · exact hFreshLbl l h2
                have hAllZ' : ∀ d < (some lbl :: labels).length,
                    ((0, some []) :: talosLabels)[d]? = some (0, some []) := by
                  intro d hd
                  cases d with
                  | zero => rfl
                  | succ d' => exact hAllZero d' (by simp at hd; omega)
                rw [Wasm.Program.checkTypes] at hCTHeadPost ⊢
                simp only [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock,
                  Wasm.declaredTypes?, List.length_nil, ↓reduceIte, Wasm.CheckState.applySig,
                  forIn_list_nil, List.reverse_nil, List.map_nil, List.nil_append,
                  bind, Except.bind, pure, Except.pure] at hCTHeadPost ⊢
                cases hSub2 : Wasm.Program.checkTypes m locTypes resTypes
                    ((0, some []) :: lsPost) b2
                    { stack := [], unreachable := false, initialized := sPost.initialized } with
                | error _ => rw [hSub2] at hCTHeadPost; cases hCTHeadPost
                | ok optB2 =>
                    rw [hSub2] at hCTHeadPost
                    obtain ⟨optB1, hSub1, hEqB⟩ := checkTypes_invert_rewrite m n fn loopLabel hNodup
                      selfIdx hSelf hSelfSig (some lbl :: labels) ((0, some []) :: talosLabels)
                      hFreshLbl' (by simp [hLen]) hAllZ' body b1 b2 hFreshBody hRTMUnf.1 hb1 hb2
                      { stack := [], unreachable := false, initialized := sPre.initialized }
                      { stack := [], unreachable := false, initialized := sPost.initialized }
                      ⟨rfl, rfl⟩ optB2 hSub2
                    change Wasm.Program.checkTypes m locTypes resTypes ((0, some []) :: lsPre) b1 _ = _ at hSub1
                    rw [hSub1]; dsimp only
                    cases optB2 with
                    | none =>
                        cases optB1 with
                        | none =>
                            simp only [Except.ok.injEq] at hCTHeadPost; subst optMidPost
                            exact ⟨none, rfl, trivial⟩
                        | some _ => cases hEqB
                    | some sb2 =>
                        cases optB1 with
                        | none => cases hEqB
                        | some sb1 =>
                            dsimp only at hCTHeadPost ⊢
                            rw [requireTypes_stateEq m hEqB []]
                            cases hReq : sb2.requireTypes m [] with
                            | error _ => rw [hReq] at hCTHeadPost; cases hCTHeadPost
                            | ok fl =>
                                rw [hReq] at hCTHeadPost; dsimp only at hCTHeadPost ⊢
                                rw [Wasm.Program.checkTypes.eq_def] at hCTHeadPost ⊢
                                simp only [pure, Except.pure, Except.ok.injEq] at hCTHeadPost
                                subst optMidPost
                                exact ⟨some _, rfl, ⟨by simp [hSt.1], hSt.2⟩⟩
            | loop lbl body =>
                simp only [rewriteInstruction, FirTalos.instruction] at hw1 hw2
                obtain ⟨b1, hb1, hEqB1⟩ := bind_success hw1
                obtain ⟨b2, hb2, hEqB2⟩ := bind_success hw2
                simp only [pure, Except.pure, Except.ok.injEq] at hEqB1 hEqB2
                subst w1; subst w2
                have hLblFresh : lbl.name ≠ loopLabel.name :=
                  hFreshXs lbl (by simp [boundLabels])
                have hFreshBody : ∀ l ∈ boundLabels body, l.name ≠ loopLabel.name :=
                  fun l hl => hFreshXs l (by simp [boundLabels, hl])
                have hFreshLbl' : ∀ l, some l ∈ (some lbl :: labels) → l.name ≠ loopLabel.name := by
                  intro l hl
                  rcases List.mem_cons.mp hl with h1 | h2
                  · cases h1; exact hLblFresh
                  · exact hFreshLbl l h2
                have hAllZ' : ∀ d < (some lbl :: labels).length,
                    ((0, some []) :: talosLabels)[d]? = some (0, some []) := by
                  intro d hd
                  cases d with
                  | zero => rfl
                  | succ d' => exact hAllZero d' (by simp at hd; omega)
                rw [Wasm.Program.checkTypes] at hCTHeadPost ⊢
                simp only [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock,
                  Wasm.declaredTypes?, List.length_nil, ↓reduceIte, Wasm.CheckState.applySig,
                  forIn_list_nil, List.reverse_nil, List.map_nil, List.nil_append,
                  bind, Except.bind, pure, Except.pure] at hCTHeadPost ⊢
                cases hSub2 : Wasm.Program.checkTypes m locTypes resTypes
                    ((0, some []) :: lsPost) b2
                    { stack := [], unreachable := false, initialized := sPost.initialized } with
                | error _ => rw [hSub2] at hCTHeadPost; cases hCTHeadPost
                | ok optB2 =>
                    rw [hSub2] at hCTHeadPost
                    obtain ⟨optB1, hSub1, hEqB⟩ := checkTypes_invert_rewrite m n fn loopLabel hNodup
                      selfIdx hSelf hSelfSig (some lbl :: labels) ((0, some []) :: talosLabels)
                      hFreshLbl' (by simp [hLen]) hAllZ' body b1 b2 hFreshBody hRTMUnf.1 hb1 hb2
                      { stack := [], unreachable := false, initialized := sPre.initialized }
                      { stack := [], unreachable := false, initialized := sPost.initialized }
                      ⟨rfl, rfl⟩ optB2 hSub2
                    change Wasm.Program.checkTypes m locTypes resTypes ((0, some []) :: lsPre) b1 _ = _ at hSub1
                    rw [hSub1]; dsimp only
                    cases optB2 with
                    | none =>
                        cases optB1 with
                        | none =>
                            simp only [Except.ok.injEq] at hCTHeadPost; subst optMidPost
                            exact ⟨none, rfl, trivial⟩
                        | some _ => cases hEqB
                    | some sb2 =>
                        cases optB1 with
                        | none => cases hEqB
                        | some sb1 =>
                            dsimp only at hCTHeadPost ⊢
                            rw [requireTypes_stateEq m hEqB []]
                            cases hReq : sb2.requireTypes m [] with
                            | error _ => rw [hReq] at hCTHeadPost; cases hCTHeadPost
                            | ok fl =>
                                rw [hReq] at hCTHeadPost; dsimp only at hCTHeadPost ⊢
                                rw [Wasm.Program.checkTypes.eq_def] at hCTHeadPost ⊢
                                simp only [pure, Except.pure, Except.ok.injEq] at hCTHeadPost
                                subst optMidPost
                                exact ⟨some _, rfl, ⟨by simp [hSt.1], hSt.2⟩⟩
            | ifElse thn els =>
                simp only [rewriteInstruction, FirTalos.instruction] at hw1 hw2
                obtain ⟨t1, ht1, hw1⟩ := bind_success hw1
                obtain ⟨e1, he1, hEq1'⟩ := bind_success hw1
                obtain ⟨t2, ht2, hw2⟩ := bind_success hw2
                obtain ⟨e2, he2, hEq2'⟩ := bind_success hw2
                simp only [pure, Except.pure, Except.ok.injEq] at hEq1' hEq2'
                subst w1; subst w2
                have hFreshT : ∀ l ∈ boundLabels thn, l.name ≠ loopLabel.name :=
                  fun l hl => hFreshXs l (by simp [boundLabels, hl])
                have hFreshE : ∀ l ∈ boundLabels els, l.name ≠ loopLabel.name :=
                  fun l hl => hFreshXs l (by simp [boundLabels, hl])
                have hFreshLbl' : ∀ l, some l ∈ (none :: labels) → l.name ≠ loopLabel.name := by
                  intro l hl
                  rcases List.mem_cons.mp hl with h1 | h2
                  · cases h1
                  · exact hFreshLbl l h2
                have hAllZ' : ∀ d < (none :: labels).length,
                    ((0, some []) :: talosLabels)[d]? = some (0, some []) := by
                  intro d hd
                  cases d with
                  | zero => rfl
                  | succ d' => exact hAllZero d' (by simp at hd; omega)
                rw [Wasm.Program.checkTypes] at hCTHeadPost ⊢
                simp only [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock,
                  Wasm.declaredTypes?, List.length_nil, ↓reduceIte, Wasm.CheckState.applySig,
                  forIn_list_nil, List.reverse_nil, List.map_nil, List.nil_append,
                  bind, Except.bind, pure, Except.pure] at hCTHeadPost ⊢
                cases hCond2 : sPost.popExpected m .i32 with
                | error _ => rw [hCond2] at hCTHeadPost; cases hCTHeadPost
                | ok ac2 =>
                    rw [hCond2] at hCTHeadPost
                    obtain ⟨ac1, hCond1, hEqAC⟩ := (popExpected_stateEq m hSt .i32).2 ac2 hCond2
                    rw [hCond1]
                    cases hT2 : Wasm.Program.checkTypes m locTypes resTypes
                        ((0, some []) :: lsPost) t2
                        { stack := [], unreachable := false, initialized := sPost.initialized } with
                    | error _ => rw [hT2] at hCTHeadPost; cases hCTHeadPost
                    | ok optT2 =>
                        rw [hT2] at hCTHeadPost
                        obtain ⟨optT1, hT1, hEqT⟩ := checkTypes_invert_rewrite m n fn loopLabel hNodup
                          selfIdx hSelf hSelfSig (none :: labels) ((0, some []) :: talosLabels)
                          hFreshLbl' (by simp [hLen]) hAllZ' thn t1 t2 hFreshT hRTMUnf.1.1 ht1 ht2
                          { stack := [], unreachable := false, initialized := sPre.initialized }
                          { stack := [], unreachable := false, initialized := sPost.initialized }
                          ⟨rfl, rfl⟩ optT2 hT2
                        change Wasm.Program.checkTypes m locTypes resTypes ((0, some []) :: lsPre) t1 _ = _ at hT1
                        rw [hT1]; dsimp only
                        cases optT2 with
                        | none =>
                            cases optT1 with
                            | none =>
                                simp only [Except.ok.injEq] at hCTHeadPost; subst optMidPost
                                exact ⟨none, rfl, trivial⟩
                            | some _ => cases hEqT
                        | some st2 =>
                            cases optT1 with
                            | none => cases hEqT
                            | some st1 =>
                                cases hE2 : Wasm.Program.checkTypes m locTypes resTypes
                                    ((0, some []) :: lsPost) e2
                                    { stack := [], unreachable := false, initialized := sPost.initialized } with
                                | error _ => rw [hE2] at hCTHeadPost; cases hCTHeadPost
                                | ok optE2 =>
                                    rw [hE2] at hCTHeadPost
                                    obtain ⟨optE1, hE1, hEqE⟩ := checkTypes_invert_rewrite m n fn loopLabel
                                      hNodup selfIdx hSelf hSelfSig (none :: labels)
                                      ((0, some []) :: talosLabels) hFreshLbl' (by simp [hLen]) hAllZ'
                                      els e1 e2 hFreshE hRTMUnf.1.2 he1 he2
                                      { stack := [], unreachable := false, initialized := sPre.initialized }
                                      { stack := [], unreachable := false, initialized := sPost.initialized }
                                      ⟨rfl, rfl⟩ optE2 hE2
                                    change Wasm.Program.checkTypes m locTypes resTypes ((0, some []) :: lsPre) e1 _ = _ at hE1
                                    rw [hE1]; dsimp only
                                    cases optE2 with
                                    | none =>
                                        cases optE1 with
                                        | none =>
                                            simp only [Except.ok.injEq] at hCTHeadPost; subst optMidPost
                                            exact ⟨none, rfl, trivial⟩
                                        | some _ => cases hEqE
                                    | some se2 =>
                                        cases optE1 with
                                        | none => cases hEqE
                                        | some se1 =>
                                            dsimp only at hCTHeadPost ⊢
                                            rw [requireTypes_stateEq m hEqT [], requireTypes_stateEq m hEqE []]
                                            cases hReqT : st2.requireTypes m [] with
                                            | error _ => rw [hReqT] at hCTHeadPost; cases hCTHeadPost
                                            | ok rt =>
                                                rw [hReqT] at hCTHeadPost
                                                have hRTNil : rt = [] := by
                                                  unfold Wasm.CheckState.requireTypes at hReqT
                                                  obtain ⟨_, _, hReqT⟩ := bind_success hReqT
                                                  obtain ⟨_, _, hReqT⟩ := bind_success hReqT
                                                  simp only [List.reverse_nil, List.map_nil, pure,
                                                    Except.pure, Except.ok.injEq] at hReqT
                                                  exact hReqT.symm
                                                cases hReqE : se2.requireTypes m [] with
                                                | error _ => rw [hReqE] at hCTHeadPost; cases hCTHeadPost
                                                | ok re =>
                                                    rw [hReqE] at hCTHeadPost; dsimp only at hCTHeadPost ⊢
                                                    rw [hRTNil] at hCTHeadPost ⊢
                                                    simp only [List.zip_nil_left, forIn_list_nil,
                                                      pure, Except.pure] at hCTHeadPost ⊢
                                                    rw [Wasm.Program.checkTypes.eq_def] at hCTHeadPost ⊢
                                                    simp only [pure, Except.pure, Except.ok.injEq] at hCTHeadPost
                                                    subst optMidPost
                                                    exact ⟨some _, rfl, ⟨by simp [hEqAC.1], hSt.2⟩⟩
            | _ =>
                simp only [rewriteInstruction] at hw2
                have hEqW : w1 = w2 := Except.ok.inj
                  ((instruction_nonControl_eq_append n fn labels [some loopLabel] _ w1
                    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                    hw1).symm.trans hw2)
                subst hEqW
                exact checkTypes_single_nonControl_stateEq m n fn labels _ w1
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                  hw1 resTypes lsPre lsPost hLblEq hSt optMidPost hCTHeadPost
          obtain ⟨optMidPre, hM1, hEqM⟩ := hHeadStep
          rw [hM1]; simp only [bind, Except.bind]
          cases optMidPost with
          | none =>
              cases optMidPre with
              | none =>
                  simp only [pure, Except.pure, Except.ok.injEq] at hCTRestPost ⊢
                  subst optPost; exact ⟨none, rfl, trivial⟩
              | some _ => cases hEqM
          | some sm2 =>
              cases optMidPre with
              | none => cases hEqM
              | some sm1 =>
                  exact checkTypes_invert_rewrite m n fn loopLabel hNodup selfIdx hSelf hSelfSig
                    labels talosLabels hFreshLbl hLen hAllZero rest ws1 ws2 hFreshRest hRTMUnf.2
                    hws1 hws2 sm1 sm2 hEqM optPost hCTRestPost
termination_by sizeOf xs

/-! ### Stack-height agreement between FIR `checkInstructions` and Talos `Program.checkTypes` -/

private theorem checkInstructions_none_fallthrough (ctx : Fir.Wasm.CheckContext)
    (xs : List Fir.Wasm.Instruction) (fl : Flow)
    (h : checkInstructions ctx none xs = .ok fl) : fl.fallthrough = none := by
  induction xs generalizing fl with
  | nil =>
      simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at h
      rw [← h]
  | cons ins rest ih =>
      obtain ⟨f1, f2, h1, h2, rfl⟩ := checkInstructions_cons_ok h
      have hF1 : f1.fallthrough = none := by
        cases ins <;>
          simp [checkInstruction, checkUnaryPhysical, checkBinaryPhysical, checkLoadPhysical,
            checkStorePhysical, bind, Except.bind, pure, Except.pure] at h1
        all_goals
          try (cases h1; rfl)
          repeat (first | contradiction | split at h1 | (cases h1; rfl))
      rw [hF1] at h2
      exact ih f2 h2

private theorem applySig_height (m : Wasm.Module) (s s' : Wasm.CheckState)
    (pops pushes : List Wasm.ValueType)
    (hUnr : s.unreachable = false)
    (hOk : s.applySig m (pops, pushes) = .ok s') :
    s'.unreachable = false ∧ pops.length ≤ s.stack.length ∧
      s'.stack.length = s.stack.length - pops.length + pushes.length := by
  unfold Wasm.CheckState.applySig at hOk
  obtain ⟨c, hLoop, hEq⟩ := bind_success hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hEq
  have go : ∀ (xs : List Wasm.ValueType) (a b : Wasm.CheckState),
      a.unreachable = false →
      (forIn (m := Except String) xs a (fun t cur => do
        let cur' ← cur.popExpected m t; pure (.yield cur'))) = .ok b →
      b.unreachable = false ∧ xs.length ≤ a.stack.length ∧ b.stack.length = a.stack.length - xs.length := by
    intro xs
    induction xs with
    | nil =>
        intro a b ha hL
        simp only [forIn_list_nil, pure, Except.pure,
          Except.ok.injEq] at hL; subst b; exact ⟨ha, by simp, by simp⟩
    | cons t rest ih =>
        intro a b ha hL
        simp only [forIn_list_cons, bind, Except.bind,
          pure, Except.pure] at hL
        cases hP : a.popExpected m t with
        | error _ => rw [hP] at hL; cases hL
        | ok mid =>
            rw [hP] at hL
            have hMid : mid.unreachable = false ∧ 1 ≤ a.stack.length ∧ mid.stack.length = a.stack.length - 1 := by
              unfold Wasm.CheckState.popExpected at hP
              cases hSt : a.stack with
              | nil => rw [hSt, ha] at hP; simp at hP
              | cons actual tl =>
                  rw [hSt] at hP
                  cases hC : Wasm.checkedCompat m actual t with
                  | false => simp [hC] at hP
                  | true => simp [hC] at hP; subst mid; simp [ha]
            obtain ⟨hbU, hLe, hLen⟩ := ih mid b hMid.1 hL
            exact ⟨hbU, by simp; omega, by simp; omega⟩
  obtain ⟨hcU, hLe, hLen⟩ := go pops s c hUnr hLoop
  rw [← hEq]
  exact ⟨hcU, hLe, by simp [hLen]; omega⟩

private theorem popKinds_len {fnName : Name} {stk expected rem : OperandStack}
    (h : popKinds fnName stk expected = .ok rem) :
    expected.length ≤ stk.length ∧ rem.length = stk.length - expected.length := by
  unfold popKinds at h
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rename_i hNotLt
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h, List.length_take]
      omega
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem stackEquivalent_length {a b : OperandStack}
    (h : stackEquivalent a b = true) : a.length = b.length := by
  unfold stackEquivalent at h
  have h1 := (Bool.and_eq_true_iff.mp h).1
  unfold stackMatches at h1
  simpa using (Bool.and_eq_true_iff.mp h1).1

private theorem checkUnaryPhysical_fall {ctx : CheckContext} {st0 stMid : OperandStack}
    {inTy : Fir.Wasm.ValueType} {outKind : AbiKind} {fl : Flow}
    (h : checkUnaryPhysical ctx (some st0) inTy outKind = .ok fl)
    (hF : fl.fallthrough = some stMid) :
    1 ≤ st0.length ∧ stMid.length = st0.length := by
  unfold checkUnaryPhysical at h
  simp only [Option.mapM, bind, Except.bind, Functor.map, Except.map] at h
  cases hE : st0.isEmpty with
  | true => simp [hE, throw, throwThe, MonadExceptOf.throw] at h
  | false =>
      have hPos : 1 ≤ st0.length := by
        cases st0 with | nil => simp at hE | cons _ _ => simp
      simp only [hE, Bool.false_eq_true, ↓reduceIte] at h
      cases hGL : st0.getLast? with
      | none => simp [hGL, throw, throwThe, MonadExceptOf.throw] at h
      | some op =>
          simp only [hGL] at h
          by_cases hTy : (op.valueType == inTy) = true
          · simp only [hTy, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
            rw [← h] at hF; cases hF; simp [List.length_take]; omega
          · simp [hTy, throw, throwThe, MonadExceptOf.throw] at h

private theorem checkBinaryPhysical_fall {ctx : CheckContext} {st0 stMid : OperandStack}
    {inTy : Fir.Wasm.ValueType} {outKind : AbiKind} {fl : Flow}
    (h : checkBinaryPhysical ctx (some st0) inTy outKind = .ok fl)
    (hF : fl.fallthrough = some stMid) :
    2 ≤ st0.length ∧ stMid.length = st0.length - 1 := by
  unfold checkBinaryPhysical at h
  simp only [Option.mapM, bind, Except.bind, Functor.map, Except.map] at h
  by_cases hLt : st0.length < 2
  · simp [hLt, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hLt, ↓reduceIte] at h
    by_cases hAll : ((st0.drop (st0.length - 2)).all fun x => x.valueType == inTy) = true
    · simp only [hAll, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      rw [← h] at hF; cases hF; simp [List.length_take]; omega
    · simp [hAll, throw, throwThe, MonadExceptOf.throw] at h

private theorem checkLoadPhysical_fall {ctx : CheckContext} {st0 stMid : OperandStack}
    {outKind : AbiKind} {fl : Flow}
    (h : checkLoadPhysical ctx (some st0) outKind = .ok fl)
    (hF : fl.fallthrough = some stMid) :
    1 ≤ st0.length ∧ stMid.length = st0.length := by
  unfold checkLoadPhysical at h
  simp only [Option.mapM, bind, Except.bind, Functor.map, Except.map] at h
  split at h
  · cases hE : st0.isEmpty with
    | true => simp [hE, throw, throwThe, MonadExceptOf.throw] at h
    | false =>
        have hPos : 1 ≤ st0.length := by
          cases st0 with | nil => simp at hE | cons _ _ => simp
        simp only [hE, Bool.false_eq_true, ↓reduceIte] at h
        cases hGL : st0.getLast? with
        | none => simp [hGL, throw, throwThe, MonadExceptOf.throw] at h
        | some op =>
            simp only [hGL] at h
            by_cases hTy : (op.valueType == Fir.Wasm.ValueType.i32) = true
            · simp only [hTy, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
              rw [← h] at hF; cases hF; simp [List.length_take]; omega
            · simp [hTy, throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem checkStorePhysical_fall {ctx : CheckContext} {st0 stMid : OperandStack}
    {val : AbiKind} {fl : Flow}
    (h : checkStorePhysical ctx (some st0) val = .ok fl)
    (hF : fl.fallthrough = some stMid) :
    2 ≤ st0.length ∧ stMid.length = st0.length - 2 := by
  unfold checkStorePhysical at h
  simp only [Option.mapM, bind, Except.bind, Functor.map, Except.map] at h
  split at h
  · cases hPop : popKinds ctx.function.name st0 [.uint32, val] with
    | error _ => simp [hPop] at h
    | ok rem =>
        have hL := popKinds_len hPop
        simp only [hPop, pure, Except.pure, Except.ok.injEq] at h
        rw [← h] at hF; cases hF
        simpa using hL
  · simp [throw, throwThe, MonadExceptOf.throw] at h

set_option maxHeartbeats 800000 in
/-- Stack-height delta agreement for every straight-line numeric/memory/conversion instruction. -/
private theorem checkInstruction_straight_height
    {m : Wasm.Module} {n : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {checkLabels : List LabelTarget}
    {ins : Fir.Wasm.Instruction} {w : Wasm.Instruction}
    {st0 stMid : OperandStack} {f1 : Flow} {sig : List Wasm.ValueType × List Wasm.ValueType}
    (hNotBlock : ∀ l b, ins ≠ .block l b) (hNotLoop : ∀ l b, ins ≠ .loop l b)
    (hNotIf : ∀ t e, ins ≠ .ifElse t e) (hNotBr : ∀ l, ins ≠ .br l)
    (hNotRet : ins ≠ .ret) (hNotUnr : ins ≠ .unreachable)
    (hNotLG : ∀ f, ins ≠ .localGet f) (hNotLGO : ∀ f, ins ≠ .localGetObject f)
    (hNotLS : ∀ f, ins ≠ .localSet f) (hNotCall : ∀ t, ins ≠ .call t)
    (hNotGG : ∀ i k, ins ≠ .globalGet i k) (hNotGS : ∀ i k, ins ≠ .globalSet i k)
    (hC1 : checkInstruction { validationContext n.checkIndex n fn with labels := checkLabels }
      (some st0) ins = .ok f1)
    (hF1 : f1.fallthrough = some stMid)
    (hw : FirTalos.instruction n fn labels ins = .ok w)
    (hSS : w.straightSig m ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2) = some sig) :
    sig.1.length ≤ st0.length ∧ stMid.length = st0.length - sig.1.length + sig.2.length := by
  cases ins with
  | block l b => exact False.elim (hNotBlock l b rfl)
  | loop l b => exact False.elim (hNotLoop l b rfl)
  | ifElse t e => exact False.elim (hNotIf t e rfl)
  | br l => exact False.elim (hNotBr l rfl)
  | ret => exact False.elim (hNotRet rfl)
  | unreachable => exact False.elim (hNotUnr rfl)
  | localGet f => exact False.elim (hNotLG f rfl)
  | localGetObject f => exact False.elim (hNotLGO f rfl)
  | localSet f => exact False.elim (hNotLS f rfl)
  | call t => exact False.elim (hNotCall t rfl)
  | globalGet i k => exact False.elim (hNotGG i k rfl)
  | globalSet i k => exact False.elim (hNotGS i k rfl)
  | i32Const _ _ | i64Const _ _ | f32Const _ | f64Const _ =>
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w
      simp only [Wasm.Instruction.straightSig, Option.some.injEq] at hSS; subst sig
      simp only [checkInstruction, Option.map_some] at hC1
      first
      | (cases hC1; cases hF1; simp)
      | (split at hC1
         · simp only [pure, Except.pure, Except.ok.injEq] at hC1; rw [← hC1] at hF1; cases hF1; simp
         · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1)
  | i32Eq =>
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w
      simp only [Wasm.Instruction.straightSig, Option.some.injEq] at hSS; subst sig
      simp only [checkInstruction, Option.mapM, bind, Except.bind, Functor.map, Except.map] at hC1
      by_cases hLt : st0.length < 2
      · simp [hLt, throw, throwThe, MonadExceptOf.throw] at hC1
      · simp only [hLt, ↓reduceIte] at hC1
        cases hG0 : (st0.drop (st0.length - 2))[0]? with
        | none => simp [hG0, throw, throwThe, MonadExceptOf.throw] at hC1
        | some l0 =>
            simp only [hG0] at hC1
            cases hG1 : (st0.drop (st0.length - 2))[1]? with
            | none => simp [hG1, throw, throwThe, MonadExceptOf.throw] at hC1
            | some r0 =>
                simp only [hG1] at hC1
                by_cases hCond :
                    (l0.valueType == Fir.Wasm.ValueType.i32 &&
                     r0.valueType == Fir.Wasm.ValueType.i32 &&
                     l0.refines r0 && r0.refines l0) = true
                · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hC1
                  rw [← hC1] at hF1; cases hF1; simp [List.length_take]; omega
                · simp [hCond, throw, throwThe, MonadExceptOf.throw] at hC1
  | memorySize =>
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w
      simp only [Wasm.Instruction.straightSig, Option.map] at hSS
      cases hMM : m.memory with
      | none => simp [hMM] at hSS
      | some _ =>
          simp only [hMM, Option.some.injEq] at hSS; subst sig
          simp only [checkInstruction, Option.map_some] at hC1
          split at hC1
          · simp only [pure, Except.pure, Except.ok.injEq] at hC1; rw [← hC1] at hF1; cases hF1; simp
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
  | memoryGrow =>
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w
      simp only [Wasm.Instruction.straightSig, Option.map] at hSS
      cases hMM : m.memory with
      | none => simp [hMM] at hSS
      | some _ =>
          simp only [hMM, Option.some.injEq] at hSS; subst sig
          simp only [checkInstruction, Option.mapM, bind, Except.bind, Functor.map, Except.map] at hC1
          split at hC1
          · cases hPop : popKinds fn.name st0 [.uint32] with
            | error _ => simp [hPop, validationContext] at hC1
            | ok rem =>
                have hPL := popKinds_len hPop
                simp only [List.length_singleton] at hPL
                simp only [hPop, validationContext, pure, Except.pure, Except.ok.injEq] at hC1
                rw [← hC1] at hF1; cases hF1; simp [hPL.2]; omega
          · simp [throw, throwThe, MonadExceptOf.throw] at hC1
  | i32ReinterpretF32 _ =>
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w
      simp only [Wasm.Instruction.straightSig, Option.some.injEq] at hSS; subst sig
      simp only [checkInstruction, Option.mapM, bind, Except.bind, Functor.map, Except.map] at hC1
      split at hC1
      · cases hE : st0.isEmpty with
        | true => simp [hE, throw, throwThe, MonadExceptOf.throw] at hC1
        | false =>
            have hPos : 1 ≤ st0.length := by cases st0 with | nil => simp at hE | cons _ _ => simp
            simp only [hE, Bool.false_eq_true, ↓reduceIte] at hC1
            cases hGL : st0.getLast? with
            | none => simp [hGL, throw, throwThe, MonadExceptOf.throw] at hC1
            | some op =>
                simp only [hGL] at hC1
                by_cases hTy : (op.valueType == Fir.Wasm.ValueType.f32) = true
                · simp only [hTy, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hC1
                  rw [← hC1] at hF1; cases hF1; simp [List.length_take]; omega
                · simp [hTy, throw, throwThe, MonadExceptOf.throw] at hC1
      · simp [throw, throwThe, MonadExceptOf.throw] at hC1
  | i64ReinterpretF64 _ =>
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w
      simp only [Wasm.Instruction.straightSig, Option.some.injEq] at hSS; subst sig
      simp only [checkInstruction, Option.mapM, bind, Except.bind, Functor.map, Except.map] at hC1
      split at hC1
      · cases hE : st0.isEmpty with
        | true => simp [hE, throw, throwThe, MonadExceptOf.throw] at hC1
        | false =>
            have hPos : 1 ≤ st0.length := by cases st0 with | nil => simp at hE | cons _ _ => simp
            simp only [hE, Bool.false_eq_true, ↓reduceIte] at hC1
            cases hGL : st0.getLast? with
            | none => simp [hGL, throw, throwThe, MonadExceptOf.throw] at hC1
            | some op =>
                simp only [hGL] at hC1
                by_cases hTy : (op.valueType == Fir.Wasm.ValueType.f64) = true
                · simp only [hTy, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hC1
                  rw [← hC1] at hF1; cases hF1; simp [List.length_take]; omega
                · simp [hTy, throw, throwThe, MonadExceptOf.throw] at hC1
      · simp [throw, throwThe, MonadExceptOf.throw] at hC1
  | f32ReinterpretI32 _ =>
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w
      simp only [Wasm.Instruction.straightSig, Option.some.injEq] at hSS; subst sig
      simp only [checkInstruction, Option.mapM, bind, Except.bind, Functor.map, Except.map] at hC1
      split at hC1
      · cases hE : st0.isEmpty with
        | true => simp [hE, throw, throwThe, MonadExceptOf.throw] at hC1
        | false =>
            have hPos : 1 ≤ st0.length := by cases st0 with | nil => simp at hE | cons _ _ => simp
            simp only [hE, Bool.false_eq_true, ↓reduceIte] at hC1
            cases hGL : st0.getLast? with
            | none => simp [hGL, throw, throwThe, MonadExceptOf.throw] at hC1
            | some op =>
                simp only [hGL] at hC1
                by_cases hTy : (op.valueType == Fir.Wasm.ValueType.i32) = true
                · simp only [hTy, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hC1
                  rw [← hC1] at hF1; cases hF1; simp [List.length_take]; omega
                · simp [hTy, throw, throwThe, MonadExceptOf.throw] at hC1
      · simp [throw, throwThe, MonadExceptOf.throw] at hC1
  | f64ReinterpretI64 _ =>
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w
      simp only [Wasm.Instruction.straightSig, Option.some.injEq] at hSS; subst sig
      simp only [checkInstruction, Option.mapM, bind, Except.bind, Functor.map, Except.map] at hC1
      split at hC1
      · cases hE : st0.isEmpty with
        | true => simp [hE, throw, throwThe, MonadExceptOf.throw] at hC1
        | false =>
            have hPos : 1 ≤ st0.length := by cases st0 with | nil => simp at hE | cons _ _ => simp
            simp only [hE, Bool.false_eq_true, ↓reduceIte] at hC1
            cases hGL : st0.getLast? with
            | none => simp [hGL, throw, throwThe, MonadExceptOf.throw] at hC1
            | some op =>
                simp only [hGL] at hC1
                by_cases hTy : (op.valueType == Fir.Wasm.ValueType.i64) = true
                · simp only [hTy, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hC1
                  rw [← hC1] at hF1; cases hF1; simp [List.length_take]; omega
                · simp [hTy, throw, throwThe, MonadExceptOf.throw] at hC1
      · simp [throw, throwThe, MonadExceptOf.throw] at hC1
  | i32Load _ _ | i32Load8S _ _ | i32Load8U _ _ | i32Load16S _ _ | i32Load16U _ _
  | i64Load _ _ | i64Load8S _ _ | i64Load8U _ _ | i64Load16S _ _ | i64Load16U _ _
  | i64Load32S _ _ | i64Load32U _ _ | f32Load _ | f64Load _
  | i32Store8 _ _ | i32Store16 _ _ | i32Store _ _
  | i64Store8 _ _ | i64Store16 _ _ | i64Store32 _ _ | i64Store _ _
  | f32Store _ | f64Store _ =>
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w
      simp only [Wasm.Instruction.straightSig, Wasm.Instruction.scalarMemorySig,
        Wasm.Instruction.simdMemorySig, Option.orElse, Option.bind] at hSS
      cases hMM : m.memory with
      | none => simp [hMM] at hSS
      | some _ =>
          simp only [hMM, Option.some.injEq] at hSS; subst sig
          simp only [checkInstruction] at hC1
          first
          | (have ⟨h1, h2⟩ := checkLoadPhysical_fall hC1 hF1; simp; omega)
          | (have ⟨h1, h2⟩ := checkStorePhysical_fall hC1 hF1; simp; omega)
          | (split at hC1
             · first
               | (have ⟨h1, h2⟩ := checkLoadPhysical_fall hC1 hF1; simp; omega)
               | (have ⟨h1, h2⟩ := checkStorePhysical_fall hC1 hF1; simp; omega)
             · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1)
  | _ =>
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w
      simp only [Wasm.Instruction.straightSig, Option.some.injEq] at hSS; subst sig
      simp only [checkInstruction] at hC1
      first
      | (have ⟨h1, h2⟩ := checkUnaryPhysical_fall hC1 hF1; simp; omega)
      | (have ⟨h1, h2⟩ := checkBinaryPhysical_fall hC1 hF1; simp; omega)
      | (split at hC1
         · have ⟨h1, h2⟩ := checkUnaryPhysical_fall hC1 hF1; simp; omega
         · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1)

private theorem checkTypes_height_of_checkInstructions
    {m : Wasm.Module} {n : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (hSigMatch : ∀ target idx sig,
      callIndex? n target = some idx → n.callSignature? target = some sig →
      m.funcSig? idx = some
        { params := sig.params.toList.map abiKind, results := sig.results.toList.map abiKind })
    (_hMemMatch : n.memory.isSome = true → ∃ mem, m.memory = some mem)
    (labels : LabelContext) (checkLabels : List LabelTarget) (talosLabels : List Wasm.LabelType)
    (xs : List Fir.Wasm.Instruction) (prog : Wasm.Program)
    (st0 st1 : OperandStack) (fl : Flow) (s s' : Wasm.CheckState)
    (hChk : checkInstructions { validationContext n.checkIndex n fn with labels := checkLabels }
      (some st0) xs = .ok fl)
    (hFall : fl.fallthrough = some st1)
    (hAdapt : FirTalos.instructions n fn labels xs = .ok prog)
    (hUnr : s.unreachable = false) (hSLen : s.stack.length = st0.length)
    (hCT : Wasm.Program.checkTypes m
      ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
      (fn.results.toList.map abiKind) talosLabels prog s = .ok (some s')) :
    s'.unreachable = false ∧ s'.stack.length = st1.length := by
  let ctx := { validationContext n.checkIndex n fn with labels := checkLabels }
  let locTypes := (fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2
  let resTypes := fn.results.toList.map abiKind
  induction xs generalizing prog st0 fl s with
  | nil =>
      simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hChk
      subst fl; simp only [Option.some.injEq] at hFall; subst st1
      simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hAdapt; subst prog
      rw [Wasm.Program.checkTypes] at hCT
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hCT; subst s'
      exact ⟨hUnr, hSLen⟩
  | cons ins rest ih =>
      obtain ⟨f1, f2, hC1, hC2, rfl⟩ := checkInstructions_cons_ok hChk
      have hF1Some : ∃ stMid, f1.fallthrough = some stMid := by
        cases hF : f1.fallthrough with
        | none =>
            rw [hF] at hC2
            have hN := checkInstructions_none_fallthrough ctx rest f2 hC2
            rw [hN] at hFall; cases hFall
        | some stMid => exact ⟨stMid, rfl⟩
      obtain ⟨stMid, hF1⟩ := hF1Some
      rw [hF1] at hC2
      unfold FirTalos.instructions at hAdapt
      obtain ⟨w, hw, hAdR⟩ := bind_success hAdapt
      obtain ⟨ws, hws, hEqP⟩ := bind_success hAdR
      simp only [pure, Except.pure, Except.ok.injEq] at hEqP; subst prog
      rw [show w :: ws = [w] ++ ws from rfl, checkTypes_append] at hCT
      obtain ⟨optMid, hCT1, hCTRest⟩ := bind_success hCT
      cases optMid with
      | none => simp [pure, Except.pure] at hCTRest
      | some sMid =>
          dsimp only at hCTRest
          change checkInstruction ctx (some st0) ins = .ok f1 at hC1
          have hOne : sMid.unreachable = false ∧ sMid.stack.length = stMid.length := by
            by_cases hRet : ins = .ret
            · subst hRet
              unfold checkInstruction at hC1; dsimp only at hC1
              split at hC1
              · simp only [pure, Except.pure, Except.ok.injEq] at hC1; rw [← hC1] at hF1; simp at hF1
              · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
            by_cases hUnrI : ins = .unreachable
            · subst hUnrI
              simp [checkInstruction, pure, Except.pure] at hC1
              rw [← hC1] at hF1; simp at hF1
            by_cases hBrI : ∃ lbl, ins = .br lbl
            · rcases hBrI with ⟨lbl, rfl⟩
              unfold checkInstruction at hC1
              cases hLk : ctx.findLabel? lbl with
              | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hC1
              | some _ =>
                  simp only [hLk] at hC1
                  split at hC1
                  · split at hC1
                    · simp only [pure, Except.pure, Except.ok.injEq] at hC1; rw [← hC1] at hF1; simp at hF1
                    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
                  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
                  · simp only [pure, Except.pure, Except.ok.injEq] at hC1; rw [← hC1] at hF1; simp at hF1
            by_cases hBlk : ∃ lbl body, ins = .block lbl body
            · rcases hBlk with ⟨lbl, body, rfl⟩
              unfold checkInstruction at hC1
              obtain ⟨_, _, hC1⟩ := bind_success hC1
              have hMidEq : stMid = st0 := by
                dsimp only at hC1
                split at hC1
                · split at hC1
                  · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hC1
                    rw [← hC1] at hF1; simp at hF1; exact hF1.symm
                  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
                · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
                · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hC1
                  rw [← hC1] at hF1; dsimp only at hF1
                  split at hF1
                  · cases hF1; rfl
                  · cases hF1
              subst stMid
              unfold FirTalos.instruction at hw
              obtain ⟨bProg, _, hEqW⟩ := bind_success hw
              simp only [pure, Except.pure, Except.ok.injEq] at hEqW; subst w
              rw [Wasm.Program.checkTypes.eq_def] at hCT1
              simp only [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock,
                  Wasm.declaredTypes?, List.length_nil, ↓reduceIte, Wasm.CheckState.applySig,
                forIn_list_nil, List.reverse_nil, List.map_nil, List.nil_append,
                bind, Except.bind, pure, Except.pure] at hCT1
              cases hSub : Wasm.Program.checkTypes m locTypes resTypes ((0, some []) :: talosLabels) bProg
                  { stack := [], initialized := s.initialized } with
              | error _ => simp only [locTypes, resTypes] at hSub; rw [hSub] at hCT1; cases hCT1
              | ok optB =>
                  simp only [locTypes, resTypes] at hSub; rw [hSub] at hCT1; dsimp only at hCT1
                  cases optB with
                  | none => cases hCT1
                  | some sb =>
                      dsimp only at hCT1
                      cases hReq : sb.requireTypes m [] with
                      | error _ => rw [hReq] at hCT1; cases hCT1
                      | ok flB =>
                          rw [hReq] at hCT1; dsimp only at hCT1
                          have hFlBNil : flB = [] := by
                            unfold Wasm.CheckState.requireTypes at hReq
                            obtain ⟨_, _, hReq⟩ := bind_success hReq
                            obtain ⟨_, _, hReq⟩ := bind_success hReq
                            simp only [List.reverse_nil, List.map_nil, pure, Except.pure,
                              Except.ok.injEq] at hReq; exact hReq.symm
                          rw [Wasm.Program.checkTypes.eq_def] at hCT1
                          simp only [hFlBNil, List.nil_append, pure, Except.pure,
                            Except.ok.injEq, Option.some.injEq] at hCT1
                          rw [← hCT1]; exact ⟨hUnr, hSLen⟩
            by_cases hLp : ∃ lbl body, ins = .loop lbl body
            · rcases hLp with ⟨lbl, body, rfl⟩
              unfold checkInstruction at hC1
              obtain ⟨_, _, hC1⟩ := bind_success hC1
              have hMidEq : stMid = st0 := by
                dsimp only at hC1
                split at hC1
                · split at hC1
                  · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hC1
                    rw [← hC1] at hF1; simp at hF1; exact hF1.symm
                  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
                · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
                · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hC1
                  rw [← hC1] at hF1; simp at hF1
              subst stMid
              unfold FirTalos.instruction at hw
              obtain ⟨bProg, _, hEqW⟩ := bind_success hw
              simp only [pure, Except.pure, Except.ok.injEq] at hEqW; subst w
              rw [Wasm.Program.checkTypes.eq_def] at hCT1
              simp only [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock,
                  Wasm.declaredTypes?, List.length_nil, ↓reduceIte, Wasm.CheckState.applySig,
                forIn_list_nil, List.reverse_nil, List.map_nil, List.nil_append,
                bind, Except.bind, pure, Except.pure] at hCT1
              cases hSub : Wasm.Program.checkTypes m locTypes resTypes ((0, some []) :: talosLabels) bProg
                  { stack := [], initialized := s.initialized } with
              | error _ => simp only [locTypes, resTypes] at hSub; rw [hSub] at hCT1; cases hCT1
              | ok optB =>
                  simp only [locTypes, resTypes] at hSub; rw [hSub] at hCT1; dsimp only at hCT1
                  cases optB with
                  | none => cases hCT1
                  | some sb =>
                      dsimp only at hCT1
                      cases hReq : sb.requireTypes m [] with
                      | error _ => rw [hReq] at hCT1; cases hCT1
                      | ok flB =>
                          rw [hReq] at hCT1; dsimp only at hCT1
                          have hFlBNil : flB = [] := by
                            unfold Wasm.CheckState.requireTypes at hReq
                            obtain ⟨_, _, hReq⟩ := bind_success hReq
                            obtain ⟨_, _, hReq⟩ := bind_success hReq
                            simp only [List.reverse_nil, List.map_nil, pure, Except.pure,
                              Except.ok.injEq] at hReq; exact hReq.symm
                          rw [Wasm.Program.checkTypes.eq_def] at hCT1
                          simp only [hFlBNil, List.nil_append, pure, Except.pure,
                            Except.ok.injEq, Option.some.injEq] at hCT1
                          rw [← hCT1]; exact ⟨hUnr, hSLen⟩
            by_cases hIf : ∃ thn els, ins = .ifElse thn els
            · rcases hIf with ⟨thn, els, rfl⟩
              unfold checkInstruction at hC1
              obtain ⟨bIn, hBIn, hC1⟩ := bind_success hC1
              obtain ⟨_, _, hC1⟩ := bind_success hC1
              obtain ⟨_, _, hC1⟩ := bind_success hC1
              obtain ⟨fall, _, hC1⟩ := bind_success hC1
              simp only [Option.mapM] at hBIn
              cases hPop : popKinds ctx.function.name st0 [.uint32] with
              | error _ => simp [hPop] at hBIn
              | ok rem =>
                  simp only [hPop, Functor.map, Except.map, Except.ok.injEq] at hBIn
                  subst bIn
                  have hPopL := popKinds_len hPop
                  have hMidLen : stMid.length = st0.length - 1 := by
                    cases fall with
                    | none =>
                        simp only [pure, Except.pure, Except.ok.injEq] at hC1
                        rw [← hC1] at hF1; simp at hF1
                    | some act =>
                        dsimp only at hC1
                        split at hC1
                        · rename_i hEqv
                          simp only [pure, Except.pure, Except.ok.injEq] at hC1
                          rw [← hC1] at hF1; cases hF1
                          rw [stackEquivalent_length hEqv, hPopL.2]; rfl
                        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
                  unfold FirTalos.instruction at hw
                  obtain ⟨tProg, _, hw⟩ := bind_success hw
                  obtain ⟨eProg, _, hEqW⟩ := bind_success hw
                  simp only [pure, Except.pure, Except.ok.injEq] at hEqW; subst w
                  rw [Wasm.Program.checkTypes.eq_def] at hCT1
                  simp only [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock,
                  Wasm.declaredTypes?, List.length_nil, ↓reduceIte, Wasm.CheckState.applySig,
                    forIn_list_nil, List.reverse_nil, List.map_nil, List.nil_append,
                    bind, Except.bind, pure, Except.pure] at hCT1
                  cases hCond : s.popExpected m .i32 with
                  | error _ => rw [hCond] at hCT1; cases hCT1
                  | ok ac =>
                      rw [hCond] at hCT1; dsimp only at hCT1
                      have hACLen : ac.stack.length = s.stack.length - 1 := by
                        unfold Wasm.CheckState.popExpected at hCond
                        cases hS : s.stack with
                        | nil => rw [hS, hUnr] at hCond; simp at hCond
                        | cons actual tl =>
                            rw [hS] at hCond
                            cases hC : Wasm.checkedCompat m actual .i32 with
                            | false => simp [hC] at hCond
                            | true => simp [hC] at hCond; subst ac; simp
                      cases hT : Wasm.Program.checkTypes m locTypes resTypes ((0, some []) :: talosLabels) tProg
                          { stack := [], initialized := s.initialized } with
                      | error _ => simp only [locTypes, resTypes] at hT; rw [hT] at hCT1; cases hCT1
                      | ok optT =>
                          simp only [locTypes, resTypes] at hT; rw [hT] at hCT1; dsimp only at hCT1
                          cases optT with
                          | none => cases hCT1
                          | some st =>
                              cases hE : Wasm.Program.checkTypes m locTypes resTypes ((0, some []) :: talosLabels) eProg
                                  { stack := [], initialized := s.initialized } with
                              | error _ => simp only [locTypes, resTypes] at hE; rw [hE] at hCT1; cases hCT1
                              | ok optE =>
                                  simp only [locTypes, resTypes] at hE; rw [hE] at hCT1; dsimp only at hCT1
                                  cases optE with
                                  | none => cases hCT1
                                  | some se =>
                                      dsimp only at hCT1
                                      cases hRT : st.requireTypes m [] with
                                      | error _ => rw [hRT] at hCT1; cases hCT1
                                      | ok rt =>
                                          rw [hRT] at hCT1; dsimp only at hCT1
                                          have hRTNil : rt = [] := by
                                            unfold Wasm.CheckState.requireTypes at hRT
                                            obtain ⟨_, _, hRT⟩ := bind_success hRT
                                            obtain ⟨_, _, hRT⟩ := bind_success hRT
                                            simp only [List.reverse_nil, List.map_nil, pure,
                                              Except.pure, Except.ok.injEq] at hRT; exact hRT.symm
                                          cases hRE : se.requireTypes m [] with
                                          | error _ => rw [hRE] at hCT1; cases hCT1
                                          | ok re =>
                                              rw [hRE] at hCT1; dsimp only at hCT1
                                              rw [hRTNil] at hCT1
                                              simp only [List.zip_nil_left, forIn_list_nil, pure, Except.pure] at hCT1
                                              rw [Wasm.Program.checkTypes.eq_def] at hCT1
                                              simp only [List.nil_append, pure, Except.pure,
                                                Except.ok.injEq, Option.some.injEq] at hCT1
                                              rw [← hCT1]
                                              exact ⟨hUnr, by simp [hACLen, hMidLen]; omega⟩
            by_cases hCallI : ∃ target, ins = .call target
            · rcases hCallI with ⟨target, rfl⟩
              unfold checkInstruction at hC1
              cases hSig : ctx.callSignature? target with
              | none => simp [hSig, throw, throwThe, MonadExceptOf.throw] at hC1
              | some sig =>
                  simp only [hSig, Option.mapM, bind, Except.bind] at hC1
                  cases hPop : popKinds ctx.function.name st0 sig.params.toList with
                  | error _ => simp [hPop] at hC1
                  | ok rem =>
                      simp only [hPop, pure, Except.pure, Functor.map, Except.map,
                        Except.ok.injEq] at hC1
                      rw [← hC1] at hF1; cases hF1
                      have hPopL := popKinds_len hPop
                      have hSigN : n.callSignature? target = some sig := by
                        simpa [ctx, validationContext, CheckContext.callSignature?,
                          FirTalos.ValidateLaws.checkIndex_callSignature_eq] using hSig
                      unfold FirTalos.instruction at hw
                      cases hCid : callIndex? n target with
                      | none => simp [hCid, throw, throwThe, MonadExceptOf.throw] at hw
                      | some cid =>
                          simp only [hCid, pure, Except.pure, Except.ok.injEq] at hw; subst w
                          have hFSig := hSigMatch target cid sig hCid hSigN
                          rw [checkTypes_single_straight _ _ _ _ _ _ rfl] at hCT1
                          simp only [Wasm.Instruction.straightSig, hFSig, Option.map_some,
                            Functor.map, Except.map] at hCT1
                          cases hApp : s.applySig m
                              ((sig.params.toList.map abiKind).reverse, sig.results.toList.map abiKind) with
                          | error _ => rw [hApp] at hCT1; cases hCT1
                          | ok nxt =>
                              rw [hApp] at hCT1; cases hCT1
                              obtain ⟨hU, _, hL⟩ := applySig_height m s sMid _ _ hUnr hApp
                              refine ⟨hU, ?_⟩
                              simp only [List.length_reverse, List.length_map, List.length_append,
                                hPopL.2] at hL ⊢
                              omega
            by_cases hLGI : ∃ f, ins = .localGet f ∨ ins = .localGetObject f
            · rcases hLGI with ⟨f, rfl | rfl⟩ <;>
              · unfold checkInstruction at hC1
                cases hLk : ctx.localKind? f with
                | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hC1
                | some k =>
                    simp only [hLk, Option.map_some] at hC1
                    have hMidLen : stMid.length = st0.length + 1 := by
                      first
                      | (simp only [pure, Except.pure, Except.ok.injEq] at hC1
                         rw [← hC1] at hF1; cases hF1; simp)
                      | (split at hC1
                         · simp only [pure, Except.pure, Except.ok.injEq] at hC1
                           rw [← hC1] at hF1; cases hF1; simp
                         · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1)
                    unfold FirTalos.instruction at hw
                    cases hFV : findFVar? (fn.params.toList ++ fn.locals.toList) f with
                    | none => simp [hFV, throw, throwThe, MonadExceptOf.throw] at hw
                    | some idx =>
                        simp only [hFV, pure, Except.pure, Except.ok.injEq] at hw; subst w
                        rw [Wasm.Program.checkTypes.eq_def] at hCT1; dsimp only at hCT1
                        cases hLT : locTypes[idx]? with
                        | none =>
                            simp only [locTypes] at hLT
                            simp only [hLT, bind, Except.bind, pure, Except.pure] at hCT1
                            cases hCT1
                        | some lt =>
                            have hDef : lt.isDefaultable = true := by
                              simp only [locTypes, List.getElem?_map, Option.map_eq_some_iff] at hLT
                              obtain ⟨e, _, rfl⟩ := hLT; exact abiKind_isDefaultable e.2
                            simp only [locTypes] at hLT
                            simp only [hLT, hDef, Bool.not_true, Bool.false_and, Bool.false_eq_true,
                              ↓reduceIte, bind, Except.bind, Functor.map, Except.map] at hCT1
                            cases hApp : s.applySig m ([], [lt]) with
                            | error _ => rw [hApp] at hCT1; cases hCT1
                            | ok nxt =>
                                rw [hApp] at hCT1; dsimp only at hCT1
                                rw [Wasm.Program.checkTypes.eq_def] at hCT1
                                simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hCT1
                                subst sMid
                                obtain ⟨hU, _, hL⟩ := applySig_height m s nxt [] [lt] hUnr hApp
                                exact ⟨hU, by simp [hMidLen] at hL ⊢; omega⟩
            by_cases hLSI : ∃ f, ins = .localSet f
            · rcases hLSI with ⟨f, rfl⟩
              unfold checkInstruction at hC1
              cases hLk : ctx.localKind? f with
              | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hC1
              | some k =>
                  simp only [hLk, Option.mapM, bind, Except.bind] at hC1
                  cases hPop : popKinds ctx.function.name st0 [k] with
                  | error _ => simp [hPop] at hC1
                  | ok rem =>
                      simp only [hPop, pure, Except.pure, Functor.map, Except.map,
                        Except.ok.injEq] at hC1
                      rw [← hC1] at hF1; cases hF1
                      have hPopL := popKinds_len hPop
                      unfold FirTalos.instruction at hw
                      cases hFV : findFVar? (fn.params.toList ++ fn.locals.toList) f with
                      | none => simp [hFV, throw, throwThe, MonadExceptOf.throw] at hw
                      | some idx =>
                          simp only [hFV, pure, Except.pure, Except.ok.injEq] at hw; subst w
                          rw [Wasm.Program.checkTypes.eq_def] at hCT1; dsimp only at hCT1
                          cases hLT : locTypes[idx]? with
                          | none =>
                              simp only [locTypes] at hLT
                              simp only [hLT, bind, Except.bind, pure, Except.pure] at hCT1
                              cases hCT1
                          | some lt =>
                              simp only [locTypes] at hLT
                              simp only [hLT, bind, Except.bind, pure, Except.pure] at hCT1
                              cases hApp : s.applySig m ([lt], []) with
                              | error _ => rw [hApp] at hCT1; cases hCT1
                              | ok nxt =>
                                  rw [hApp] at hCT1; dsimp only at hCT1
                                  rw [Wasm.Program.checkTypes.eq_def] at hCT1
                                  simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hCT1
                                  subst sMid
                                  obtain ⟨hU, _, hL⟩ := applySig_height m s nxt [lt] [] hUnr hApp
                                  unfold Wasm.CheckState.initialize
                                  split <;> exact ⟨hU, by simp [hPopL.2] at hL ⊢; omega⟩
            by_cases hGGI : ∃ idx k, ins = .globalGet idx k
            · rcases hGGI with ⟨idx, k, rfl⟩
              unfold checkInstruction at hC1
              cases hGk : ctx.globalKinds[idx]? with
              | none => simp [hGk, throw, throwThe, MonadExceptOf.throw] at hC1
              | some _ =>
                  simp only [hGk] at hC1
                  split at hC1
                  · simp only [pure, Except.pure, Option.map_some, Except.ok.injEq] at hC1
                    rw [← hC1] at hF1; cases hF1
                    unfold FirTalos.instruction at hw
                    simp only [pure, Except.pure, Except.ok.injEq] at hw; subst w
                    rw [checkTypes_single_straight _ _ _ _ _ _ rfl] at hCT1
                    cases hMG : m.globals[idx]? with
                    | none => simp [Wasm.Instruction.straightSig, hMG, pure, Except.pure] at hCT1
                    | some g =>
                        simp only [Wasm.Instruction.straightSig, hMG, Option.map_some,
                          Functor.map, Except.map] at hCT1
                        cases hApp : s.applySig m ([], [g.valueType]) with
                        | error _ => rw [hApp] at hCT1; cases hCT1
                        | ok nxt =>
                            rw [hApp] at hCT1; cases hCT1
                            obtain ⟨hU, _, hL⟩ := applySig_height m s sMid [] [g.valueType] hUnr hApp
                            exact ⟨hU, by simp at hL ⊢; omega⟩
                  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
            by_cases hGSI : ∃ idx k, ins = .globalSet idx k
            · rcases hGSI with ⟨idx, k, rfl⟩
              unfold checkInstruction at hC1
              cases hGk : ctx.globalKinds[idx]? with
              | none => simp [hGk, throw, throwThe, MonadExceptOf.throw] at hC1
              | some _ =>
                  simp only [hGk] at hC1
                  split at hC1
                  · simp only [Option.mapM, bind, Except.bind] at hC1
                    cases hPop : popKinds ctx.function.name st0 [k] with
                    | error _ => simp [hPop] at hC1
                    | ok rem =>
                        simp only [hPop, pure, Except.pure, Functor.map, Except.map,
                          Except.ok.injEq] at hC1
                        rw [← hC1] at hF1; cases hF1
                        have hPopL := popKinds_len hPop
                        unfold FirTalos.instruction at hw
                        simp only [pure, Except.pure, Except.ok.injEq] at hw; subst w
                        rw [checkTypes_single_straight _ _ _ _ _ _ rfl] at hCT1
                        cases hMG : m.globals[idx]? with
                        | none => simp [Wasm.Instruction.straightSig, hMG, pure, Except.pure] at hCT1
                        | some g =>
                            simp only [Wasm.Instruction.straightSig, hMG, Option.map_some,
                              Functor.map, Except.map] at hCT1
                            cases hApp : s.applySig m ([g.valueType], []) with
                            | error _ => rw [hApp] at hCT1; cases hCT1
                            | ok nxt =>
                                rw [hApp] at hCT1; cases hCT1
                                obtain ⟨hU, _, hL⟩ := applySig_height m s sMid [g.valueType] [] hUnr hApp
                                exact ⟨hU, by simp [hPopL.2] at hL ⊢; omega⟩
                  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hC1
            · have hStr : isStraightWasmInstr w = true :=
                isStraightWasmInstr_of_instruction n fn labels ins w
                  (fun l b h => hBlk ⟨l, b, h⟩) (fun l b h => hLp ⟨l, b, h⟩)
                  (fun t e h => hIf ⟨t, e, h⟩) (fun l h => hBrI ⟨l, h⟩) hRet hUnrI
                  (fun f h => hLGI ⟨f, .inl h⟩) (fun f h => hLGI ⟨f, .inr h⟩)
                  (fun f h => hLSI ⟨f, h⟩) hw
              rw [checkTypes_single_straight _ _ _ _ _ _ hStr] at hCT1
              cases hSS : w.straightSig m locTypes with
              | none =>
                  simp only [locTypes] at hSS
                  simp only [hSS, pure, Except.pure] at hCT1
                  cases hCT1
              | some sig =>
                  simp only [locTypes] at hSS
                  simp only [hSS, Functor.map, Except.map] at hCT1
                  cases hApp : s.applySig m sig with
                  | error _ => rw [hApp] at hCT1; cases hCT1
                  | ok nxt =>
                      rw [hApp] at hCT1; cases hCT1
                      obtain ⟨hU, _, hL⟩ := applySig_height m s sMid sig.1 sig.2 hUnr hApp
                      have ⟨hLe, hFL⟩ := checkInstruction_straight_height
                        (fun l b h => hBlk ⟨l, b, h⟩) (fun l b h => hLp ⟨l, b, h⟩)
                        (fun t e h => hIf ⟨t, e, h⟩) (fun l h => hBrI ⟨l, h⟩) hRet hUnrI
                        (fun f h => hLGI ⟨f, .inl h⟩) (fun f h => hLGI ⟨f, .inr h⟩)
                        (fun f h => hLSI ⟨f, h⟩) (fun t h => hCallI ⟨t, h⟩)
                        (fun i k h => hGGI ⟨i, k, h⟩) (fun i k h => hGSI ⟨i, k, h⟩)
                        hC1 hF1 hw hSS
                      exact ⟨hU, by omega⟩
          exact ih ws stMid f2 sMid hC2 hFall hws hOne.1 hOne.2 hCTRest

/-- Check whether `fn.body` ends in `.ret`, `.unreachable`, or `.br _`, which guarantees
`sPreEnd.unreachable = true` at the end of `preBody`. -/
private theorem checkTypes_ends_unreachable_of_last_term (m : Wasm.Module)
    (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function) (labels : LabelContext)
    (results : List Wasm.ValueType) (ls : List Wasm.LabelType)
    (xs : List Fir.Wasm.Instruction) (prog : Wasm.Program) (s sEnd : Wasm.CheckState)
    (hAd : FirTalos.instructions n fn labels xs = .ok prog)
    (hLast : xs.getLast? = some .ret ∨ xs.getLast? = some .unreachable ∨ ∃ l, xs.getLast? = some (.br l))
    (hCT : Wasm.Program.checkTypes m
      ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
      results ls prog s = .ok (some sEnd)) :
    sEnd.stack = [] ∧ sEnd.unreachable = true := by
  have hSplit : ∃ init last, xs = init ++ [last] ∧
      (last = .ret ∨ last = .unreachable ∨ ∃ l, last = .br l) := by
    cases hX : xs with
    | nil => simp [hX] at hLast
    | cons a as =>
        have hNe : (a :: as) ≠ [] := List.cons_ne_nil _ _
        refine ⟨(a :: as).dropLast, (a :: as).getLast hNe, (List.dropLast_append_getLast hNe).symm, ?_⟩
        rw [hX, List.getLast?_eq_some_getLast hNe] at hLast
        rcases hLast with h | h | ⟨l, h⟩
        · exact .inl (Option.some.inj h)
        · exact .inr (.inl (Option.some.inj h))
        · exact .inr (.inr ⟨l, Option.some.inj h⟩)
  obtain ⟨init, last, rfl, hLastKind⟩ := hSplit
  rw [instructions_append] at hAd
  obtain ⟨pInit, _, hAd⟩ := bind_success hAd
  obtain ⟨pLast, hAdLast, hEq⟩ := bind_success hAd
  simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst prog
  rw [checkTypes_append] at hCT
  obtain ⟨optMid, _, hCTLast⟩ := bind_success hCT
  cases optMid with
  | none => simp [pure, Except.pure] at hCTLast
  | some sMid =>
      dsimp only at hCTLast
      rcases hLastKind with rfl | rfl | ⟨l, rfl⟩
      · simp only [FirTalos.instructions, FirTalos.instruction, bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hAdLast; subst pLast
        rw [Wasm.Program.checkTypes] at hCTLast
        cases hSig : sMid.applySig m (results.reverse, []) with
        | error _ => simp [hSig, bind, Except.bind] at hCTLast
        | ok nxt =>
            simp only [hSig, bind, Except.bind, pure, Except.pure] at hCTLast
            rw [Wasm.Program.checkTypes] at hCTLast
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hCTLast
            rw [← hCTLast]; exact ⟨rfl, rfl⟩
      · simp only [FirTalos.instructions, FirTalos.instruction, bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at hAdLast; subst pLast
        rw [Wasm.Program.checkTypes] at hCTLast
        simp only [bind, Except.bind, pure, Except.pure] at hCTLast
        rw [Wasm.Program.checkTypes] at hCTLast
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hCTLast
        rw [← hCTLast]; exact ⟨rfl, rfl⟩
      · unfold FirTalos.instructions FirTalos.instruction at hAdLast
        cases hLk : findLabel? labels l with
        | none => simp [hLk, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hAdLast
        | some d =>
            simp only [FirTalos.instructions, hLk, bind, Except.bind, pure, Except.pure,
              Except.ok.injEq] at hAdLast
            subst pLast
            rw [Wasm.Program.checkTypes] at hCTLast
            cases hBr : sMid.branchTo m ls d with
            | error _ => simp [hBr, bind, Except.bind, Functor.map, Except.map] at hCTLast
            | ok nxt =>
                simp only [hBr, bind, Except.bind, Functor.map, Except.map] at hCTLast
                rw [Wasm.Program.checkTypes] at hCTLast
                simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hCTLast
                subst sEnd
                unfold Wasm.CheckState.branchTo at hBr
                cases hAt : ls[d]? with
                | none => simp [hAt, throw, throwThe, MonadExceptOf.throw] at hBr
                | some pr =>
                    simp only [hAt] at hBr
                    cases hP2 : pr.2 with
                    | some types =>
                        simp only [hP2] at hBr
                        obtain ⟨_, _, hBrEq⟩ := bind_success hBr
                        simp only [pure, Except.pure, Except.ok.injEq] at hBrEq
                        rw [← hBrEq]; exact ⟨rfl, rfl⟩
                    | none =>
                        simp only [hP2] at hBr
                        obtain ⟨_, _, hBrEq⟩ := bind_success hBr
                        simp only [pure, Except.pure, Except.ok.injEq] at hBrEq
                        rw [← hBrEq]; exact ⟨rfl, rfl⟩

/-- Auxiliary induction for `checkInstructions_unindexed_eq_validationContext`. -/
private theorem checkInstructions_unindexed_eq_validationContext_aux
    (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hLocEq : ∀ ls fv,
      ({ module := n, function := fn, locals := (fn.params ++ fn.locals).toList, labels := ls } : CheckContext).localKind? fv =
      ({ validationContext n.checkIndex n fn with labels := ls } : CheckContext).localKind? fv)
    (hSigEq : ∀ ls t,
      ({ module := n, function := fn, locals := (fn.params ++ fn.locals).toList, labels := ls } : CheckContext).callSignature? t =
      ({ validationContext n.checkIndex n fn with labels := ls } : CheckContext).callSignature? t)
    (hGlobEq : ∀ ls,
      ({ module := n, function := fn, locals := (fn.params ++ fn.locals).toList, labels := ls } : CheckContext).globalKinds =
      ({ validationContext n.checkIndex n fn with labels := ls } : CheckContext).globalKinds)
    (ls' : List LabelTarget) (stk' : Option OperandStack) (cs : List Fir.Wasm.Instruction) :
    checkInstructions { module := n, function := fn, locals := (fn.params ++ fn.locals).toList, labels := ls' } stk' cs =
    checkInstructions { validationContext n.checkIndex n fn with labels := ls' } stk' cs := by
  have hMod : (validationContext n.checkIndex n fn).module = n := rfl
  have hFun : (validationContext n.checkIndex n fn).function = fn := rfl
  match cs with
  | [] => rfl
  | op :: rest =>
      rw [checkInstructions, checkInstructions]
      have hOp : checkInstruction { module := n, function := fn, locals := (fn.params ++ fn.locals).toList, labels := ls' } stk' op =
          checkInstruction { validationContext n.checkIndex n fn with labels := ls' } stk' op := by
        cases op with
        | block lbl body =>
            simp only [checkInstruction, hMod, hFun,
              checkInstructions_unindexed_eq_validationContext_aux n fn hLocEq hSigEq hGlobEq
                (⟨lbl, stk'⟩ :: ls') stk' body]
        | loop lbl body =>
            simp only [checkInstruction, hMod, hFun,
              checkInstructions_unindexed_eq_validationContext_aux n fn hLocEq hSigEq hGlobEq
                (⟨lbl, stk'⟩ :: ls') stk' body]
        | ifElse thn els =>
            simp only [checkInstruction, hMod, hFun]
            cases stk'.mapM (fun s => popKinds fn.name s [.uint32]) with
            | error _ => rfl
            | ok bIn =>
                simp only [bind, Except.bind,
                  checkInstructions_unindexed_eq_validationContext_aux n fn hLocEq hSigEq hGlobEq ls' bIn thn,
                  checkInstructions_unindexed_eq_validationContext_aux n fn hLocEq hSigEq hGlobEq ls' bIn els,
                  hMod, hFun]
        | localGet fv | localGetObject fv | localSet fv =>
            have hL := hLocEq ls' fv
            simp only [checkInstruction, hMod, hFun, hL]
        | call t =>
            have hS := hSigEq ls' t
            simp only [checkInstruction, hMod, hFun, hS]
        | globalGet _ _ | globalSet _ _ =>
            have hG := hGlobEq ls'
            simp only [checkInstruction, hMod, hFun, hG]
        | _ => rfl
      rw [hOp]
      cases checkInstruction { validationContext n.checkIndex n fn with labels := ls' } stk' op with
      | error _ => rfl
      | ok f1 =>
          simp only [bind, Except.bind,
            checkInstructions_unindexed_eq_validationContext_aux n fn hLocEq hSigEq hGlobEq ls' f1.fallthrough rest]
termination_by sizeOf cs

/-- `checkInstructions` for `functionTerminal`'s unindexed context agrees with `validationContext`. -/
private theorem checkInstructions_unindexed_eq_validationContext
    (n : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hNodup : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup) :
    checkInstructions { module := n, function := fn, locals := (fn.params ++ fn.locals).toList }
      (some []) fn.body =
    checkInstructions (validationContext n.checkIndex n fn) (some []) fn.body := by
  have hNodupName : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by
    have h1 : ((fn.params ++ fn.locals).toList.map (·.1)).Nodup := by simpa using hNodup
    have h2 := h1.map (f := FVarId.name) (fun a b h => by cases a; cases b; simp at h; subst h; rfl)
    simpa only [List.map_map, Function.comp_def] using h2
  have hLocEq : ∀ ls fv,
      ({ module := n, function := fn, locals := (fn.params ++ fn.locals).toList, labels := ls } : CheckContext).localKind? fv =
      ({ validationContext n.checkIndex n fn with labels := ls } : CheckContext).localKind? fv := by
    intro ls fv
    simp only [CheckContext.localKind?, validationContext]
    cases hFind : findLocalKind? (fn.params ++ fn.locals).toList fv with
    | some k =>
        have hMem : ∃ fv', (fv', k) ∈ (fn.params ++ fn.locals).toList ∧ fv'.name = fv.name := by
          have goM : ∀ (xs : List (FVarId × AbiKind)),
              findLocalKind? xs fv = some k → ∃ fv', (fv', k) ∈ xs ∧ fv'.name = fv.name := by
            intro xs
            induction xs with
            | nil => intro hF; simp [findLocalKind?] at hF
            | cons p ps ih =>
                intro hF
                simp only [findLocalKind?] at hF
                split at hF
                · rename_i hEq; cases hF; exact ⟨p.1, List.mem_cons_self, beq_iff_eq.mp hEq⟩
                · obtain ⟨fv', hm, he⟩ := ih hF; exact ⟨fv', List.mem_cons_of_mem _ hm, he⟩
          exact goM (fn.params ++ fn.locals).toList hFind
        obtain ⟨fv', hMem', hNm'⟩ := hMem
        have hFvEq : fv' = fv := by cases fv'; cases fv; simp at hNm'; subst hNm'; rfl
        subst hFvEq
        have hVal := Fir.Wasm.validationContext_localKind_of_nodup n.checkIndex n fn ls hNodupName
          (fv', k) hMem'
        simpa [CheckContext.localKind?, validationContext] using hVal.symm
    | none =>
        have hNotMem : ∀ p ∈ (fn.params ++ fn.locals).toList, p.1.name ≠ fv.name := by
          have goN : ∀ (xs : List (FVarId × AbiKind)),
              findLocalKind? xs fv = none → ∀ p ∈ xs, p.1.name ≠ fv.name := by
            intro xs
            induction xs with
            | nil => intro _ _ h; cases h
            | cons p ps ih =>
                intro hF q hq
                simp only [findLocalKind?] at hF
                split at hF
                · cases hF
                · rename_i hNe
                  rcases List.mem_cons.mp hq with rfl | hq
                  · exact beq_eq_false_iff_ne.mp (by simpa using hNe)
                  · exact ih hF q hq
          exact goN (fn.params ++ fn.locals).toList hFind
        have hFold : ∀ (xs : List (FVarId × AbiKind)) (m0 : Std.HashMap Name AbiKind),
            m0[fv.name]? = none → (∀ p ∈ xs, p.1.name ≠ fv.name) →
            (xs.foldl (fun acc entry => acc.insert entry.1.name entry.2) m0)[fv.name]? = none := by
          intro xs
          induction xs with
          | nil => intro _ hm0 _; exact hm0
          | cons p ps ih =>
              intro m0 hm0 hAv
              simp only [List.foldl_cons]
              apply ih
              · rw [Std.HashMap.getElem?_insert]
                have hNe : (p.1.name == fv.name) = false :=
                  beq_eq_false_iff_ne.mpr (hAv p List.mem_cons_self)
                simp [hNe, hm0]
              · exact fun q hq => hAv q (List.mem_cons_of_mem _ hq)
        simpa [validationContext, Array.foldl_toList] using
          (hFold (fn.params ++ fn.locals).toList (Std.HashMap.emptyWithCapacity _)
            (by simp) hNotMem).symm
  have hSigEq : ∀ ls t,
      ({ module := n, function := fn, locals := (fn.params ++ fn.locals).toList, labels := ls } : CheckContext).callSignature? t =
      ({ validationContext n.checkIndex n fn with labels := ls } : CheckContext).callSignature? t := by
    intro ls t
    simp only [CheckContext.callSignature?, validationContext]
    exact (FirTalos.ValidateLaws.checkIndex_callSignature_eq n t).symm
  have hGlobEq : ∀ ls,
      ({ module := n, function := fn, locals := (fn.params ++ fn.locals).toList, labels := ls } : CheckContext).globalKinds =
      ({ validationContext n.checkIndex n fn with labels := ls } : CheckContext).globalKinds := by
    intro ls; rfl
  exact checkInstructions_unindexed_eq_validationContext_aux n fn hLocEq hSigEq hGlobEq [] (some []) fn.body

/-! ## 6. Main Theorem (`adapt_routed_of_compiled`) & Fully Closed Consumer -/

/-- **Unconditional routed adaptation (`adapt_routed_of_compiled`):**
Derives `hAdaptN` for EVERY checked `CompiledArtifact FirTalos.hostedBackend`, including
modules with direct self-tail rewrites, by inverting Talos's `Wasm.Module.validate`
backwards across `TailCall.eliminateDirectSelfCalls`. -/
theorem adapt_routed_of_compiled
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (checked : Spec.checkModule .bits32 mod = true) :
    ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid := by
  intro m n hLower hRouted
  obtain ⟨n', r, reord⟩ := reordered_of_compile_eq art hLower
  have hNEq : n' = n := Option.some.inj (by
    have h1 := reord.routed.symm.trans hRouted
    exact congrArg Except.toOption h1)
  subst hNEq
  obtain ⟨hValidN, preRows, hPreMap, hOfVal⟩ := adapt_routed_of_targetValidate art hLower hRouted
  apply hOfVal
  let targetN : Wasm.Module := {
    funcs := preRows
    imports := n'.imports.toList.map FirTalos.importDecl
    exports := n'.exports.toList.filterMap fun name =>
      (n'.functions.findIdx? (·.name == name)).map fun index =>
        { name := Fir.Wasm.Symbol.spelling name
          funcIdx := n'.imports.size + index : Wasm.Export }
    memory := n'.memory.map fun memory =>
      { pagesMin := memory.pagesMin
        pagesMax := memory.pagesMax
        data := n'.dataSegments.toList.map FirTalos.dataSegment }
    memoryExports := n'.memory.toList.filterMap fun memory =>
      memory.exportName.map fun name => (name, 0)
    globals := FirTalos.globalDecls n' }
  change targetN.validate = .ok ()
  let preMod : AdaptedModule := {
    wasmModule := targetN
    sourceMap := TailCallRefinement.adaptedSourceMap n' }
  have hPreLayout : AdaptedLayout n' Fir.Wasm.Symbol.spelling preMod :=
    ⟨preRows, hPreMap, rfl, rfl⟩
  have hPostAdapt : FirTalos.adapt r.module Fir.Wasm.Symbol.spelling = .ok art.artifact.adapted :=
    reord.output ▸ art.artifact.adaptedFromSource
  have hPostLayout : AdaptedLayout r.module Fir.Wasm.Symbol.spelling art.artifact.adapted :=
    layout_of_adapt hPostAdapt
  have hAlign := adapt_eliminateDirectSelfCalls_of_layout reord.elim hPreLayout hPostLayout
  let post : Wasm.Module := art.artifact.adapted.wasmModule
  have hPostVal : post.validate = .ok () := by
    have hA := hPostAdapt
    unfold FirTalos.adapt at hA
    cases hV : validateModule r.module with
    | error _ => simp [hV, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hA
    | ok _ =>
        simp only [hV, bind, Except.bind, pure, Except.pure] at hA
        cases hF : r.module.functions.toList.mapM (FirTalos.function r.module) with
        | error _ => simp [hF] at hA
        | ok fns =>
            simp only [hF] at hA
            cases hW : Wasm.Module.validate
              { funcs := fns
                imports := r.module.imports.toList.map FirTalos.importDecl
                exports := r.module.exports.toList.filterMap fun name =>
                  (r.module.functions.findIdx? (·.name == name)).map fun index =>
                    { name := Fir.Wasm.Symbol.spelling name
                      funcIdx := r.module.imports.size + index : Wasm.Export }
                memory := r.module.memory.map fun memory =>
                  { pagesMin := memory.pagesMin
                    pagesMax := memory.pagesMax
                    data := r.module.dataSegments.toList.map FirTalos.dataSegment }
                memoryExports := r.module.memory.toList.filterMap fun memory =>
                  memory.exportName.map fun name => (name, 0)
                globals := FirTalos.globalDecls r.module } with
            | error _ => rw [hW] at hA; simp [throw, throwThe, MonadExceptOf.throw] at hA
            | ok _ =>
                rw [hW] at hA
                simp only [Except.ok.injEq] at hA
                have hMEq : post = _ := congrArg AdaptedModule.wasmModule hA.symm
                rw [hMEq]; exact hW
  have hLenPre : targetN.funcs.length = n'.functions.size := hAlign.funcsLengthSrc
  have hLenPost : post.funcs.length = n'.functions.size := by
    have h1 : targetN.funcs.length = post.funcs.length := hAlign.funcsLengthEq
    omega
  have hSameSig : ModuleSameSig targetN post := by
    refine ⟨hAlign.modulePatchEq, ?_, ?_⟩
    · intro i
      unfold Wasm.Module.funcSig?
      have hImp : post.imports = targetN.imports := hAlign.importsEq.symm
      rw [hImp]
      cases targetN.imports[i]? with
      | some imp => rfl
      | none =>
          let j := i - targetN.imports.length
          by_cases hj : j < n'.functions.size
          · have hFnAt : n'.functions[j]? = some n'.functions[j] := Array.getElem?_eq_getElem hj
            obtain ⟨fPre, fPost, hAtPre, hAtPost, hP, _, hR, _, _, _, _, _, _⟩ :=
              hAlign.funcAligned j n'.functions[j] hFnAt
            change targetN.funcs[j]? = some fPre at hAtPre
            change post.funcs[j]? = some fPost at hAtPost
            simp only [j, hAtPre, hAtPost, hP, hR]
          · have hGePre : targetN.funcs.length ≤ j := by omega
            have hGePost : post.funcs.length ≤ j := by omega
            rw [List.getElem?_eq_none hGePre, List.getElem?_eq_none hGePost]
    · intro i
      unfold Wasm.Module.funcTypeIdx?
      have hImp : post.imports = targetN.imports := hAlign.importsEq.symm
      rw [hImp]
      cases targetN.imports[i]? with
      | some _ => rfl
      | none =>
          let j := i - targetN.imports.length
          by_cases hj : j < n'.functions.size
          · have hFnAt : n'.functions[j]? = some n'.functions[j] := Array.getElem?_eq_getElem hj
            obtain ⟨fPre, fPost, hAtPre, hAtPost, _, _, _, _, _, _, hPreOk, hPostOk, _⟩ :=
              hAlign.funcAligned j n'.functions[j] hFnAt
            change targetN.funcs[j]? = some fPre at hAtPre
            change post.funcs[j]? = some fPost at hAtPost
            have hTPre : fPre.typeIdx = none := by
              unfold FirTalos.function at hPreOk
              obtain ⟨_, _, hEq⟩ := bind_success hPreOk
              simp only [pure, Except.pure, Except.ok.injEq] at hEq; rw [← hEq]
            have hTPost : fPost.typeIdx = none := by
              unfold FirTalos.function at hPostOk
              obtain ⟨_, _, hEq⟩ := bind_success hPostOk
              simp only [pure, Except.pure, Except.ok.injEq] at hEq; rw [← hEq]
            simp [j, hAtPre, hAtPost, hTPre, hTPost]
          · have hGePre : targetN.funcs.length ≤ j := by omega
            have hGePost : post.funcs.length ≤ j := by omega
            rw [List.getElem?_eq_none hGePre, List.getElem?_eq_none hGePost]
  obtain ⟨hPostTypes, hPostImms, hPostStep4⟩ := validate_decomp hPostVal
  -- Helper: `callIndex? n' target = some idx` matches `targetN.funcSig? idx`
  have hSigMatch : ∀ target idx sig,
      callIndex? n' target = some idx → n'.callSignature? target = some sig →
      targetN.funcSig? idx = some
        { params := sig.params.toList.map abiKind, results := sig.results.toList.map abiKind } := by
    intro target idx sig hCid hSig
    have hImpLen : targetN.imports.length = n'.imports.size := by simp [targetN]
    cases target with
    | runtime op =>
        simp only [callIndex?, findImportTarget?] at hCid
        obtain ⟨hLt, hPred, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hCid
        have hAtImp : targetN.imports[idx]? = some (FirTalos.importDecl n'.imports[idx]) := by
          simp [targetN, List.getElem?_map, Array.getElem?_eq_getElem hLt]
        have hImpSig : n'.imports[idx].signature = sig := by
          have hOpSig : op.signature = sig := by
            unfold Fir.Wasm.Module.callSignature? at hSig
            simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hSig
            exact hSig.2
          have hOpI : n'.imports[idx].operation? = some op := by simpa using hPred
          have hImpI := runtimeImport_sig_of_validateModule hValidN
            (Array.mem_toList_iff.mpr (Array.getElem_mem hLt)) hOpI
          rw [hImpI, hOpSig]
        simp [Wasm.Module.funcSig?, hAtImp, FirTalos.importDecl, hImpSig]
    | declaration name =>
        unfold callIndex? at hCid
        cases hImp : findImportTarget? n' (.declaration name) with
        | some impIdx =>
            simp only [hImp, Option.orElse_eq_orElse, Option.orElse, Option.some.injEq] at hCid
            subst idx
            obtain ⟨hLt, hPred, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hImp
            have hAtImp : targetN.imports[impIdx]? = some (FirTalos.importDecl n'.imports[impIdx]) := by
              simp [targetN, List.getElem?_map, Array.getElem?_eq_getElem hLt]
            have hImpSig : n'.imports[impIdx].signature = sig := by
              have hMem := Array.getElem_mem hLt
              unfold Fir.Wasm.Module.callSignature? at hSig
              cases hF : n'.imports.find? (fun imp => imp.declaration? == some name) with
              | none =>
                  exfalso
                  have hNo := Array.find?_eq_none.mp hF n'.imports[impIdx] hMem
                  simp [hPred] at hNo
              | some imp =>
                  have hSigEq : imp.signature = sig := by simpa [hF] using hSig
                  have hNd := declarationNames_nodup hValidN
                  rw [Array.toList_append, Array.toList_filterMap, Array.toList_map,
                    List.nodup_append] at hNd
                  obtain ⟨k, hk, hAtK⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some hF)
                  have hDeclK : n'.imports[k].declaration? = some name := by
                    rw [hAtK]; simpa using Array.find?_some hF
                  have hDeclI : n'.imports[impIdx].declaration? = some name := by simpa using hPred
                  have hKeq : k = impIdx := by
                    by_contra hNe
                    have hFilterNd := hNd.1
                    have hPair : ∀ (xs : List Fir.Wasm.Import) (a b : Nat) (ha : a < xs.length)
                        (hb : b < xs.length), a < b → xs[a].declaration? = some name →
                        xs[b].declaration? = some name → ¬ (xs.filterMap (·.declaration?)).Nodup := by
                      intro xs
                      induction xs with
                      | nil => intro _ _ ha; simp at ha
                      | cons u us ih =>
                          intro a b ha hb hAB hDA hDB hNdU
                          cases a with
                          | zero =>
                              cases b with
                              | zero => omega
                              | succ b' =>
                                  have hb' : b' < us.length := by simp at hb; omega
                                  simp only [List.getElem_cons_zero] at hDA
                                  simp only [List.getElem_cons_succ] at hDB
                                  simp only [List.filterMap_cons, hDA, List.nodup_cons] at hNdU
                                  exact hNdU.1 (List.mem_filterMap.mpr ⟨us[b']'hb', List.getElem_mem hb', hDB⟩)
                          | succ a' =>
                              cases b with
                              | zero => omega
                              | succ b' =>
                                  simp only [List.getElem_cons_succ] at hDA hDB
                                  have hNdUs : (us.filterMap (·.declaration?)).Nodup := by
                                    cases hUD : u.declaration? with
                                    | none => simp [hUD] at hNdU; exact hNdU
                                    | some _ => simp [hUD, List.nodup_cons] at hNdU; exact hNdU.2
                                  exact ih a' b' (by simp at ha; omega) (by simp at hb; omega)
                                    (by omega) hDA hDB hNdUs
                    rcases Nat.lt_or_gt_of_ne hNe with hLt' | hGt'
                    · exact hPair n'.imports.toList k impIdx hk hLt hLt' hDeclK hDeclI hFilterNd
                    · exact hPair n'.imports.toList impIdx k hLt hk hGt' hDeclI hDeclK hFilterNd
                  subst hKeq
                  rw [hAtK, hSigEq]
            simp [Wasm.Module.funcSig?, hAtImp, FirTalos.importDecl, hImpSig]
        | none =>
            simp only [hImp, findFunctionTarget?, Option.orElse_eq_orElse, Option.orElse,
              Option.map_eq_some_iff] at hCid
            obtain ⟨fIdx, hFIdx, rfl⟩ := hCid
            obtain ⟨hFLt, hFPred, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFIdx
            have hNoImp : targetN.imports[n'.imports.size + fIdx]? = none :=
              List.getElem?_eq_none (by omega)
            have hSub : n'.imports.size + fIdx - targetN.imports.length = fIdx := by omega
            obtain ⟨fPre, _, hAtPre, _, _, _, _, _, _, _, hPreOk, _, _⟩ :=
              hAlign.funcAligned fIdx n'.functions[fIdx] (Array.getElem?_eq_getElem hFLt)
            change targetN.funcs[fIdx]? = some fPre at hAtPre
            have hPreFields : fPre.params = n'.functions[fIdx].params.toList.map (fun e => abiKind e.2) ∧
                fPre.results = n'.functions[fIdx].results.toList.map abiKind := by
              unfold FirTalos.function at hPreOk
              obtain ⟨_, _, hEq⟩ := bind_success hPreOk
              simp only [pure, Except.pure, Except.ok.injEq] at hEq
              rw [← hEq]; exact ⟨rfl, rfl⟩
            have hFnSig : n'.functions[fIdx].signature = sig := by
              have hNoImpF : n'.imports.find? (fun imp => imp.declaration? == some name) = none := by
                rw [Array.find?_eq_none]
                intro imp hm; by_contra hT
                have hIs : (findImportTarget? n' (.declaration name)).isSome = true := by
                  unfold findImportTarget?; rw [Array.findIdx?_isSome]
                  exact Array.any_eq_true'.mpr ⟨imp, hm, by simpa using hT⟩
                rw [hImp] at hIs; simp at hIs
              unfold Fir.Wasm.Module.callSignature? at hSig
              simp only [hNoImpF] at hSig
              cases hF : n'.functions.find? (·.name == name) with
              | none => simp [hF] at hSig
              | some g =>
                  simp only [hF, Option.map_some, Option.some.injEq] at hSig
                  obtain ⟨k, hk, hAtK⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some hF)
                  have hNmK : n'.functions[k].name = name := by
                    rw [hAtK]; exact beq_iff_eq.mp (Array.find?_some (p := fun (x : Fir.Wasm.Function) => x.name == name) hF)
                  have hNmF : n'.functions[fIdx].name = name := beq_iff_eq.mp hFPred
                  have hNd := declarationNames_nodup hValidN
                  rw [Array.toList_append, Array.toList_filterMap, Array.toList_map,
                    List.nodup_append] at hNd
                  have hLenK : k < (n'.functions.toList.map (·.name)).length := by simpa using hk
                  have hLenF : fIdx < (n'.functions.toList.map (·.name)).length := by simpa using hFLt
                  have hMapEq : (n'.functions.toList.map (·.name))[k]'hLenK =
                      (n'.functions.toList.map (·.name))[fIdx]'hLenF := by
                    rw [List.getElem_map, List.getElem_map, Array.getElem_toList, Array.getElem_toList,
                      hNmK, hNmF]
                  have hKF : k = fIdx := (List.Nodup.getElem_inj_iff hNd.2.1).mp hMapEq
                  subst hKF; rw [hAtK, hSig]
            simp only [Wasm.Module.funcSig?, hNoImp, hSub, hAtPre, ← hFnSig,
              Fir.Wasm.Function.signature, Array.toList_map, List.map_map]
            simp [hPreFields.1, hPreFields.2, Function.comp_def]
  have hMemMatch : n'.memory.isSome = true → ∃ mem, targetN.memory = some mem := by
    intro hM
    cases h : n'.memory with
    | none => simp [h] at hM
    | some mem =>
        refine ⟨{ pagesMin := mem.pagesMin
                  pagesMax := mem.pagesMax
                  data := n'.dataSegments.toList.map FirTalos.dataSegment }, by simp [targetN, h]⟩
  -- Apply `validate_of_sameSig`!
  refine validate_of_sameSig hSameSig hPostVal ?_ ?_ ?_ ?_
  · -- Value types: the original function declares the same types as the rewritten one
    intro fPre hfPre
    obtain ⟨idx, hIdxLt, hAtIdx⟩ := List.mem_iff_getElem.mp hfPre
    have hIdxLtN : idx < n'.functions.size := by omega
    obtain ⟨fPre', fPost, hAtPre, hAtPost, hP, hL, hR, _⟩ :=
      hAlign.funcAligned idx n'.functions[idx] (Array.getElem?_eq_getElem hIdxLtN)
    change targetN.funcs[idx]? = some fPre' at hAtPre
    change post.funcs[idx]? = some fPost at hAtPost
    have hEqPre : fPre' = fPre := Option.some.inj
      (hAtPre.symm.trans (by rw [List.getElem?_eq_getElem hIdxLt, hAtIdx]))
    subst fPre'
    rw [hSameSig.checkValueTypeRefs_eq, hP, hL, hR]
    exact hPostTypes fPost (List.mem_of_getElem? hAtPost)
  · -- Step 2: `checkInstrImmediates` for every `fPre ∈ targetN.funcs`
    intro fPre hfPre w hw
    obtain ⟨idx, hIdxLt, hAtIdx⟩ := List.mem_iff_getElem.mp hfPre
    have hIdxLtN : idx < n'.functions.size := by omega
    let fn := n'.functions[idx]
    obtain ⟨fPre', fPost, hAtPre, hAtPost, hP, hL, hR, hPLen, hLLen, _, _, _, _,
      hNoRew, hYesRew⟩ := hAlign.funcAligned idx fn (Array.getElem?_eq_getElem hIdxLtN)
    change targetN.funcs[idx]? = some fPre' at hAtPre
    change post.funcs[idx]? = some fPost at hAtPost
    have hEqPre : fPre' = fPre := Option.some.inj (hAtPre.symm.trans (by rw [List.getElem?_eq_getElem hIdxLt, hAtIdx]))
    subst fPre'
    have hPostMem : fPost ∈ post.funcs := List.mem_of_getElem? hAtPost
    have hPostImms1 : ∀ u ∈ fPost.body.allInstrs,
        checkInstrImmediates targetN (fPre.params.length + fPre.locals.length) u = .ok () := by
      intro u hu
      rw [checkInstrImmediates_sameSig hSameSig, hP, hL]
      exact hPostImms fPost hPostMem u hu
    by_cases hTail : containsDirectSelfTailCall fn fn.body = true
    · obtain ⟨preBody, postBody, hPreBody, hPostBody, hFPreBody, hFPostBody⟩ := hYesRew hTail
      rw [hFPreBody, allInstrs_append, List.mem_append] at hw
      rcases hw with hwBody | hwTerm
      · -- `selfIdx = n'.imports.size + idx`
        have hSelfIdx : callIndex? n' (.declaration fn.name) = some (n'.imports.size + idx) := by
          have hNd := declarationNames_nodup hValidN
          rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at hNd
          have hInFn : fn.name ∈ n'.functions.toList.map (·.name) :=
            List.mem_map.mpr ⟨fn, Array.mem_toList_iff.mpr (Array.getElem_mem hIdxLtN), rfl⟩
          have hNoImp : findImportTarget? n' (.declaration fn.name) = none := by
            cases hI : findImportTarget? n' (.declaration fn.name) with
            | none => rfl
            | some k =>
                exfalso
                obtain ⟨hk, hPk, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hI
                have hInImp : fn.name ∈ n'.imports.toList.filterMap (·.declaration?) :=
                  List.mem_filterMap.mpr ⟨n'.imports[k], Array.mem_toList_iff.mpr (Array.getElem_mem hk),
                    by simpa [findImportTarget?] using hPk⟩
                exact hNd.2.2 fn.name hInImp fn.name hInFn rfl
          have hFindF : n'.functions.findIdx? (·.name == fn.name) = some idx := by
            rw [Array.findIdx?_eq_some_iff_getElem]
            refine ⟨hIdxLtN, by simp [fn], fun j hj => ?_⟩
            simp only [beq_iff_eq]
            intro hEq
            have hLenJ : j < (n'.functions.toList.map (·.name)).length := by simpa using Nat.lt_trans hj hIdxLtN
            have hLenI : idx < (n'.functions.toList.map (·.name)).length := by simpa using hIdxLtN
            have hMapEq : (n'.functions.toList.map (·.name))[j]'hLenJ =
                (n'.functions.toList.map (·.name))[idx]'hLenI := by
              rw [List.getElem_map, List.getElem_map, Array.getElem_toList, Array.getElem_toList, hEq]
            have := (List.Nodup.getElem_inj_iff hNd.2.1).mp hMapEq
            omega
          simp [callIndex?, hNoImp, findFunctionTarget?, hFindF]
        have hSelfSigSome : (targetN.funcSig? (n'.imports.size + idx)).isSome = true := by
          have hImpLen : targetN.imports.length = n'.imports.size := by simp [targetN]
          have hNoImp : targetN.imports[n'.imports.size + idx]? = none := List.getElem?_eq_none (by omega)
          have hSub : n'.imports.size + idx - targetN.imports.length = idx := by omega
          simp [Wasm.Module.funcSig?, hNoImp, hSub, hAtPre]
        have hLC : fPre.params.length + fPre.locals.length =
            (fn.params.toList ++ fn.locals.toList).length := by
          simp [hPLen, hLLen]
        rw [hLC]
        have hPostBodyOk : ∀ u ∈ Wasm.Program.allInstrs postBody,
            checkInstrImmediates targetN (fn.params.toList ++ fn.locals.toList).length u = .ok () := by
          intro u hu
          rw [← hLC]
          apply hPostImms1 u
          rw [hFPostBody, allInstrs_append, List.mem_append]; left
          rw [allInstrs_cons, List.mem_append]; left
          apply List.mem_cons_of_mem
          cases hFT : functionBodyFallsThrough fn with
          | false => simpa [hFT] using hu
          | true =>
              simp only [↓reduceIte, allInstrs_append, List.mem_append]
              exact .inl hu
        exact allInstrs_of_instructions_rewrite
          (fun u => checkInstrImmediates targetN (fn.params.toList ++ fn.locals.toList).length u =
            .ok ()) n' fn (freshLoopLabel fn)
          (restartInstructions fn (freshLoopLabel fn)) [] fn.body preBody postBody
          hPreBody hPostBody (n'.imports.size + idx) hSelfIdx
          (checkInstrImmediates_call_ok targetN _ _ hSelfSigSome)
          (checkInstrImmediates_trivial_wrappers targetN _).1
          (fun _ hlt => checkInstrImmediates_local_ok targetN hlt)
          (checkInstrImmediates_trivial_wrappers targetN _).2.2.1
          (checkInstrImmediates_trivial_wrappers targetN _).2.2.2.1
          (checkInstrImmediates_trivial_wrappers targetN _).2.2.2.2 hPostBodyOk w hwBody
      · rcases functionTerminal_eq_nil_or_unreachable n' fn with hT | hT <;> rw [hT] at hwTerm
        · simp [allInstrs_nil] at hwTerm
        · simp [allInstrs_cons, allInstrs_nil] at hwTerm; subst w
          exact (checkInstrImmediates_trivial_wrappers targetN _).2.1
    · have hFalse : containsDirectSelfTailCall fn fn.body = false := by
        cases h : containsDirectSelfTailCall fn fn.body <;> simp_all
      have hEqPP : fPost = fPre := hNoRew hFalse
      rw [← hEqPP] at hw
      exact hPostImms1 w hw
  · -- Step 4a: `Program.checkBranchDepth 0 fPre.body = .ok ()`
    intro fPre hfPre
    obtain ⟨idx, hIdxLt, hAtIdx⟩ := List.mem_iff_getElem.mp hfPre
    have hIdxLtN : idx < n'.functions.size := by omega
    obtain ⟨fPre', _, hAtPre, _, _, _, _, _, _, _, hPreOk, _, _⟩ :=
      hAlign.funcAligned idx n'.functions[idx] (Array.getElem?_eq_getElem hIdxLtN)
    change targetN.funcs[idx]? = some fPre' at hAtPre
    have hEqPre : fPre' = fPre := Option.some.inj (hAtPre.symm.trans (by rw [List.getElem?_eq_getElem hIdxLt, hAtIdx]))
    subst fPre'
    exact checkBranchDepth_of_function hPreOk
  · -- Step 4b: `targetN.checkFuncStraight fPre = .ok ()`
    intro fPre hfPre
    obtain ⟨idx, hIdxLt, hAtIdx⟩ := List.mem_iff_getElem.mp hfPre
    have hIdxLtN : idx < n'.functions.size := by omega
    let fn := n'.functions[idx]
    obtain ⟨fPre', fPost, hAtPre, hAtPost, hP, hL, hR, _, _, _, hPreOk, _, _,
      hNoRew, hYesRew⟩ := hAlign.funcAligned idx fn (Array.getElem?_eq_getElem hIdxLtN)
    change targetN.funcs[idx]? = some fPre' at hAtPre
    change post.funcs[idx]? = some fPost at hAtPost
    have hEqPre : fPre' = fPre := Option.some.inj (hAtPre.symm.trans (by rw [List.getElem?_eq_getElem hIdxLt, hAtIdx]))
    subst fPre'
    have hPreFields : fPre.params = fn.params.toList.map (fun e => abiKind e.2) ∧
        fPre.locals = fn.locals.toList.map (fun e => abiKind e.2) ∧
        fPre.results = fn.results.toList.map abiKind := by
      unfold FirTalos.function at hPreOk
      obtain ⟨_, _, hEq⟩ := bind_success hPreOk
      simp only [pure, Except.pure, Except.ok.injEq] at hEq
      rw [← hEq]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hPPre, hLPre, hRPre⟩ := hPreFields
    have hPostMem : fPost ∈ post.funcs := List.mem_of_getElem? hAtPost
    have hPostStraight : targetN.checkFuncStraight fPost = .ok () := by
      rw [checkFuncStraight_sameSig hSameSig]
      exact (hPostStep4 fPost hPostMem).2
    by_cases hTail : containsDirectSelfTailCall fn fn.body = true
    · obtain ⟨preBody, postBody, hPreBody, hPostBody, hFPreBody, hFPostBody⟩ := hYesRew hTail
      have hValFn := validateFunction_ok_of_validateModule n' fn hValidN
        (Array.mem_toList_iff.mpr (Array.getElem_mem hIdxLtN))
      obtain ⟨hNodup, _, flow, hChkFn, _, hResMatches⟩ := validateFunction_facts hValFn
      have hFallsEq : functionBodyFallsThrough fn = flow.fallthrough.isSome :=
        functionBodyFallsThrough_of_checked hChkFn
      have hSelfIdx : callIndex? n' (.declaration fn.name) = some (n'.imports.size + idx) := by
        have hNd := declarationNames_nodup hValidN
        rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at hNd
        have hInFn : fn.name ∈ n'.functions.toList.map (·.name) :=
          List.mem_map.mpr ⟨fn, Array.mem_toList_iff.mpr (Array.getElem_mem hIdxLtN), rfl⟩
        have hNoImp : findImportTarget? n' (.declaration fn.name) = none := by
          cases hI : findImportTarget? n' (.declaration fn.name) with
          | none => rfl
          | some k =>
              exfalso
              obtain ⟨hk, hPk, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hI
              have hInImp : fn.name ∈ n'.imports.toList.filterMap (·.declaration?) :=
                List.mem_filterMap.mpr ⟨n'.imports[k], Array.mem_toList_iff.mpr (Array.getElem_mem hk),
                  by simpa [findImportTarget?] using hPk⟩
              exact hNd.2.2 fn.name hInImp fn.name hInFn rfl
        have hFindF : n'.functions.findIdx? (·.name == fn.name) = some idx := by
          rw [Array.findIdx?_eq_some_iff_getElem]
          refine ⟨hIdxLtN, by simp [fn], fun j hj => ?_⟩
          simp only [beq_iff_eq]
          intro hEq
          have hLenJ : j < (n'.functions.toList.map (·.name)).length := by simpa using Nat.lt_trans hj hIdxLtN
          have hLenI : idx < (n'.functions.toList.map (·.name)).length := by simpa using hIdxLtN
          have hMapEq : (n'.functions.toList.map (·.name))[j]'hLenJ =
              (n'.functions.toList.map (·.name))[idx]'hLenI := by
            rw [List.getElem_map, List.getElem_map, Array.getElem_toList, Array.getElem_toList, hEq]
          have := (List.Nodup.getElem_inj_iff hNd.2.1).mp hMapEq
          omega
        simp [callIndex?, hNoImp, findFunctionTarget?, hFindF]
      have hSelfSig : targetN.funcSig? (n'.imports.size + idx) = some
          { params := fn.params.toList.map (fun e => abiKind e.2)
            results := fn.results.toList.map abiKind } := by
        have hImpLen : targetN.imports.length = n'.imports.size := by simp [targetN]
        have hNoImp : targetN.imports[n'.imports.size + idx]? = none := List.getElem?_eq_none (by omega)
        have hSub : n'.imports.size + idx - targetN.imports.length = idx := by omega
        simp [Wasm.Module.funcSig?, hNoImp, hSub, hAtPre, hPPre, hRPre]
      have hFreshBody : ∀ l ∈ boundLabels fn.body, l.name ≠ (freshLoopLabel fn).name := by
        intro l hl hEq
        have hCont := freshLoopLabel_not_contains fn
        have hAny : containsLabel (freshLoopLabel fn) fn.body = true := by
          unfold containsLabel
          rw [List.any_eq_true]
          exact ⟨l, hl, by simp [sameFVar, hEq]⟩
        rw [hAny] at hCont; cases hCont
      have hRTM : RoundTripMatch fn fn.body :=
        roundTripMatch_of_routed_fn checked hLower reord.valid hValidN reord.routed
          (Array.getElem_mem hIdxLtN) hTail
      -- Unpack `targetN.checkFuncStraight fPost = .ok ()`
      unfold Wasm.Module.checkFuncStraight at hPostStraight ⊢
      obtain ⟨_, hPostInit, hPostStraight⟩ := bind_success hPostStraight
      have hPostInit := (forIn_list_except_ok_iff _ _).mp hPostInit
      have hPreInit : ∀ u ∈ fPre.body.allInstrs, u.checkDefaultInit targetN = .ok () := by
        intro u hu
        rw [hFPreBody, allInstrs_append, List.mem_append] at hu
        rcases hu with hu | hu
        · refine allInstrs_of_instructions_rewrite (fun u => u.checkDefaultInit targetN = .ok ())
            n' fn (freshLoopLabel fn) (restartInstructions fn (freshLoopLabel fn)) [] fn.body
            preBody postBody hPreBody hPostBody (n'.imports.size + idx) hSelfIdx rfl rfl
            (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_ u hu
          intro v hv
          apply hPostInit v
          rw [hFPostBody, allInstrs_append, List.mem_append]; left
          rw [allInstrs_cons, List.mem_append]; left
          apply List.mem_cons_of_mem
          cases hFT : functionBodyFallsThrough fn with
          | false => simpa [hFT] using hv
          | true =>
              simp only [↓reduceIte, allInstrs_append, List.mem_append]
              exact .inl hv
        · rcases functionTerminal_eq_nil_or_unreachable n' fn with hT | hT <;> rw [hT] at hu
          · simp [allInstrs_nil] at hu
          · simp [allInstrs_cons, allInstrs_nil] at hu; subst u; rfl
      refine bind_ok ((forIn_list_except_ok_iff _ _).mpr hPreInit) ?_
      have hLocsEq : fPost.params ++ fPost.locals =
          (fn.params.toList ++ fn.locals.toList).map (fun e => abiKind e.2) := by
        rw [← hP, ← hL, hPPre, hLPre, List.map_append]
      have hLocsPreEq : fPre.params ++ fPre.locals =
          (fn.params.toList ++ fn.locals.toList).map (fun e => abiKind e.2) := by
        rw [hPPre, hLPre, List.map_append]
      have hResPostEq : fPost.results = fn.results.toList.map abiKind := by rw [← hR, hRPre]
      have hResPreEq : fPre.results = fn.results.toList.map abiKind := hRPre
      have hResLenEq : fPost.results.length = fn.results.size := by simp [hResPostEq]
      have hResPreLenEq : fPre.results.length = fn.results.size := by simp [hResPreEq]
      rw [hLocsEq, hResPostEq, hFPostBody] at hPostStraight
      rw [hLocsPreEq, hResPreEq, hFPreBody]
      simp only [List.length_map, Array.length_toList] at hPostStraight ⊢
      rw [show [Wasm.Instruction.loop 0 0 _] ++ _ =
          [Wasm.Instruction.loop 0 0 _] ++ _ from rfl, checkTypes_append] at hPostStraight
      obtain ⟨optAfterLoop, hLoopCT, _⟩ := bind_success hPostStraight
      rw [Wasm.Program.checkTypes] at hLoopCT
      simp only [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock,
                  Wasm.declaredTypes?, List.length_nil, ↓reduceIte, Wasm.CheckState.applySig,
        forIn_list_nil, List.reverse_nil, List.map_nil, List.nil_append,
        bind, Except.bind, pure, Except.pure] at hLoopCT
      -- Analyze `functionBodyFallsThrough fn`!
      cases hFT : functionBodyFallsThrough fn with
      | false =>
          simp only [hFT, Bool.false_eq_true, ↓reduceIte] at hLoopCT
          cases hInner : Wasm.Program.checkTypes targetN
              ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
              (fn.results.toList.map abiKind)
              [(0, some []), (fn.results.size, some (fn.results.toList.map abiKind))]
              postBody { stack := [], unreachable := false, initialized := List.range fPost.params.length } with
          | error _ => rw [hInner] at hLoopCT; cases hLoopCT
          | ok optPost =>
              rw [hInner] at hLoopCT
              obtain ⟨optPre, hPreCT, hEqOpt⟩ := checkTypes_invert_rewrite targetN n' fn
                (freshLoopLabel fn) hNodup (n'.imports.size + idx) hSelfIdx hSelfSig
                [] [] (fun _ h => nomatch h) rfl (fun _ h => nomatch h)
                fn.body preBody postBody hFreshBody hRTM hPreBody hPostBody
                { stack := [], initialized := List.range fPre.params.length }
                { stack := [], unreachable := false, initialized := List.range fPost.params.length }
                ⟨rfl, rfl⟩ optPost hInner
              simp only [List.nil_append] at hPreCT
              rw [checkTypes_append, hPreCT]
              cases optPost with
              | none =>
                  cases optPre with
                  | none => simp [bind, Except.bind, pure, Except.pure]
                  | some _ => cases hEqOpt
              | some sPostEnd =>
                  cases optPre with
                  | none => cases hEqOpt
                  | some sPreEnd =>
                      -- `flow.fallthrough = none`!
                      have hFlowNone : flow.fallthrough = none := by
                        rw [hFT] at hFallsEq; cases hF : flow.fallthrough <;> simp [hF] at hFallsEq; rfl
                      have hTermCheck : checkInstructions
                          { module := n', function := fn, locals := (fn.params ++ fn.locals).toList }
                          (some []) fn.body = .ok flow := by
                        rw [checkInstructions_unindexed_eq_validationContext n' fn hNodup]
                        exact hChkFn
                      have hEndUnr : ∃ sFin,
                          Wasm.Program.checkTypes targetN
                            ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
                            (fn.results.toList.map abiKind)
                            [(fn.results.size, some (fn.results.toList.map abiKind))]
                            (functionTerminal n' fn) sPreEnd = .ok (some sFin) ∧
                          sFin.stack = [] ∧ sFin.unreachable = true := by
                        unfold functionTerminal
                        dsimp only
                        rw [hTermCheck]
                        simp only [hFlowNone, Option.isNone_none, ↓reduceIte]
                        cases hLast : fn.body.getLast? with
                        | some ins =>
                            cases ins with
                            | ret =>
                                have hU := checkTypes_ends_unreachable_of_last_term targetN n' fn []
                                  (fn.results.toList.map abiKind)
                                  [(fn.results.size, some (fn.results.toList.map abiKind))]
                                  fn.body preBody _ sPreEnd hPreBody (.inl hLast) hPreCT
                                exact ⟨sPreEnd, by rw [Wasm.Program.checkTypes]; rfl, hU⟩
                            | unreachable =>
                                have hU := checkTypes_ends_unreachable_of_last_term targetN n' fn []
                                  (fn.results.toList.map abiKind)
                                  [(fn.results.size, some (fn.results.toList.map abiKind))]
                                  fn.body preBody _ sPreEnd hPreBody (.inr (.inl hLast)) hPreCT
                                exact ⟨sPreEnd, by rw [Wasm.Program.checkTypes]; rfl, hU⟩
                            | br l =>
                                have hU := checkTypes_ends_unreachable_of_last_term targetN n' fn []
                                  (fn.results.toList.map abiKind)
                                  [(fn.results.size, some (fn.results.toList.map abiKind))]
                                  fn.body preBody _ sPreEnd hPreBody (.inr (.inr ⟨l, hLast⟩)) hPreCT
                                exact ⟨sPreEnd, by rw [Wasm.Program.checkTypes]; rfl, hU⟩
                            | _ =>
                                refine ⟨{ sPreEnd with stack := [], unreachable := true }, ?_, rfl, rfl⟩
                                rw [Wasm.Program.checkTypes]; simp [bind, Except.bind, pure, Except.pure]
                                rw [Wasm.Program.checkTypes]; rfl
                        | none =>
                            refine ⟨{ sPreEnd with stack := [], unreachable := true }, ?_, rfl, rfl⟩
                            rw [Wasm.Program.checkTypes]; simp [bind, Except.bind, pure, Except.pure]
                            rw [Wasm.Program.checkTypes]; rfl
                      obtain ⟨sFin, hTermCT, hFinSt, hFinUnr⟩ := hEndUnr
                      simp only [bind, Except.bind, hTermCT]
                      have hReqOk : sFin.requireArity fn.results.size =
                          .ok (List.replicate fn.results.size none) := by
                        simp [Wasm.CheckState.requireArity, hFinSt, hFinUnr]
                      simp only [hReqOk]
                      have hForOk : forIn (m := Except String)
                          ((List.replicate fn.results.size none).reverse.zip
                            (fn.results.toList.map abiKind)) PUnit.unit
                          (fun (x : Wasm.CheckedType × Wasm.ValueType) _ =>
                            if (!Wasm.checkedCompat targetN x.1 x.2) = true then do
                              throw "type mismatch"
                              pure (ForInStep.yield PUnit.unit)
                            else pure (ForInStep.yield PUnit.unit)) = Except.ok () := by
                        rw [forIn_list_yield_ok_iff]
                        · intro p hp
                          have hLeftNone : p.1 = none := by
                            have hMem := List.of_mem_zip hp
                            have hInRep : p.1 ∈ List.replicate fn.results.size (none : Wasm.CheckedType) := by
                              simpa [List.reverse_replicate] using hMem.1
                            exact List.eq_of_mem_replicate hInRep
                          simp [hLeftNone, Wasm.checkedCompat, pure, Except.pure]
                        · intro p _
                          split <;> simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
                            pure, Except.pure]
                      simp only [bind, Except.bind] at hForOk
                      rw [hForOk]; rfl
      | true =>
          simp only [hFT, ↓reduceIte] at hLoopCT
          rw [checkTypes_append] at hLoopCT
          cases hInner : Wasm.Program.checkTypes targetN
              ((fn.params.toList ++ fn.locals.toList).map fun e => abiKind e.2)
              (fn.results.toList.map abiKind)
              [(0, some []), (fn.results.size, some (fn.results.toList.map abiKind))]
              postBody { stack := [], unreachable := false, initialized := List.range fPost.params.length } with
          | error _ => rw [hInner] at hLoopCT; cases hLoopCT
          | ok optPost =>
              rw [hInner] at hLoopCT
              obtain ⟨optPre, hPreCT, hEqOpt⟩ := checkTypes_invert_rewrite targetN n' fn
                (freshLoopLabel fn) hNodup (n'.imports.size + idx) hSelfIdx hSelfSig
                [] [] (fun _ h => nomatch h) rfl (fun _ h => nomatch h)
                fn.body preBody postBody hFreshBody hRTM hPreBody hPostBody
                { stack := [], initialized := List.range fPre.params.length }
                { stack := [], unreachable := false, initialized := List.range fPost.params.length }
                ⟨rfl, rfl⟩ optPost hInner
              simp only [List.nil_append] at hPreCT
              have hFlowSome : ∃ stk, flow.fallthrough = some stk := by
                rw [hFT] at hFallsEq; cases hF : flow.fallthrough <;> simp [hF] at hFallsEq; exact ⟨_, rfl⟩
              obtain ⟨stk, hFlowStk⟩ := hFlowSome
              have hTermNil : functionTerminal n' fn = [] := by
                unfold functionTerminal
                dsimp only
                rw [checkInstructions_unindexed_eq_validationContext n' fn hNodup, hChkFn]
                simp [hFlowStk]
              rw [hTermNil, List.append_nil, hPreCT]
              cases optPost with
              | none =>
                  cases optPre with
                  | none => simp [bind, Except.bind, pure, Except.pure]
                  | some _ => cases hEqOpt
              | some sPostEnd =>
                  cases optPre with
                  | none => cases hEqOpt
                  | some sPreEnd =>
                      -- Extract `sPostEnd.applySig targetN ((fn.results.toList.map abiKind).reverse, []) = .ok _` from `[.ret]` in `hLoopCT`
                      simp only [bind, Except.bind] at hLoopCT
                      rw [Wasm.Program.checkTypes] at hLoopCT
                      cases hRetPost : sPostEnd.applySig targetN ((fn.results.toList.map abiKind).reverse, []) with
                      | error _ => simp [hRetPost, bind, Except.bind] at hLoopCT
                      | ok sAfterRetPost =>
                          obtain ⟨sAfterRetPre, hRetPre, _⟩ :=
                            applySig_stateEq targetN hEqOpt _ sAfterRetPost hRetPost
                          -- Stack height of `sPreEnd` equals `stk.length = fn.results.size`!
                          obtain ⟨hPreUnr, hPreLen⟩ := checkTypes_height_of_checkInstructions
                            hSigMatch hMemMatch [] [] [(fn.results.size, some (fn.results.toList.map abiKind))]
                            fn.body preBody [] stk flow
                            { stack := [], initialized := List.range fPre.params.length } sPreEnd
                            hChkFn hFlowStk hPreBody rfl rfl hPreCT
                          have hStkLen : stk.length = fn.results.size := by
                            have hM := hResMatches stk hFlowStk
                            unfold stackMatches at hM
                            simpa using (Bool.and_eq_true_iff.mp hM).1
                          have hExactLen : sPreEnd.stack.length = fn.results.size := by omega
                          have hReqAr : sPreEnd.requireArity fn.results.size = .ok sPreEnd.stack := by
                            simp [Wasm.CheckState.requireArity, hPreUnr, hExactLen]
                          simp only [bind, Except.bind, hReqAr]
                          have hForOk : forIn (m := Except String)
                              (sPreEnd.stack.reverse.zip (fn.results.toList.map abiKind))
                              PUnit.unit
                              (fun (x : Wasm.CheckedType × Wasm.ValueType) _ =>
                                if (!Wasm.checkedCompat targetN x.1 x.2) = true then do
                                  throw "type mismatch"
                                  pure (ForInStep.yield PUnit.unit)
                                else pure (ForInStep.yield PUnit.unit)) = Except.ok () := by
                            rw [forIn_list_yield_ok_iff]
                            · -- Every pair in `sPreEnd.stack.reverse.zip (fn.results.toList.map abiKind)` satisfies `checkedCompat`
                              -- directly from `hRetPre : sPreEnd.applySig targetN (resTypes.reverse, []) = .ok _`!
                              have hZipOk : ∀ (ts : List Wasm.ValueType) (a b : Wasm.CheckState),
                                  a.unreachable = false → a.stack.length = ts.length →
                                  (forIn (m := Except String) ts a (fun t cur => do
                                    let cur' ← cur.popExpected targetN t; pure (.yield cur'))) = .ok b →
                                  ∀ p ∈ a.stack.zip ts, Wasm.checkedCompat targetN p.1 p.2 = true := by
                                intro ts
                                induction ts with
                                | nil => intro _ _ _ _ _ p hp; simp at hp
                                | cons t rest ihT =>
                                    intro a b haU haL hL p hp
                                    simp only [forIn_list_cons,
                                      bind, Except.bind, pure, Except.pure] at hL
                                    cases hSt : a.stack with
                                    | nil => simp [hSt] at haL
                                    | cons hd tl =>
                                        by_cases hComp : Wasm.checkedCompat targetN hd t = true
                                        · have hPop : a.popExpected targetN t = .ok { a with stack := tl } := by
                                            simp [Wasm.CheckState.popExpected, hSt, hComp]
                                          rw [hPop] at hL
                                          simp only [hSt, List.zip_cons_cons, List.mem_cons] at hp
                                          rcases hp with rfl | hp'
                                          · exact hComp
                                          · exact ihT { a with stack := tl } b haU (by simp [hSt] at haL; omega) hL p hp'
                                        · simp [Wasm.CheckState.popExpected, hSt, hComp] at hL
                              unfold Wasm.CheckState.applySig at hRetPre
                              obtain ⟨cRet, hLoopRet, _⟩ := bind_success hRetPre
                              have hAllRev := hZipOk (fn.results.toList.map abiKind).reverse sPreEnd cRet
                                hPreUnr (by simp [hExactLen]) hLoopRet
                              intro p hp
                              have hInRev : p ∈ sPreEnd.stack.zip (fn.results.toList.map abiKind).reverse := by
                                obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hp
                                have hZipLen : (sPreEnd.stack.reverse.zip (fn.results.toList.map abiKind)).length =
                                    fn.results.size := by
                                  simp [List.length_zip, hExactLen]
                                have hkN : k < fn.results.size := hZipLen ▸ hk
                                rw [List.mem_iff_getElem]
                                refine ⟨fn.results.size - 1 - k, by simp [List.length_zip, hExactLen]; omega, ?_⟩
                                rw [← hAt]
                                simp only [List.getElem_zip, List.getElem_reverse, hExactLen,
                                  List.length_map, Array.length_toList]
                                have hIdxEq : fn.results.size - 1 - (fn.results.size - 1 - k) = k := by omega
                                exact Prod.ext rfl (by simp only [hIdxEq])
                              simp [hAllRev p hInRev, pure, Except.pure]
                            · intro p _
                              split <;> simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
                                pure, Except.pure]
                          simp only [bind, Except.bind] at hForOk
                          rw [hForOk]; rfl
    · have hFalse : containsDirectSelfTailCall fn fn.body = false := by
        cases h : containsDirectSelfTailCall fn fn.body <;> simp_all
      have hEqPP : fPost = fPre := hNoRew hFalse
      rw [← hEqPP]; exact hPostStraight

/-- **Fully closed compiled consumer (`compiled_meetsContract_of_closedLazy_cold_full`):**
Plugs `adapt_routed_of_compiled` directly into
`HostedProtocolColdFits.compiled_meetsContract_of_closedLazy_cold_closed` across BOTH
`Hosting` modes (`reuse = .frontier` and `reuse = .lists guard`), eliminating
`coldSimulation`, `coldFits`, AND `hAdaptN` completely (including modules with
direct self-tail rewrites). -/
theorem compiled_meetsContract_of_closedLazy_cold_full {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {evalTy : ImpureType}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (request : entry ∈ entries)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (slotted : entry ∈ instanceSlots art.artifact)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (hNotVoid : evalTy ≠ .void)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt :=
  compiled_meetsContract_of_closedLazy_cold_closed art src tgt
    request accepted closures admissible relatedHost slotted found nullary declTy lazy
    declCode hNotVoid (adapt_routed_of_compiled art accepted.start.1)

end FirTalos.HostedSteps

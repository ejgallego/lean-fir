import Fir.Compiler.LinkCoverage.ExtProviders

/-!
# Reporting panic import

The report installer resolves `panicCore` before either batch. Its body
retains the borrowed default and releases the owned message. These are
the only two extra runtime operations the later planner can see.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal Provider

namespace PanicCoverage
open ResidentPanicReport


abbrev writers := #[appendFunction floorReportDescriptor, resetFunction floorReportDescriptor]

def source (m : Fir.Wasm.Module) : Option Fir.Wasm.Import :=
  m.imports.find? (·.declaration? == some panicFunction.name)

def additions (m : Fir.Wasm.Module) : Array Function :=
  if (source m).isSome then #[panicFunction] ++ writers else writers

def operations (m : Fir.Wasm.Module) : Array RuntimeOp :=
  collectRuntimeOps (m.functions.push panicFunction)

def output (m : Fir.Wasm.Module) : Fir.Wasm.Module := {
  m with
  functions := m.functions ++ additions m
  imports := if (source m).isSome then
    (operations m).mapIdx runtimeImport ++ removeImport (externals m) panicFunction.name
    else m.imports
  runtimeOperations := if (source m).isSome then operations m else m.runtimeOperations
  exports := m.exports.push resetName
  memory := some ResidentRuntime.residentMemory }

theorem additions_mem {m : Fir.Wasm.Module} {f : Function} (h : f ∈ additions m) :
    f = panicFunction ∨ f = appendFunction floorReportDescriptor ∨
      f = resetFunction floorReportDescriptor := by
  unfold additions at h
  split at h
  · simpa [writers] using h
  · exact Or.inr (by simpa [writers] using h)

def Extra (op : RuntimeOp) : Prop := op = .inc 1 true ∨ op = .dec 1 false none

theorem collected (fs gs : Array Function) (op : RuntimeOp) :
    op ∈ (collectRuntimeOps (fs ++ gs)).toList ↔
      op ∈ (collectRuntimeOps fs).toList ∨ op ∈ (collectRuntimeOps gs).toList := by
  simp only [(collectRuntimeOps_nodup_and_mem _).2, Array.toList_append, List.mem_append]
  exact ⟨fun ⟨f, h, body⟩ => h.elim (fun a => .inl ⟨f,a,body⟩) (fun b => .inr ⟨f,b,body⟩),
    fun h => h.elim (fun ⟨f,a,body⟩ => ⟨f,.inl a,body⟩) (fun ⟨f,b,body⟩ => ⟨f,.inr b,body⟩)⟩

theorem operations_mem (v : validateModule m = .ok ()) (op : RuntimeOp) :
    op ∈ (operations m).toList ↔ op ∈ m.runtimeOperations.toList ∨ Extra op := by
  have fact := (moduleShapeFacts_iff _).mp (ecValidateModuleParts v).1
  have cover := (runtimeOperationsCover_iff _ _).mp fact.rtOpsCover op
  have single : op ∈ (collectRuntimeOps #[panicFunction]).toList ↔ Extra op := by
    rw [(collectRuntimeOps_nodup_and_mem _).2]
    simp [panicFunction, HasRuntimeOpInstr, Extra]
  unfold operations
  rw [← Array.append_singleton, collected, single, Array.mem_toList_iff, cover,
    Array.mem_toList_iff]

def ref : Fir.Wasm.Module := { coreMemRefModule with
  functions := #[appendFunction floorReportDescriptor]
  imports := #[runtimeImport 0 (.inc 1 true), runtimeImport 1 (.dec 1 false none)] }

theorem checked (p : Form n ys)
    (app : appendFunction floorReportDescriptor ∈ n.functions.toList)
    (rc : ∀ op, Extra op → op ∈ n.runtimeOperations.toList)
    (mem : n.memory = some ResidentRuntime.residentMemory) :
    validateFunctionWithIndex n.checkIndex n panicFunction = .ok () := by
  apply validateFunction_of_checkFnOk ref n panicFunction
    (by decide +kernel) (by decide +kernel) (fun _ => by simp [mem])
    (fun i k h => False.elim (coreMemRefModule_no_globs i k h)) _ (by decide +kernel)
  intro t s h
  cases t with
  | runtime op =>
    rw [p.index.1]
    change (if ref.imports.any (·.key == .runtime op) then some op.signature else none) = some s at h
    by_cases hit : ref.imports.any (·.key == .runtime op) = true
    · have extra : Extra op := by
        rw [← Array.any_toList, List.any_eq_true] at hit
        obtain ⟨i, hi, eq⟩ := hit
        have key := beq_iff_eq.mp eq
        simp only [ref, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact .inl (ImportKey.runtime.inj key).symm
        · exact .inr (ImportKey.runtime.inj key).symm
      rw [ite_eq_left hit] at h
      rw [ite_eq_left (rc op extra), h]
    · rw [ite_eq_right hit] at h; cases h
  | declaration d =>
    simp [Module.callSignature?, ref, runtimeImport, Import.declaration?] at h
    obtain ⟨rfl, rfl⟩ := h
    exact p.local_sig _ app

variable {m : Fir.Wasm.Module}

structure Inputs (m : Fir.Wasm.Module) : Prop where
  valid : validateModule m = .ok ()
  memory : m.memory = none
  data : m.dataSegments = #[]
  ext : ∀ i ∈ (externals m).toList, i.moduleName ≠ "fir"
  sig : ∀ i ∈ (externals m).toList, i.declaration? = some panicFunction.name →
    i.signature = panicFunction.signature
  imports : ∀ i ∈ m.imports, i.declaration? ≠ some appendName ∧
    i.declaration? ≠ some appendBoundsName ∧ i.declaration? ≠ some resetName
  functions : ∀ f ∈ m.functions, f.name ≠ appendName ∧
    f.name ≠ appendBoundsName ∧ f.name ≠ resetName
  exports : ∀ e ∈ m.exports, e.toString ≠ "memory"
  init : ∀ name ∈ m.initializers, name ∈ m.functions.map (·.name)

theorem Inputs.fresh (p : Inputs m) (w : Function) (hw : w ∈ writers.toList) :
    w.name ∉ (m.functions.map (·.name)).toList ∧
      w.name ∉ ((externals m).filterMap (·.declaration?)).toList := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp h)
    rcases hw with rfl | rfl
    · exact (p.functions _ hf).1 he
    · exact (p.functions _ hf).2.2 he
  · intro h
    obtain ⟨i, hi, he⟩ := Array.mem_filterMap.mp (Array.mem_toList_iff.mp h)
    have hmi := (Array.mem_filter.mp hi).1
    rcases hw with rfl | rfl
    · exact (p.imports _ hmi).1 he
    · exact (p.imports _ hmi).2.2 he

theorem writer_ops : collectRuntimeOps writers = #[] := by
  apply collectRuntimeOps_empty_of_noRuntimeOp
  intro f hf i hi
  have nr : f.body.all noRuntimeOpBool = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide +kernel
  exact noRuntimeOp_of_bool i (List.all_eq_true.mp nr i hi)

theorem source_spec {i : Fir.Wasm.Import} (found : source m = some i) :
    i ∈ (externals m).toList ∧ i.declaration? = some panicFunction.name := by
  have matchName : i.declaration? = some panicFunction.name :=
    beq_iff_eq.mp (Array.find?_some (p := fun j : Fir.Wasm.Import => j.declaration? == some panicFunction.name) found)
  have hi : i ∈ (externals m).toList := by
    rw [Array.mem_toList_iff, externals, Array.mem_filter]
    refine ⟨Array.mem_of_find?_eq_some found, ?_⟩
    cases hk : i.key with
    | runtime _ => simp [Import.declaration?, hk] at matchName
    | external _ => simp [Import.operation?, hk]
  exact ⟨hi,matchName⟩

theorem Inputs.extension (p : Inputs m) {i : Fir.Wasm.Import} (found : source m = some i) :
    Extension m (output m) (externals m) (removeImport (externals m) panicFunction.name) := by
  obtain ⟨hi,matchName⟩ := source_spec found
  refine (Form.initial p.valid p.ext).promote p.valid i hi panicFunction matchName
    (p.sig i hi matchName).symm writers p.fresh (by decide +kernel) ?_ ?_ ?_ rfl rfl rfl
  · simp [output, additions, found]
  · simp [output, found]
  · intro op hop
    simp only [output, found, Option.isSome_some, ite_true]
    exact (operations_mem p.valid op).mpr (.inl hop)

theorem Inputs.validated (p : Inputs m) {i : Fir.Wasm.Import} (found : source m = some i) :
    validateModule (output m) = .ok () := by
  have e := p.extension found
  have opEq : (output m).runtimeOperations = operations m := by simp [output,found]
  have fnEq : (output m).functions = m.functions.push panicFunction ++ writers := by
    simp [output,additions,found]
  have app : appendFunction floorReportDescriptor ∈ (output m).functions.toList := by
    rw [fnEq]; simp [writers]
  have reset : resetFunction floorReportDescriptor ∈ (output m).functions.toList := by
    rw [fnEq]; simp [writers]
  have old := (moduleShapeFacts_iff _).mp (ecValidateModuleParts p.valid).1
  apply e.valid_module rfl rfl
  · intro op hop
    rw [opEq, operations_mem p.valid] at hop
    rcases hop with h | rfl | rfl
    · exact .inl h
    · right; unfold Ordinary; decide +kernel
    · right; unfold Ordinary; decide +kernel
  · rw [opEq]; exact (collectRuntimeOps_nodup_and_mem _).1
  · rw [fnEq, opEq, runtimeOperationsCover_iff]
    intro op
    rw [← Array.mem_toList_iff, collected, writer_ops]
    simp [operations]
  · have fresh : resetName ∉ m.exports.toList :=
      fun h => (p.fresh _ (show resetFunction floorReportDescriptor ∈ writers.toList from by
        simp)).1 (old.exportsInFns _ h)
    simp only [output, Array.toList_push, List.nodup_append]
    exact ⟨firstDuplicateIndexed?_none_nodup _ old.exportsNodup, by simp,
      by intro a ha b hb eq; rw [List.mem_singleton] at hb; exact fresh ((eq.trans hb) ▸ ha)⟩
  · intro name hn
    simp only [output, Array.toList_push, List.mem_append, List.mem_singleton] at hn
    rw [Array.toList_map]
    rcases hn with h | rfl
    · have hfn := old.exportsInFns name h
      rw [Array.toList_map] at hfn
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hfn
      exact List.mem_map.mpr ⟨f,e.retain _ hf,rfl⟩
    · exact List.mem_map.mpr ⟨_,reset,rfl⟩
  · intro name hn
    simp only [output, Array.toList_push, List.mem_append, List.mem_singleton] at hn
    rcases hn with h | rfl
    · exact p.exports _ (Array.mem_toList_iff.mp h)
    · exact resetName_toString_ne_memory
  · simp [output,p.data]
  · intro f hf
    rw [fnEq, Array.toList_append, Array.toList_push] at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (h | rfl) | rfl | rfl
    · exact .inl h
    · right
      exact checked e.dst app (fun op hop => by rw [opEq, operations_mem p.valid]; exact .inr hop) rfl
    · exact .inr (validateFunction_appendFunction (m := output m) rfl)
    · exact .inr (validateFunction_resetFunction (m := output m) rfl)

def replaced (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with
    functions := m.functions.push panicFunction
    imports := (operations m).mapIdx runtimeImport ++ removeImport (externals m) panicFunction.name
    runtimeOperations := operations m }

theorem Inputs.step (p : Inputs m) {i : Fir.Wasm.Import} (found : source m = some i) :
    rprInstallPanic m = .ok (replaced m) := by
  obtain ⟨hi, name⟩ := source_spec found
  have sig : (i.signature == panicFunction.signature) = true := by
    rw [p.sig i hi name]; exact signature_beq_refl _
  have ext : m.imports.filter (fun j => j.operation?.isNone && j.declaration? != some panicFunction.name)
      = removeImport (externals m) panicFunction.name := by
    apply Array.toList_inj.mp
    simp only [removeImport, externals, Array.toList_filter, List.filter_filter]
    simp [Bool.and_comm]
  unfold rprInstallPanic
  unfold source at found
  rw [found]
  dsimp only [Function.signature] at sig
  simp only [sig, ext, ↓reduceIte]
  rfl

theorem Inputs.installed (p : Inputs m) {i : Fir.Wasm.Import} (found : source m = some i) :
    installFunctions { capacity := floorReportBytes } m =
      .ok (output m, floorReportDescriptor) := by
  have result : { (replaced m) with
      functions := (replaced m).functions ++ writers
      exports := (replaced m).exports.push resetName
      memory := some ResidentRuntime.residentMemory } = output m := by
    simp [replaced, output, additions, found]
  unfold installFunctions rprValidateInput rprValidateOutput
  rw [p.valid, p.data, place_floorReportBytes_empty, p.memory]
  dsimp only [Option.all, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  simp only [↓reduceIte]
  rw [forIn_list_except_ok (h := by
    intro nm hnm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
    have noI : m.imports.any (·.declaration? == some nm) = false := by
      rw [← Array.any_toList, List.any_eq_false]
      intro j hj eq
      have ne := p.imports j (Array.mem_toList_iff.mp hj)
      have decl := beq_iff_eq.mp eq
      rcases hnm with rfl | rfl | rfl
      · exact ne.1 decl
      · exact ne.2.1 decl
      · exact ne.2.2 decl
    have noF : m.functions.any (·.name == nm) = false := by
      rw [← Array.any_toList, List.any_eq_false]
      intro f hf eq
      have ne := p.functions f (Array.mem_toList_iff.mp hf)
      have name := beq_iff_eq.mp eq
      rcases hnm with rfl | rfl | rfl
      · exact ne.1 name
      · exact ne.2.1 name
      · exact ne.2.2 name
    simp [noI,noF])]
  dsimp only
  rw [p.step found]
  dsimp only
  rw [result, p.validated found]
  rfl

theorem absent (h : source m = none) (i : Fir.Wasm.Import) (hi : i ∈ m.imports) :
    i.declaration? ≠ some panicFunction.name := by
  intro eq
  unfold source at h
  exact Array.find?_eq_none.mp h i hi (beq_iff_eq.mpr eq)

theorem Inputs.install (p : Inputs m) :
    installFunctions { capacity := floorReportBytes } m = .ok (output m, floorReportDescriptor) ∧
    validateModule (output m) = .ok () := by
  cases h : source m with
  | none =>
    have plain := installFunctions_ok_of_valid_no_panic p.valid p.memory p.data (absent h)
      p.imports p.functions p.exports
    simpa only [output, additions, h, Option.isSome_none, Bool.false_eq_true, ite_false, writers]
      using And.intro plain.1 plain.2.1
  | some i => exact ⟨p.installed h, p.validated h⟩

theorem Inputs.remaining (p : Inputs m) (i : Fir.Wasm.Import)
    (hi : i ∈ (externals (output m)).toList) :
    i ∈ (externals m).toList ∧ i.declaration? ≠ some panicFunction.name := by
  cases h : source m with
  | none =>
    have eq : (output m).imports = m.imports := by simp [output,h]
    unfold externals at hi
    rw [eq] at hi
    exact ⟨hi, absent h i (Array.mem_filter.mp (Array.mem_toList_iff.mp hi)).1⟩
  | some j =>
    rw [(p.extension h).dst.external_eq] at hi
    simpa only [removeImport, Array.toList_filter, List.mem_filter, bne_iff_ne] using hi

theorem Inputs.retain (p : Inputs m) (op : RuntimeOp) (ho : op ∈ m.runtimeOperations) :
    op ∈ (output m).runtimeOperations := by
  cases h : source m with
  | none => simpa [output,h] using ho
  | some _ => exact Array.mem_toList_iff.mp ((p.extension h).ops op (Array.mem_toList_iff.mpr ho))

theorem Inputs.origins (p : Inputs m) (op : RuntimeOp) (ho : op ∈ (output m).runtimeOperations) :
    op ∈ m.runtimeOperations ∨ Extra op := by
  unfold output at ho
  dsimp only at ho
  split at ho
  · have eq := (operations_mem p.valid op).mp (Array.mem_toList_iff.mpr ho)
    exact eq.imp_left Array.mem_toList_iff.mp
  · exact .inl ho

theorem Inputs.unchanged (p : Inputs m) (op : RuntimeOp) (ne : ¬Extra op) :
    (output m).runtimeOperations.contains op = m.runtimeOperations.contains op := by
  rw [Bool.eq_iff_iff, Array.contains_iff_mem, Array.contains_iff_mem]
  exact ⟨fun h => (p.origins op h).resolve_right ne, p.retain op⟩

theorem Inputs.core (p : Inputs m) (c : CoreLinkableModule m) : CoreLinkableModule (output m) := by
  refine ⟨?_, c.2⟩
  intro op hop
  rcases p.origins op hop with h | rfl | rfl
  · exact c.1 _ h
  · unfold CoreLinkableRuntimeOp; decide +kernel
  · unfold CoreLinkableRuntimeOp; decide +kernel

theorem Inputs.guards (p : Inputs m) (g : AllInitializersHaveCacheGuard m) :
    AllInitializersHaveCacheGuard (output m) := by
  intro name hn f hf eq
  have old : f ∈ m.functions := by
    change f ∈ m.functions ++ additions m at hf
    rcases Array.mem_append.mp hf with h | h
    · exact h
    exfalso
    have old := Array.mem_toList_iff.mpr (p.init name hn)
    rw [← eq] at old
    unfold additions at h
    split at h
    · rename_i active
      rcases Array.mem_append.mp h with panic | w
      · obtain ⟨i, found⟩ := Option.isSome_iff_exists.mp active
        obtain ⟨hi, decl⟩ := source_spec found
        have hp : f = panicFunction := by simpa using panic
        subst f
        refine (Form.initial p.valid p.ext).disjoint _ ?_ old
        rw [Array.toList_filterMap]
        exact List.mem_filterMap.mpr ⟨i,hi,decl⟩
      · exact (p.fresh _ (Array.mem_toList_iff.mpr w)).1 old
    · exact (p.fresh _ (Array.mem_toList_iff.mpr h)).1 old
  obtain ⟨k, results, access⟩ := g name hn f old eq
  exact ⟨k, results, p.retain _ access⟩

end PanicCoverage
end Fir.Compiler.LinkCoverageGeneral

import Fir.Compiler.LinkCoverage.StringLimit
import Fir.Compiler.LinkCoverage.LiteralFailure

/-!
# Where the oversized literal fails

Use the actual closed application policy, with both source entries requested.
The string remains symbolic, including in the probes used by the resident linker.
The string step fails before encoding, so the binary-size check is never reached.
-/

namespace Fir.Compiler.LinkCoverageGeneral.StringLimit
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

open LiteralFailure hiding actual publicNames
export LiteralFailure (first)

private theorem largeString : (`large).toString = "large" :=
  Fir.Compiler.LinkCoverage.simple_id_toString "large" (by decide) (by decide) (by decide +kernel)

private theorem largePlain : binaryPlain `large = true := by
  have p : binaryLocalPlain `large = true :=
    plainLocal "large" largeString (by decide +kernel)
      (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
      (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
      (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
      (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
  simp only [binaryLocalPlain, Bool.and_eq_true] at p
  simp only [binaryPlain, p.1.1, largeString]
  simp [String.startsWith_string_eq_false_iff] <;> decide +kernel

def installed (s : String) : Fir.Wasm.Module :=
  { rawSource s with
    functions := #[big s, small, ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]
    exports := #[`large, `main, ResidentPanicReport.resetName]
    memory := some ResidentRuntime.residentMemory }

theorem lowered (s : String) :
    lowerWithTailCalls (program s) = .ok (rawSource s) ∧
    validateModule (rawSource s) = .ok () := by
  obtain ⟨acc,sup⟩ := admission (fun _ _ => (none : Option (Unit × Unit))) s
  obtain ⟨raw, low, raw_ok, valid, _, _⟩ :=
    lowerWithTailCalls_ok_of_supported sup.1.1 (Coverage.accepted_program_names_unique acc)
  have heq := rawEq s raw_ok
  subst raw
  refine ⟨?_, valid⟩
  change Fir.Wasm.lower (program s) = .ok (rawSource s) at raw_ok
  rw [Coverage.lowerWithTailCalls_eq_of_valid raw_ok valid]
  rfl'

theorem prepared (s : String) : BinaryNames.prepare (rawSource s) = rawSource s := by
  have names : (bnTable (rawSource s)).isEmpty = true := by
    simp [bnTable, bnRegister, rawSource, big, small, fn, Fir.Compiler.LinkCoverage.main_binaryPlain, largePlain]
  have locals : (rawSource s).functions.all bnFunctionLocalsPlain = true := by
    simp [rawSource, bnFunctionLocalsPlain, big, small, fn, uPlain, xPlain, bnInstrsLocalsPlain]
  simp [BinaryNames.prepare, names, locals]

theorem install (s : String) :
    ResidentPanicReport.installFunctions { capacity := floorReportBytes } (rawSource s) =
      .ok (installed s, floorReportDescriptor) ∧ validateModule (installed s) = .ok () := by
  have result := installFunctions_ok_of_valid_no_panic (lowered s).2 rfl rfl
    (by intro i hi; simp [rawSource] at hi; subst i; exact ResidentPanicReport.isPanicImport_runtimeImport _ _)
    (by intro i hi; simp [rawSource] at hi; subst i; exact ⟨nofun,nofun,nofun⟩)
    (by
      intro f hf; simp [rawSource] at hf
      rcases hf with rfl | rfl <;> simp only [big, small, fn] <;> decide +kernel)
    (by
      intro e he; simp [rawSource] at he
      rcases he with rfl | rfl <;> simp [largeString, mainString])
  exact ⟨result.1, result.2.1⟩

private def publicNames : Array Name :=
  ((#[`main, `large].map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName)

theorem routed (s : String) : CachedExport.route (installed s) publicNames = .ok (installed s) := by
  rfl'

private theorem actual (s : String) (fs : Array Function)
    (closed : fs.toList.all (fun f => f.body.all noRuntimeOpBool) = true) :
    collectRuntimeOps ((installed s).functions ++ fs) = #[op s] := by
  exact LiteralFailure.actual _ _ (install s).2 rfl rfl fs closed

theorem specialized (s : String) :
    ResidentRelease.specializeCheckedDecrements (installed s) = installed s := by
  have A : collectRuntimeOps (installed s).functions = #[op s] := by
    simpa only [Array.append_empty] using actual s #[] rfl
  have F : (installed s).functions.map ResidentRelease.specializeCheckedDecrementFunction =
      (installed s).functions := Array.ext (by simp) fun i _ _ => by simp [ResidentRelease.specializeCheckedDecrementFunction_eq]
  simp only [ResidentRelease.specializeCheckedDecrements, F, A]
  rfl'

def exports : Array Name := #[`main, `large]
def policy (s : String) := closedReportPolicy (rawSource s) exports

def failAt (length : Nat) : Source.CompileError :=
  .manifest s!"failed to internalize resident String literals: {repr (ResidentLiteral.LinkError.metadataOverflow "string UTF-8 byte count" length)}"

def failure (length : Nat) :=
  reprStr (ResidentPanicReport.Error.linker (failAt length))

private theorem planFailure (s : String) {m : Fir.Wasm.Module} {e : Source.CompileError}
    (one : rlApplyPersistentPlan first (installed s) = .ok m)
    (cache : rlApplyStep false .cacheSets m = .ok m)
    (two : rlApplyPersistentPlan plan2Batch m = .error e) :
    rlApplyStepsPlanned (installed s).functions.size (policy s).steps.toList #[] (installed s) =
      .error e := by
  unfold policy
  rw [applyStepsPlanned_closedApp_split]
  have noG : (rawSource s).runtimeOperations.contains .getTag = false := by rfl'
  have noS : (rawSource s).runtimeOperations.contains .isShared = false := by rfl'
  simp only [noG, noS, Bool.false_eq_true, ↓reduceIte, Array.empty_append]
  unfold first at one
  rw [one]
  simp only [Bind.bind, Except.bind, cache, two]

-- Lean's standard formatter uses a partial renderer. Check the printed error by evaluation.
#guard failure (Concrete.maxImmediatePayload + 1) != binaryTooLargeError

private theorem rejectLiteral (pm4 : Fir.Wasm.Module) (s : String)
    (len : Concrete.maxImmediatePayload < s.toUTF8.data.toList.length)
    (single : pm4.runtimeOperations = #[op s])
    (mem : pm4.memory = some ResidentRuntime.residentMemory)
    (imps : pm4.imports = pm4.runtimeOperations.mapIdx runtimeImport)
    (fns : ∀ f ∈ pm4.functions.toList, coreFamilyOfName f.name ≤ 18)
    (exps : ∀ n ∈ pm4.exports.toList, coreFamilyOfName n ≤ 18)
    (alloc : pm4.functions.any (·.name == ResidentAllocator.allocateName) = true) :
    rlApplyStep false .stringLiterals pm4 = .error (failAt s.toUTF8.data.toList.length) := by
  let nm := ResidentLiteral.stringName 0
  have high : coreFamilyOfName nm = 19 := coreFamilyOfName_strLit 0
  have hi : pm4.imports.any (·.declaration? == some nm) = false := by
    rw [imps,single]; rfl'
  have hf : pm4.functions.any (·.name == nm) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨i,lt,h⟩ := Array.any_eq_true.mp hit
    have := fns _ (Array.mem_toList_iff.mpr (Array.getElem_mem lt))
    rw [eq_of_beq h, high] at this; omega
  have he : pm4.exports.contains nm = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have := exps _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hit))
    omega
  have ovr : ResidentLiteral.literalFunction 0 (op s) =
      .error (.metadataOverflow "string UTF-8 byte count" s.toUTF8.data.toList.length) := by
    exact overflow s len 0
  have ops : pm4.runtimeOperations.filter ResidentLiteral.isStringLiteral = #[op s] := by
    rw [single]; rfl'
  have rejected := LiteralFailure.reject ResidentLiteral.isStringLiteral ops mem alloc hi hf he ovr
  unfold rlApplyStep rlTransform ResidentLiteral.internalizeStrings
  simp only [rejected]
  rfl

private structure Ready (s : String) (m : Fir.Wasm.Module) : Prop extends Single (op s) m where
  fns : ∀ f ∈ m.functions.toList, coreFamilyOfName f.name ≤ 14
  exps : ∀ n ∈ m.exports.toList, coreFamilyOfName n ≤ 14
  alloc : m.functions.any (·.name == ResidentAllocator.allocateName) = true
  recycles : m.functions.any (·.name == ResidentAllocator.recycleName) = true
  oom : m.functions.any (·.name == ResidentAllocator.oomTrapName) = true
  inc : m.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true
  dec : m.functions.any (·.name == ResidentRelease.decrementOnceName) = true

private theorem fromSkeleton {m : Fir.Wasm.Module} {name : Name}
    (h : m.functions.any (·.name == name) = true) (extras : Array Function) :
    (skeletons m ++ extras).any (·.name == name) = true := by
  obtain ⟨i,hi,e⟩ := Array.any_eq_true.mp h
  have lt : i < (skeletons m).size := by simpa [skeletons] using hi
  exact Array.any_eq_true.mpr ⟨i, by simp; omega, by rw [Array.getElem_append_left lt]; simpa [skeletons] using e⟩

set_option maxHeartbeats 1500000 in
private theorem secondPlan {s : String} {m : Fir.Wasm.Module}
    (len : Concrete.maxImmediatePayload < s.toUTF8.data.toList.length)
    (h : Ready s m) :
    rlApplyPersistentPlan plan2Batch m = .error (failAt s.toUTF8.data.toList.length) := by
  apply h.toSingle.fail _ (by rfl)
  have nd : m.runtimeOperations.toList.Nodup := by simp [h.ops]
  have sk : ∀ f ∈ (skeletons m).toList, f.body = [] := by simp [skeletons]
  have skFam : ∀ f ∈ (skeletons m).toList, coreFamilyOfName f.name ≤ 14 := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
    exact h.fns g (Array.mem_toList_iff.mpr hg)
  have pf : coreFamilyOfName (probe (op s)).name = 0 := by
    change coreFamilyOfName rlRewriteProbeName = 0
    decide +kernel
  obtain ⟨pm1, boxes, st1, fs1, rt1, im1, mem1, _, _, _, _, _, _, _, ex1, _, spec1, _⟩ :=
    plan2_step_scalarBox m h.mem h.imps nd h.fns h.exps
  have start : rlApplyStep false .scalarBoxesAvailable (probeInput (op s) m) = .ok pm1 := by
    simpa only [probeInput, skeletons, probe, h.ops, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil] using st1
  have b0 : boxes = #[] := by
    apply Array.toList_inj.mp
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro f hf
    obtain ⟨o,ho,nm,_⟩ := spec1 f hf
    simp [h.ops] at ho
    subst o; cases nm
  subst boxes
  have f1 : pm1.functions = skeletons m ++ #[probe (op s)] := by
    rw [h.ops, Array.append_empty] at fs1
    exact fs1
  have r1 : pm1.runtimeOperations = #[op s] := by rw [rt1,h.ops]; rfl'
  have fam1 : ∀ f ∈ pm1.functions.toList, coreFamilyOfName f.name ≤ 15 := by
    intro f hf
    rw [f1] at hf
    simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hf
    rcases hf with hsk | rfl
    · exact Nat.le_succ_of_le (skFam _ hsk)
    · omega
  have pCalls : functionCalls (probe (op s)) [] = [] := by
    simp [probe, functionCalls, instructionCalls]
  have noExt : pm1.imports.filter (·.operation?.isNone) = #[] := by
    rw [im1]; exact runtimeImports_filter_none _
  obtain ⟨pm2,pm3,st2,st3,fs3,rt3,im3,mem3,_,_,_,_,_,_,_,ex3⟩ :=
    plan2_step_numeric_bigNumeric pm1 (skeletons m) #[] (probe (op s)) (by simp [f1]) sk rfl
      (by simp [pCalls]) (by simp) mem1 noExt fam1 ex1
      (by rw [f1]; exact fromSkeleton h.alloc _)
      (by rw [f1]; exact fromSkeleton h.oom _)
      (by rw [f1]; exact fromSkeleton h.dec _)
  rw [Array.append_empty] at fs3
  have r3 := rt3.trans r1
  have i3 : pm3.imports = pm3.runtimeOperations.mapIdx runtimeImport := by rw [im3, im1, rt3]
  have facts := plan2BigHelpers_facts
  have bigNR : ∀ f ∈ plan2BigHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := fun f hf x hx =>
    noRuntimeOp_of_bool x (List.all_eq_true.mp (List.all_eq_true.mp facts.2.2.2.1 f hf) x hx)
  have fam3 : ∀ f ∈ pm3.functions.toList, coreFamilyOfName f.name ≤ 17 := by
    intro f hf
    rw [fs3, ← f1, Array.toList_append, List.mem_append] at hf
    rcases hf with a|b
    · have := fam1 _ a; omega
    · have := of_decide_eq_true (List.all_eq_true.mp facts.2.2.2.2.2.2.1 f b); omega
  have has3 (name : Name) (has : m.functions.any (·.name == name) = true) :
      pm3.functions.any (·.name == name) = true := by
    rw [fs3, Array.append_assoc]; exact fromSkeleton has _
  obtain ⟨pm4,floats,st6,fs4,rt4,im4,mem4,_,_,_,_,_,_,_,ex4,_,spec4,_⟩ :=
    plan2_step_float pm3 (skeletons m) plan2BigHelpers #[op s] (by simp) fs3 sk bigNR
      (r3.trans (by rfl')) i3 mem3 fam3 ex3 (has3 _ h.alloc)
      (by intro o ho; simp [r3] at ho; subst o; intros; nofun)
  have f0 : floats = #[] := by
    apply Array.toList_inj.mp
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro f hf
    obtain ⟨o,ho,nm,_⟩ := spec4 f hf
    simp [r3] at ho; subst o; cases nm
  have same : pm4.functions = pm3.functions := by rw [fs4,f0,Array.append_empty,fs3]; rfl'
  have r4 : pm4.runtimeOperations = #[op s] := rt4.trans (by rfl')
  have hasBig : ∀ nm ∈ lcRnumHelperNamesLit, pm4.functions.any (·.name == nm) = true := by
    intro nm hnm
    obtain ⟨i,hi,e⟩ := Array.any_eq_true.mp (List.all_eq_true.mp facts.2.2.2.2.2.2.2.2.1 nm hnm)
    rw [same,fs3]
    rw [Array.any_append]
    exact Bool.or_eq_true_iff.mpr (.inr (Array.any_eq_true.mpr ⟨i,hi,e⟩))
  have has4 (name : Name) (has : m.functions.any (·.name == name) = true) :
      pm4.functions.any (·.name == name) = true := same.symm ▸ has3 name has
  have col : collectRuntimeOps pm4.functions = pm4.runtimeOperations := by
    rw [same, fs3, r4]
    exact (collectRuntimeOps_of_probe_and_noRt _ _ _ _ sk bigNR).trans (probeCollect (op s))
  have noExternal (a : Fir.Wasm.Module) (imp : a.imports = a.runtimeOperations.mapIdx runtimeImport) :
      ∀ imp ∈ a.imports.toList, imp.declaration? = none := by
    intro v hv; rw [imp] at hv
    obtain ⟨i,hi,hv⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hv)
    rw [← hv]; simp [runtimeImport, Import.declaration?]
  have skip := plan2_step_noops_mid pm3 pm4 mem3 (noExternal _ i3) mem4 (noExternal _ im4) col
    (has4 _ h.alloc) (has4 _ h.recycles) (has4 _ h.oom) (has4 _ h.inc) (has4 _ h.dec)
    (hasBig _ (by decide +kernel)) (hasBig _ (by decide +kernel)) (hasBig _ (by decide +kernel))
  have fail := rejectLiteral pm4 s len r4 mem4 im4
    (by rw [same]; exact fun f hf => Nat.le_succ_of_le (fam3 f hf)) ex4 (has4 _ h.alloc)
  unfold plan2Batch
  simp only [rlApplySteps, start, st2, st3,
    skip.1, skip.2.1, st6, skip.2.2.1, skip.2.2.2.1, skip.2.2.2.2.1, skip.2.2.2.2.2.1,
    skip.2.2.2.2.2.2.1, skip.2.2.2.2.2.2.2.1, skip.2.2.2.2.2.2.2.2.1,
    skip.2.2.2.2.2.2.2.2.2.1, skip.2.2.2.2.2.2.2.2.2.2.1, fail, Bind.bind, Except.bind]

private def probeStage (s : String) (extra : Array Function) : Fir.Wasm.Module :=
  { probeInput (op s) (installed s) with
    functions := skeletons (installed s) ++ #[probe (op s)] ++ extra
    exports := (installed s).exports ++ ResidentAllocator.helperNames
    globals := #[rprHeapStartGlobal] }

private def allocator := ResidentAllocator.functions 0
private def retain := allocator.push rrcIncOnceFn
private def decrement : Function :=
  (ResidentRelease.decrementOnceFunction #[] true).toOption.getD ResidentRelease.releaseHeaderFunction
private def helpers := retain ++ #[ResidentRelease.releaseHeaderFunction, decrement]

private theorem singleInstalled (s : String) : Single (op s) (installed s) :=
  ⟨rfl, rfl, rfl, by rfl'⟩

private theorem collected (s : String) (extra : Array Function)
    (nr : extra.toList.all (fun f => f.body.all noRuntimeOpBool) = true) :
    collectRuntimeOps (probeStage s extra).functions = #[op s] := by
  refine (collectRuntimeOps_of_probe_and_noRt (skeletons (installed s)) extra _ _
    (by simp [skeletons]) ?_).trans (probeCollect (op s))
  intro f hf x hx
  exact noRuntimeOp_of_bool x (List.all_eq_true.mp (List.all_eq_true.mp nr f hf) x hx)

private theorem addAllocator (s : String) :
    let m := probeInput (op s) (installed s)
    let p := probeStage s allocator
    rlApplyStep false .getObjTagNatAvailable m = .ok m ∧
    rlApplyStep false .readProjections m = .ok m ∧
    rlApplyStep false .allocator m = .ok p ∧
    rlApplyStep false .closureProjections p = .ok p ∧
    rlApplyStep false .closureMatches p = .ok p := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl'

private theorem unchanged (s : String) (extra : Array Function)
    (nr : extra.toList.all (fun f => f.body.all noRuntimeOpBool) = true) :
    let p := probeStage s extra
    rlApplyStep false .setters p = .ok p ∧ rlApplyStep false .tagSetters p = .ok p := by
  let p := probeStage s extra
  have noOps : p.runtimeOperations.filter ResidentMutation.isSetter = #[] ∧
      p.runtimeOperations.filter ResidentMutation.isTagSetter = #[] := by exact ⟨by rfl',by rfl'⟩
  have idle : rmutInternalizeBindings #[] p = .ok p := by
    let ns : Std.HashMap RuntimeOp Name := Std.HashMap.emptyWithCapacity 0
    have eq : p.functions.map (fun f => { f with body := f.body.map (rmutRewriteInstr ns) }) =
        p.functions := by
      exact Array.ext (by simp) fun i _ _ => by
        rw [Array.getElem_map]
        exact emptyCalls ns (by simp [ns]) _
    let funcs := p.functions.map fun f => { f with body := f.body.map (rmutRewriteInstr ns) }
    change Except.ok ({ p with
      imports := (collectRuntimeOps funcs).mapIdx runtimeImport ++ p.imports.filter (·.operation?.isNone)
      functions := funcs, runtimeOperations := collectRuntimeOps funcs } : Fir.Wasm.Module) = _
    have c : collectRuntimeOps p.functions = #[op s] := collected s extra nr
    unfold funcs
    rw [eq, c]
    rfl'

  have mem : (p.memory == some ResidentRuntime.residentMemory) = true := by rfl'
  constructor
  · change rlApplyStep false .setters p = _
    unfold rlApplyStep rlTransform ResidentMutation.internalizeSetters
    simp only [Bool.false_eq_true, ↓reduceIte, mem, noOps.1]
    simp only [Array.mapM_eq_mapM_toList, List.zipIdx_nil, List.mapM_nil,
      Bind.bind, Except.bind, Functor.map, Except.map, pure, Except.pure, idle, Except.mapError]
    rfl
  · change rlApplyStep false .tagSetters p = _
    unfold rlApplyStep rlTransform ResidentMutation.internalizeTagSetters
    simp only [Bool.false_eq_true, ↓reduceIte, mem, noOps.2]
    simp only [Array.mapM_eq_mapM_toList, List.zipIdx_nil, List.mapM_nil,
      Bind.bind, Except.bind, Functor.map, Except.map, pure, Except.pure, idle, Except.mapError]
    rfl

private theorem keepLiteral (s : String) :
    let p := probeStage s allocator
    rlApplyStep false .constructors p = .ok p ∧
    rlApplyStep false .immediateNaturals p = .ok p ∧
    rlApplyStep false .partialApplications p = .ok p := by
  intro p
  let ns : Std.HashMap RuntimeOp Name := Std.HashMap.emptyWithCapacity 0
  let rwMap := fun f : Function => { f with body := f.body.map (Instruction.mapCalls id ns.get?) }
  let closureMap : Std.HashMap RuntimeOp rcaRewriteBinding := Std.HashMap.emptyWithCapacity 0
  let rwClos := fun f : Function => { f with body := rcaRewriteInstrs closureMap f.body }
  have eq : p.functions.map rwMap = p.functions :=
    Array.ext (by simp) fun i _ _ => by
      rw [Array.getElem_map]
      exact emptyCalls ns (by simp [ns]) _
  have ce : p.functions.map rwClos = p.functions := by
    refine Array.ext (by simp) fun i _ _ => ?_
    rw [Array.getElem_map]
    dsimp only [rwClos]
    rw [rcaRewriteInstrs_id_of_none _ _ (by simp [closureMap])]
  let ops := updateRuntimeOps p.runtimeOperations #[] #[]
  have idle : ops = p.runtimeOperations := by
    unfold ops updateRuntimeOps
    rw [collectRuntimeOpsFrom_eq_of_noRuntimeOp _ _ (by simp)]
    rw [Array.filter_eq_self]
    intro o _
    simp
  let out := fun fns : Array Function => ({ p with
    functions := fns
    imports := ops.mapIdx runtimeImport ++ p.imports.filter (·.operation?.isNone)
    runtimeOperations := ops } : Fir.Wasm.Module)
  have noChange : out p.functions = p := by unfold out; rw [idle]; rfl'
  have mem : (p.memory == some ResidentRuntime.residentMemory) = true := by rfl'
  have alloc : p.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    change ((skeletons (installed s) ++ #[probe (op s)]) ++ allocator).any _ = _
    rw [Array.any_append]; exact Bool.or_eq_true_iff.mpr (.inr (by decide +kernel))
  refine ⟨?_,?_,?_⟩
  · have zero : p.runtimeOperations.filter ResidentConstructor.isConstructor = #[] := by rfl'
    unfold rlApplyStep rlTransform ResidentConstructor.internalizeConstructors
    simp only [alloc, mem, Bool.false_eq_true, ↓reduceIte, zero, Array.mapM_eq_mapM_toList,
      List.toList_toArray, List.zipIdx_nil, List.mapM_nil, Bind.bind, Except.bind, Functor.map,
      Except.map, pure, Except.pure, Array.foldlM_empty,
      Array.map_empty, Array.size_empty, Except.mapError]
    change Except.ok (ε := Source.CompileError) (out (p.functions.map rwMap)) = _
    rw [eq,noChange]
  · have zero : p.runtimeOperations.filter ResidentLiteral.isNaturalLiteral = #[] := by rfl'
    unfold rlApplyStep rlTransform ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching
    simp only [alloc, mem, Bool.false_eq_true, ↓reduceIte, zero, Array.mapM_eq_mapM_toList,
      List.toList_toArray, List.zipIdx_nil, List.mapM_nil, Bind.bind, Except.bind, Functor.map,
      Except.map, pure, Except.pure, Array.foldlM_empty,
      Array.map_empty, Array.size_empty, Except.mapError]
    change Except.ok (ε := Source.CompileError) (out (p.functions.map rwMap)) = _
    rw [eq,noChange]
  · have zero : p.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication = #[] := by rfl'
    unfold rlApplyStep rlTransform ResidentClosureAllocation.internalizePartialApplications
    simp only [alloc, mem, Bool.false_eq_true, ↓reduceIte, zero]
    have keys : rcaCollectHelperKeys #[] = #[] := rfl
    have emptyIdx {α β ε : Type} (f : Nat → α → Except ε β) :
        Array.mapIdxM f #[] = .ok #[] := by rfl'
    simp only [keys, emptyIdx, Array.foldlM_empty, Array.map_empty, Array.size_empty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError, Array.append_empty]
    change Except.ok (ε := Source.CompileError) (out (p.functions.map rwClos)) = _
    rw [ce,noChange]

private theorem allocatorClosed : allocator.toList.all (fun f => f.body.all noRuntimeOpBool) = true :=
  by decide +kernel
private theorem retainClosed : retain.toList.all (fun f => f.body.all noRuntimeOpBool) = true :=
  by decide +kernel
private theorem helpersClosed : helpers.toList.all (fun f => f.body.all noRuntimeOpBool) = true :=
  by decide +kernel

private theorem increments (s : String) :
    rlApplyStep false .increments (probeStage s allocator) = .ok (probeStage s retain) := by
  let p := probeStage s allocator
  let ns : Std.HashMap RuntimeOp Name := Std.HashMap.emptyWithCapacity 0
  let rwMap := fun f : Function => { f with body := f.body.map (rrcRewriteInstr ns) }
  let fs := (p.functions.push rrcIncOnceFn).map rwMap
  have eq : fs = (probeStage s retain).functions := by
    have same : fs = p.functions.push rrcIncOnceFn := by
      exact Array.ext (by simp [fs]) fun i _ _ => by
        unfold fs
        rw [Array.getElem_map]
        exact emptyCalls ns (by simp [ns]) _
    rw [same]
    simp [p, probeStage, retain]
  have fresh : (p.imports.any (·.declaration? == some ResidentReferenceCount.incrementOnceName) ||
      p.functions.any (·.name == ResidentReferenceCount.incrementOnceName) ||
      p.exports.contains ResidentReferenceCount.incrementOnceName) = false := by rfl'
  have zero : p.runtimeOperations.filter ResidentReferenceCount.isIncrement = #[] := by rfl'
  have mem : (p.memory == some ResidentRuntime.residentMemory) = true := by rfl'
  change rlApplyStep false .increments p = _
  unfold rlApplyStep rlTransform ResidentReferenceCount.internalizeIncrements
  simp only [mem, fresh, Bool.false_eq_true, ↓reduceIte, zero, Array.mapM_eq_mapM_toList,
    List.toList_toArray, List.zipIdx_nil, List.mapM_nil, Bind.bind, Except.bind, Functor.map,
    Except.map, pure, Except.pure, Array.size_empty, Except.mapError]
  change Except.ok (ε := Source.CompileError) ({ p with
    imports := (collectRuntimeOps fs).mapIdx runtimeImport ++ p.imports.filter (·.operation?.isNone)
    functions := fs, runtimeOperations := collectRuntimeOps fs } : Fir.Wasm.Module) = _
  rw [eq, collected s retain retainClosed]; rfl'

private theorem releases (s : String) :
    rlApplyStep false .releases (probeStage s retain) = .ok (probeStage s helpers) := by
  let p := probeStage s retain
  have spec : ResidentRelease.specializeCheckedDecrements p = p := by
    have F : p.functions.map ResidentRelease.specializeCheckedDecrementFunction = p.functions :=
      Array.ext (by simp) fun i _ _ => by simp [ResidentRelease.specializeCheckedDecrementFunction_eq]
    have ops : collectRuntimeOps p.functions = #[op s] := collected s retain retainClosed
    simp only [ResidentRelease.specializeCheckedDecrements, F, ops]
    rfl'
  have mem : (p.memory == some ResidentRuntime.residentMemory) = true := by rfl'
  have zero : p.runtimeOperations.filter ResidentRelease.isRelease = #[] := by rfl'
  have recycle : p.functions.any (·.name == ResidentAllocator.recycleName) = true := by rfl'
  have free : [ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].find?
      (rrelReserved p) = none := by rfl'
  have decr : ResidentRelease.decrementOnceFunction p.closureDescriptors true = .ok decrement := by rfl'
  have identity : p.functions.map (rrelRewriteFn []) = p.functions := by
    refine Array.ext (by simp) fun i _ _ => ?_
    rw [Array.getElem_map]
    unfold rrelRewriteFn
    have hMap : IsRuntimeCallMap (fun _ => none) (rrelRewriteInstr []) :=
      instruction_mapCalls_isRuntimeCallMap _
    rw [map_runtimeCallMap_id_of_lookup_none _ _ hMap _ (fun _ _ => rfl)]
  have done : p.functions ++ #[ResidentRelease.releaseHeaderFunction, decrement] =
      (probeStage s helpers).functions := by simp [p, probeStage, helpers, Array.append_assoc]
  change rlApplyStep false .releases p = _
  unfold rlApplyStep rlTransform ResidentRelease.internalizeReleases
  simp only [mem, Bool.false_eq_true, ↓reduceIte, spec, zero]
  have empty : p.runtimeOperations.filter (fun o => ResidentRelease.isRelease o && (#[] : Array RuntimeOp).contains o)
      = #[] := by rfl'
  simp only [empty, Array.foldl_empty, List.toList_toArray, List.zipIdx_nil, List.map_nil,
    free, recycle, decr, List.mapM_nil, pure, Except.pure, Bind.bind, Except.bind,
    identity, done, Array.append_empty, List.foldl_nil, collected s helpers helpersClosed, Except.mapError]
  rfl'


private theorem run (s : String) :
    rlApplySteps false first.toList (probeInput (op s) (installed s)) = .ok (probeStage s helpers) := by
  obtain ⟨a,b,c,d,e⟩ := addAllocator s
  obtain ⟨f,g,h⟩ := keepLiteral s
  have i := (unchanged s allocator allocatorClosed).1
  have j := increments s
  have k := releases s
  have l := (unchanged s helpers helpersClosed).2
  simp only [first, List.toList_toArray, rlApplySteps,
    a, b, c, d, e, f, g, h, i, j, k, l, Bind.bind, Except.bind, pure, Except.pure]

private def material (s : String) : Fir.Wasm.Module :=
  { installed s with
    functions := (installed s).functions ++ helpers
    exports := (installed s).exports ++ ResidentAllocator.helperNames
    globals := #[rprHeapStartGlobal] }

private theorem noChange (f : Function) :
    rlRewriteFunctionBatch (rlRewritePlanMk {} #[]) f = .ok f := by
  unfold rlRewriteFunctionBatch
  simp only [refineFunctionLocals_eq_self_of_no_refinement #[] f (by simp)]
  have idle : ResidentCallSite.reserveLocals #[] f = .ok f := by
    unfold ResidentCallSite.reserveLocals
    simp
    rfl
  rw [idle]
  rfl'

private theorem bindOK {α : Type} {x : Except Source.CompileError α}
    {k : α → Except Source.CompileError Fir.Wasm.Module} {z : Fir.Wasm.Module} (y : α)
    (hx : x = .ok y) (hk : k y = .ok z) : Except.bind x k = Except.ok z := by
  rw [hx]
  exact hk

private theorem firstPlan (s : String) :
    rlApplyPersistentPlan first (installed s) = .ok (material s) := by
  have H := singleInstalled s
  have one := run s
  unfold probeInput skeletons at one
  unfold rlApplyPersistentPlan
  simp only [show first.isEmpty = false from rfl, H.noProbe, Bool.false_eq_true, ↓reduceIte]
  rw [H.probe_eq, one]
  let fs := (probeStage s helpers).functions
  let sz := (skeletons (installed s)).size
  have prefixLe : sz + 1 ≤ fs.size := by simp [sz,fs,probeStage]
  have found : fs[sz]! = probe (op s) := by rfl'
  have noExt : (installed s).imports.filterMap (·.declaration?) = #[] := by rfl'
  unfold sz skeletons at prefixLe found
  unfold fs at prefixLe found
  simp only [Bind.bind, Except.bind, prefixLe, ↓reduceIte, noExt, Array.filter_empty, Array.map_empty,
    Array.append_empty]
  refine bindOK PUnit.unit ?_ ?_
  · rfl'
  rw [found]
  have atProbe : ((probe (op s)).name == rlRewriteProbeName &&
      (probe (op s)).body.length == ((installed s).runtimeOperations.map CallTarget.runtime).size) = true := by rfl'
  simp only [atProbe, ↓reduceIte]
  refine bindOK (∅ : Std.HashMap CallTarget (List Instruction)) ?_ ?_
  · have pairs : (((installed s).runtimeOperations.map CallTarget.runtime).zip
        (probe (op s)).body.toArray).zipIdx.toList =
        [((.runtime (op s), .block (rlRewriteProbeLabel 0) [.call (.runtime (op s))]), 0)] := by rfl'
    rw [← Array.forIn_toList, pairs]
    simp [List.forIn_cons, pure, Except.pure]
    rfl
  have sites : rlAvailableCallSiteRewrites first (installed s) = #[] :=
    (availableCallSiteRewrites_of_no_externals first _ noExt (by decide +kernel)).trans (by rfl')
  have valid : ResidentCallSite.validateRewrites #[] (installed s) = .ok () := by rfl'
  have map : (installed s).functions.mapM (rlRewriteFunctionBatch (rlRewritePlanMk {} #[])) =
      .ok (installed s).functions := by
    rw [Array.mapM_eq_mapM_toList]
    simp only [installed, List.toList_toArray, List.mapM_cons, List.mapM_nil, noChange,
      Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
  have ext : fs.extract (sz + 1) fs.size = helpers := by
    have sz' : sz + 1 = (skeletons (installed s) ++ #[probe (op s)]).size := by simp [sz]
    rw [sz']
    simp only [fs, probeStage, Array.size_append, Array.size_singleton]
    simp
  unfold sz skeletons fs at ext
  simp only [sites, valid, Except.mapError, map, ext, pure, Except.pure]
  rw [actual s helpers helpersClosed]
  rfl'

private theorem ready (s : String) : Ready s (material s) := by
  have names : (material s).functions.toList.map Function.name =
      ([`large, `main, ResidentPanicReport.appendName, ResidentPanicReport.resetName] ++
        helpers.toList.map Function.name) := by rfl'
  have all : (material s).functions.toList.all (fun f => decide (coreFamilyOfName f.name ≤ 14)) = true := by
    change ((material s).functions.toList.map Function.name).all
      (fun n => decide (coreFamilyOfName n ≤ 14)) = true
    rw [names]
    decide +kernel
  have ex : (material s).exports.toList.all (fun n => decide (coreFamilyOfName n ≤ 14)) = true := by
    change (#[`large, `main, ResidentPanicReport.resetName] ++ ResidentAllocator.helperNames).toList.all _ = true
    decide +kernel
  refine ⟨⟨rfl, rfl, rfl, by rfl'⟩,
    fun f hf => of_decide_eq_true (List.all_eq_true.mp all f hf),
    fun n hn => of_decide_eq_true (List.all_eq_true.mp ex n hn), ?_, ?_, ?_, ?_, ?_⟩ <;> rfl'

private theorem cache (s : String) : rlApplyStep false .cacheSets (material s) = .ok (material s) := by
  rfl'

/-- The actual encoder is never entered on this accepted two-entry module. -/
theorem compile_above (s : String)
    (len : Concrete.maxImmediatePayload < s.toUTF8.data.toList.length) :
    compileBinaryArtifact (program s) exports = .error (failure s.toUTF8.data.toList.length) := by
  have stuck := planFailure s (firstPlan s) (cache s) (secondPlan len (ready s))
  exact LiteralFailure.propagate (by decide +kernel) (lowered s).1 (prepared s)
    (install s).1 (install s).2 (routed s) (by rfl') (by rfl') rfl (specialized s)
    rfl (by rfl') stuck

theorem compile_overflow (s : String)
    (len : s.toUTF8.data.toList.length = Concrete.maxImmediatePayload + 1) :
    compileBinaryArtifact (program s) exports = .error (failure (Concrete.maxImmediatePayload + 1)) := by
  rw [compile_above s (by omega), len]

/-- The backend returns the same error before consulting the supplied export lookup. -/
theorem admitted_failure {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi)) :
    ∃ (m : Spec.Module) (entry : Name) (entries : Array Name),
      Accepted m entry ∧ (binaryBackend lookup).Supported m.program entries ∧ entry ∈ entries ∧
      (binaryBackend lookup).compile m.program entries =
        .error (failure (Concrete.maxImmediatePayload + 1)) := by
  obtain ⟨s,len⟩ := byte_lengths (Concrete.maxImmediatePayload + 1)
  obtain ⟨acc,sup⟩ := admission lookup s
  refine ⟨source s, `main, exports, acc, sup, by simp [exports], ?_⟩
  have failed : compileBinaryArtifact (source s).program exports = .error _ := compile_overflow s len
  simp only [binaryBackend, failed, Bind.bind, Except.bind]

end Fir.Compiler.LinkCoverageGeneral.StringLimit

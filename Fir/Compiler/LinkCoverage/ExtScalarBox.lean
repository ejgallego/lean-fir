import Fir.Compiler.LinkCoverage.ExtDispatch

/-!
# Scalar-box installation with an optional external equality test

The scalar step installs all of its runtime bindings and, when imported,
one additional fixed-width equality helper. The import filter and helper
list are related to the very same presence test.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.LinkCoverage Internal

namespace Early
open ResidentScalarBox (uint32DecEqName uint32DecEqSignature uint32DecEqFunction)

def BoxOrigin (suite : ExtFamilySuite) (ops : Array RuntimeOp) (f : Function) : Prop :=
  (∃ op ∈ ops.toList, rsbRuntimeName? op = some f.name ∧ rsbRuntimeFn op = .ok f ∧
    coreFamilyOfName f.name = 15) ∨ (f = uint32DecEqFunction ∧ suite.ownsHelper uint32DecEqName = false)

theorem box_zero : coreFamilyOfName uint32DecEqFunction.name = 0 := by decide +kernel

theorem box_signature : uint32DecEqFunction.signature = uint32DecEqSignature :=
  sig_eq_of_beq _ _ (by decide +kernel)

theorem box_checked (m : Fir.Wasm.Module) (mem : m.memory = some ResidentRuntime.residentMemory) :
    validateFunctionWithIndex m.checkIndex m uint32DecEqFunction = .ok () :=
  validateFunction_of_checkFnOk coreMemRefModule m uint32DecEqFunction
    (by decide +kernel) (by decide +kernel) (fun _ => by simp [mem])
    (fun i k h => False.elim (coreMemRefModule_no_globs i k h))
    (fun t s h => False.elim (coreMemRefModule_no_calls t s h)) (by decide +kernel)

theorem box_bounds : BoundsOrigin uint32DecEqFunction := by
  intro b hb he
  have off := not_any_boundsFunctions_of_ne (some ResidentPanicReport.appendBoundsName)
    uint32DecEqFunction.name (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at off
  exact False.elim (off b hb (beq_iff_eq.mpr he.symm))

variable {suite : ExtFamilySuite} {ops : Array RuntimeOp} {f : Function}

theorem BoxOrigin.limit (h : BoxOrigin suite ops f) : coreFamilyOfName f.name ≤ 15 := by
  rcases h with ⟨_, _, _, _, eq⟩ | ⟨rfl, _⟩
  · exact Nat.le_of_eq eq
  · rw [box_zero]; decide

theorem BoxOrigin.free (h : BoxOrigin suite ops f) : suite.ownsHelper f.name = false := by
  rcases h with ⟨_, _, _, _, eq⟩ | ⟨rfl, free⟩
  · rw [Bool.eq_false_iff]; intro own; rw [(suite.helperDisjoint own).1] at eq; cases eq
  · exact free

theorem BoxOrigin.calls (h : BoxOrigin suite ops f) :
    callsAllFirInstr.callsAllFirList f.body = true := by
  rcases h with ⟨op, _, _, fn, _⟩ | ⟨rfl, _⟩
  · exact sb_big_flt_callsAllFir.1 op f fn
  · decide +kernel

theorem BoxOrigin.rewrites (h : BoxOrigin suite ops f) (c : Nat) :
    rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f ∧
    (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs c f.body := by
  rcases h with ⟨op, _, _, fn, _⟩ | ⟨rfl, _⟩
  · obtain ⟨a,b,d,e,_⟩ := rbn_rewrites_id_scalarBox c op f fn
    exact ⟨a,b,d,e⟩
  have check : (match rcsRewriteFn rbnIntRewLit uint32DecEqFunction with
      | .ok g => g == uint32DecEqFunction | .error _ => false) = true := by decide +kernel
  have nr : uint32DecEqFunction.body.all noRuntimeOpBool = true := by decide +kernel
  refine ⟨?_, ?_, fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp nr x hx),
    noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)⟩
  · rw [rbnIntRew_eq_lit]
    cases eq : rcsRewriteFn rbnIntRewLit uint32DecEqFunction with
    | error _ => rw [eq] at check; cases check
    | ok g => rw [eq] at check; rw [beq_iff_eq.mp check]
  · rw [rbnRewriteFn_eq_lit]; exact beq_iff_eq.mp (by decide +kernel)


private def presentBox (m : Fir.Wasm.Module) : Bool :=
  m.imports.any (·.declaration? == some `UInt32.decEq)

private theorem presentBox_iff (m : Fir.Wasm.Module) (xs : Array Fir.Wasm.Import)
    (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ xs) :
    presentBox m = true ↔ ∃ i ∈ xs.toList, i.declaration? = some `UInt32.decEq := by
  rw [presentBox, ← Array.any_toList, imps, Array.toList_append, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, he⟩
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hi
      simp [runtimeImport, Import.declaration?] at he
    · exact ⟨i, hi, beq_iff_eq.mp he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, List.mem_append_right _ hi, beq_iff_eq.mpr he⟩

private theorem filter_box (m : Fir.Wasm.Module) (xs : Array Fir.Wasm.Import)
    (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ xs)
    (valid : ValidExtImps xs) :
    m.imports.filter (fun i => i.operation?.isNone &&
      !(presentBox m && i.declaration? == some `UInt32.decEq)) = afterBox xs := by
  apply Array.ext'
  rw [Array.toList_filter, imps, Array.toList_append, List.filter_append, afterBox, Array.toList_filter]
  have rt : (m.runtimeOperations.mapIdx runtimeImport).toList.filter (fun i => i.operation?.isNone &&
      !(presentBox m && i.declaration? == some `UInt32.decEq)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hi
    simp [runtimeImport, Import.operation?]
  rw [rt, List.nil_append]
  apply List.filter_congr
  intro i hi
  by_cases he : i.declaration? = some `UInt32.decEq
  · have hon := (presentBox_iff m xs imps).mpr ⟨i,hi,he⟩
    simp [hon, he]
  · simp [valid.allOpNone i hi, he, beq_eq_false_iff_ne.mpr he]

/-- Step 1 (`.scalarBoxesAvailable`) lifted to modules carrying safe external imports `extImps`.
Transfer the runtime bindings, then account for the optional external provider. -/
theorem install_box (suite : ExtFamilySuite)
    (m3 : Fir.Wasm.Module) (extImps : Array Fir.Wasm.Import)
    (hMem : m3.memory = some ResidentRuntime.residentMemory)
    (hImps : m3.imports = m3.runtimeOperations.mapIdx runtimeImport ++ extImps)
    (hExtValid : ValidExtImps extImps)
    (hExtOwned : ∀ imp ∈ extImps.toList, ∀ d, imp.declaration? = some d →
      suite.Routed d imp.signature)
    (hFnFree : ∀ f ∈ m3.functions.toList, suite.reserved f.name = false)
    (hExpFree : ∀ n ∈ m3.exports.toList, suite.reserved n = false)
    (hRtNd : m3.runtimeOperations.toList.Nodup)
    (hFamFns : ∀ fn ∈ m3.functions.toList, coreFamilyOfName fn.name ≤ 14)
    (hFamExps : ∀ e ∈ m3.exports.toList, coreFamilyOfName e ≤ 14) :
    let skeletons3 := m3.functions.map fun f => { f with body := [] }
    let extDecls := extImps.filterMap (·.declaration?)
    let pm0 : Fir.Wasm.Module := {
      m3 with functions := skeletons3.push (plan2ExtProbe m3.runtimeOperations extDecls (fun _ => none) (fun _ => none)) }
    ∃ (pm1 : Fir.Wasm.Module) (sbFns : Array Function),
      rlApplyStep false .scalarBoxesAvailable pm0 = .ok pm1 ∧
      pm1.functions = skeletons3 ++ #[plan2ExtProbe m3.runtimeOperations extDecls rsbRuntimeName? box] ++ sbFns ∧
      pm1.runtimeOperations = m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome) ∧
      pm1.imports = pm1.runtimeOperations.mapIdx runtimeImport ++ afterBox extImps ∧
      pm1.memory = some ResidentRuntime.residentMemory ∧
      pm1.globals = m3.globals ∧
      pm1.initializers = m3.initializers ∧
      pm1.closureDispatch = m3.closureDispatch ∧
      pm1.closureDescriptors = m3.closureDescriptors ∧
      pm1.dataSegments = m3.dataSegments ∧
      pm1.exports = sbFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) m3.exports ∧
      (∀ e ∈ m3.exports.toList, e ∈ pm1.exports.toList) ∧
      (∀ e ∈ pm1.exports.toList, coreFamilyOfName e ≤ 15) ∧
      (sbFns.map (·.name)).toList.Nodup ∧
      (∀ f ∈ sbFns.toList, BoxOrigin suite m3.runtimeOperations f) ∧
      (∀ imp ∈ extImps.toList, imp.declaration? = some `UInt32.decEq → uint32DecEqFunction ∈ sbFns.toList) ∧
      (∀ op ∈ m3.runtimeOperations.toList, ∀ nm, rsbRuntimeName? op = some nm →
        ∃ f ∈ sbFns.toList, f.name = nm ∧ f.signature = op.signature) := by
  intro skeletons3 extDecls pm0
  let m3Core : Fir.Wasm.Module := { m3 with imports := m3.runtimeOperations.mapIdx runtimeImport }
  obtain ⟨pm1C, sbFns, hS1C, hFns1C, hRt1C, _, _, _, _, _, _, _, hExpEq1C, hExpSub1C, hExp15_1C, hSbNd, hSbSpec, hSbHas⟩ :=
    plan2_step_scalarBox m3Core hMem rfl hRtNd hFamFns hFamExps
  have hImpNotFam15 : ∀ nm, coreFamilyOfName nm = 15 → m3.imports.any (·.declaration? == some nm) = false := by
    intro nm h15
    rw [Array.any_eq_false]; intro i hi hEq
    have hMemI : m3.imports[i] ∈ (m3.runtimeOperations.mapIdx runtimeImport ++ extImps).toList := by
      rw [← hImps]; exact Array.getElem_mem_toList hi
    rw [Array.toList_append, List.mem_append] at hMemI
    rcases hMemI with hRt | hExt
    · obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
      rw [← hAt] at hEq; simp [runtimeImport, Import.declaration?] at hEq
    · have hD : m3.imports[i].declaration? = some nm := beq_iff_eq.mp hEq
      have hZ := (hExtOwned _ hExt nm hD).safe.1; omega
  have hNoU32C : m3Core.imports.any (·.declaration? == some `UInt32.decEq) = false := by
    rw [Array.any_eq_false]; intro i hi
    simp [m3Core, runtimeImport, Import.declaration?]
  have hImpNotFam15C : ∀ nm, coreFamilyOfName nm = 15 → (m3.runtimeOperations.mapIdx runtimeImport).any (·.declaration? == some nm) = false := by
    intro nm _; rw [Array.any_eq_false]; intro i hi
    simp [runtimeImport, Import.declaration?]
  -- Unfold `hS1C` to extract `bindings` and transfer directly to `pm0`!
  unfold rlApplyStep rlTransform ResidentScalarBox.internalizeAvailable at hS1C
  replace hS1C := except_mapError_eq_ok hS1C
  unfold ResidentScalarBox.internalizeOperations at hS1C
  have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
  simp only [Bool.false_eq_true, ↓reduceIte, m3Core, hMem, hMemBeq, hNoU32C] at hS1C
  obtain ⟨bindings, hBsC, hS1C⟩ := except_bind_eq_ok hS1C
  have hBsA : (m3.runtimeOperations.filter (fun op => (rsbRuntimeName? op).isSome)).mapM (fun operation =>
      match rsbRuntimeName? operation with
      | some name =>
        if (m3.imports.any fun x => x.declaration? == some name) = true then do
          throw (ResidentScalarBox.LinkError.reservedDeclaration name)
          let __do_lift ← rsbRuntimeFn operation
          pure (rsbBindingMk operation name __do_lift)
        else do
          let __do_lift ← rsbRuntimeFn operation
          pure (rsbBindingMk operation name __do_lift)
      | _ => throw ResidentScalarBox.LinkError.unsupportedOperation) = .ok bindings := by
    rw [← hBsC]
    rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
    congr 1; apply list_mapM_congr_left
    intro op hop
    cases hNm : rsbRuntimeName? op with
    | none => rfl
    | some nm =>
        have h15 := (rsbRuntimeName?_facts op nm hNm).1
        simp only [hImpNotFam15 nm h15, hImpNotFam15C nm h15, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨fns1C, hInstC, hS1C⟩ := except_bind_eq_ok hS1C
  simp only [pure, Except.pure, Except.ok.injEq] at hS1C
  have hFns1CEq : fns1C = skeletons3 ++ #[{
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := m3.runtimeOperations.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm | none => .runtime p.1)] }] ++ sbFns := by
    have := congrArg Module.functions hS1C; exact this.trans hFns1C
  -- Record how each runtime operation is bound.
  have hBsInv : (∀ b ∈ bindings.toList, rsbRuntimeName? (rsbBOp b) = some (rsbBNm b)) ∧
      (∀ op ∈ (m3.runtimeOperations.filter (fun op => (rsbRuntimeName? op).isSome)).toList,
        ∃ b ∈ bindings.toList, rsbBOp b = op) := by
    have hMapInv : ∀ (xs : List RuntimeOp) (bs : List rsbBinding),
        xs.mapM (fun op => do
          let some name := rsbRuntimeName? op | throw ResidentScalarBox.LinkError.unsupportedOperation
          if (m3.runtimeOperations.mapIdx runtimeImport).any (·.declaration? == some name) then
            throw (ResidentScalarBox.LinkError.reservedDeclaration name)
          return rsbBindingMk op name (← rsbRuntimeFn op)) = .ok bs →
        (∀ b ∈ bs, rsbRuntimeName? (rsbBOp b) = some (rsbBNm b)) ∧
        (∀ op ∈ xs, ∃ b ∈ bs, rsbBOp b = op) := by
      intro xs; induction xs with
      | nil => intro bs h; simp [pure, Except.pure] at h; subst h; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
      | cons a tl ih =>
          intro bs h; rw [List.mapM_cons] at h
          obtain ⟨b0, hB0, hRest⟩ := except_bind_eq_ok h
          obtain ⟨bs', hTl, hEnd⟩ := except_bind_eq_ok hRest
          simp only [pure, Except.pure, Except.ok.injEq] at hEnd; subst hEnd
          cases hNm : rsbRuntimeName? a with
          | none => simp [hNm, throw, throwThe, MonadExceptOf.throw] at hB0
          | some nm =>
              simp only [hNm, hImpNotFam15C nm (rsbRuntimeName?_facts a nm hNm).1,
                Bool.false_eq_true, ↓reduceIte] at hB0
              obtain ⟨fn, hFn, hMk⟩ := except_bind_eq_ok hB0
              simp only [pure, Except.pure, Except.ok.injEq] at hMk; subst hMk
              obtain ⟨h1, h2⟩ := ih bs' hTl
              refine ⟨fun b hb => ?_, fun op hop => ?_⟩
              · rcases List.mem_cons.mp hb with rfl | hB'
                · exact hNm
                · exact h1 b hB'
              · rcases List.mem_cons.mp hop with rfl | hO'
                · exact ⟨_, List.mem_cons_self, rfl⟩
                · obtain ⟨b, hb, hEq⟩ := h2 op hO'; exact ⟨b, List.mem_cons_of_mem _ hb, hEq⟩
    exact hMapInv _ bindings.toList (array_mapM_eq_ok_toList hBsC)
  -- The bindings map every `op ∈ m3.runtimeOperations` identically on the probe!
  have hProbeRewEq : (plan2ExtProbe m3.runtimeOperations extDecls (fun _ => none) (fun _ => none)).body.map
      (rsbRewriteInstr bindings) =
      (plan2ExtProbe m3.runtimeOperations extDecls rsbRuntimeName? box).body := by
    have hBindFind : ∀ op ∈ m3.runtimeOperations.toList,
        (bindings.find? (fun b => rsbBOp b == op)).map rsbBNm = rsbRuntimeName? op := by
      intro op hop
      cases hF : bindings.find? (fun b => rsbBOp b == op) with
      | some b =>
          rw [← Array.find?_toList] at hF
          have hMem := List.mem_of_find?_eq_some hF
          have hEq : rsbBOp b = op := beq_iff_eq.mp (List.find?_some (p := fun b => rsbBOp b == op) hF)
          simp only [Option.map_some]; rw [← hEq, hBsInv.1 b hMem]
      | none =>
          rw [← Array.find?_toList, List.find?_eq_none] at hF
          cases hR : rsbRuntimeName? op with
          | none => rfl
          | some nm =>
              have hInFilt : op ∈ (m3.runtimeOperations.filter (fun op => (rsbRuntimeName? op).isSome)).toList := by
                rw [Array.toList_filter, List.mem_filter]; exact ⟨hop, by simp [hR]⟩
              obtain ⟨b, hb, hEq⟩ := hBsInv.2 op hInFilt
              exact absurd (beq_iff_eq.mpr hEq) (by simpa using hF b hb)
    simp only [plan2ExtProbe, List.map_map]
    apply List.map_congr_left
    intro ⟨tgt, idx⟩ hp
    have hIn : tgt ∈ m3.runtimeOperations.toList.map CallTarget.runtime ++ extDecls.toList.map CallTarget.declaration :=
      mem_fst_of_mem_zipIdx hp
    cases tgt with
    | declaration d =>
        by_cases he : d = `UInt32.decEq
        · subst d
          simp [rsbRewriteInstr, Instruction.mapCalls, ResidentScalarBox.externalDeclarations,
            plan2Block, box, resolvedBody, box_lookup]
        · simp [rsbRewriteInstr, Instruction.mapCalls, ResidentScalarBox.externalDeclarations,
            plan2Block, box, he]
    | runtime op =>
        have hOpIn : op ∈ m3.runtimeOperations.toList := by
          rw [List.mem_append] at hIn
          rcases hIn with hL | hR
          · obtain ⟨o, ho, hEq⟩ := List.mem_map.mp hL; cases hEq; exact ho
          · obtain ⟨d, _, hEq⟩ := List.mem_map.mp hR; cases hEq
        simp only [Function.comp_def, rsbRewriteInstr, Instruction.mapCalls, plan2Block, List.map_cons, List.map_nil]
        change Instruction.block (rlRewriteProbeLabel idx)
          [match (bindings.find? (fun b => rsbBOp b == op)).map rsbBNm with
           | some nm => .call (.declaration nm)
           | none => .call (.runtime op)] = _
        rw [hBindFind op hOpIn]
        cases rsbRuntimeName? op <;> rfl
  have hSkelRew : skeletons3.map (fun f => { f with body := f.body.map (rsbRewriteInstr bindings) }) = skeletons3 := by
    apply Array.ext (by simp); intro i _ _
    simp only [Array.getElem_map, skeletons3, List.map_nil]
  have hRewFnsA : pm0.functions.map (fun f => { f with body := f.body.map (rsbRewriteInstr bindings) }) =
      skeletons3.push (plan2ExtProbe m3.runtimeOperations extDecls rsbRuntimeName? box) := by
    simp only [pm0, Array.map_push, hSkelRew]
    congr 1
    simp only [plan2ExtProbe, plan2ProbeLocals_empty, box_empty] at hProbeRewEq ⊢
    rw [hProbeRewEq]
  -- Transfer `bindings.foldlM rsbInstallBinding` from `skeletons3.push probe1C` to `skeletons3.push probe1A`
  have hInstTransfer : ∀ (ls : List rsbBinding) (p1 p2 : Function) (acc : Array Function) (out : Array Function),
      p1.name = p2.name →
      (∀ b ∈ ls, p1.name ≠ rsbBNm b) →
      ls.foldlM rsbInstallBinding (skeletons3 ++ #[p1] ++ acc) = .ok out →
      ∃ tail, out = skeletons3 ++ #[p1] ++ tail ∧
        ls.foldlM rsbInstallBinding (skeletons3 ++ #[p2] ++ acc) = .ok (skeletons3 ++ #[p2] ++ tail) := by
    intro ls; induction ls with
    | nil => intro p1 p2 acc out _ _ h; simp [pure, Except.pure] at h; subst h; exact ⟨acc, rfl, rfl⟩
    | cons b tl ih =>
        intro p1 p2 acc out hPNm hNotP h; rw [List.foldlM_cons] at h ⊢
        have hFindEq : (skeletons3 ++ #[p1] ++ acc).find? (·.name == rsbBNm b) =
            (skeletons3 ++ #[p2] ++ acc).find? (·.name == rsbBNm b) := by
          have hNe1 : (p1.name == rsbBNm b) = false := beq_false_of_ne (hNotP b List.mem_cons_self)
          have hNe2 : (p2.name == rsbBNm b) = false := by rw [← hPNm]; exact hNe1
          simp only [← Array.find?_toList, Array.toList_append, List.find?_append,
            List.find?_cons, List.find?_nil, hNe1, hNe2]
        obtain ⟨mid1, hStep1, hTl1⟩ := except_bind_eq_ok h
        rcases b with ⟨op, nm, fn⟩
        unfold rsbInstallBinding at hStep1 ⊢
        dsimp only [rsbBNm] at hStep1 hFindEq ⊢
        rw [← hFindEq]
        cases hF1 : (skeletons3 ++ #[p1] ++ acc).find? (·.name == nm) with
        | some existing =>
            rw [hF1] at hStep1
            have hExEq : (existing == fn) = true := by
              cases hEq : (existing == fn) with
              | true => rfl
              | false => simp [hEq, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hStep1
            simp only [hExEq, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hStep1; subst hStep1
            simp only [hExEq, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
            exact ih p1 p2 acc out hPNm (fun x hx => hNotP x (List.mem_cons_of_mem _ hx)) hTl1
        | none =>
            rw [hF1] at hStep1
            simp only [pure, Except.pure, Except.ok.injEq] at hStep1; subst hStep1
            simp only [Bind.bind, Except.bind, pure, Except.pure]
            have hP1 : (skeletons3 ++ #[p1] ++ acc).push fn = skeletons3 ++ #[p1] ++ acc.push fn := by
              simp only [Array.push_eq_append, Array.append_assoc]
            have hP2 : (skeletons3 ++ #[p2] ++ acc).push fn = skeletons3 ++ #[p2] ++ acc.push fn := by
              simp only [Array.push_eq_append, Array.append_assoc]
            rw [hP1] at hTl1; rw [hP2]
            exact ih p1 p2 (acc.push fn) out hPNm (fun x hx => hNotP x (List.mem_cons_of_mem _ hx)) hTl1
  let probe1CRew : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := (m3.runtimeOperations.toList.zipIdx.map fun p => .block (rlRewriteProbeLabel p.2) [.call (.runtime p.1)]).map (rsbRewriteInstr bindings) }
  let probe1CTgt : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := m3.runtimeOperations.toList.zipIdx.map fun p =>
      .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
        | some nm => .declaration nm | none => .runtime p.1)] }
  have hPreC : ((skeletons3.push {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := m3.runtimeOperations.toList.zipIdx.map fun p => .block (rlRewriteProbeLabel p.2) [.call (.runtime p.1)] }).map
    fun f => { f with body := f.body.map (rsbRewriteInstr bindings) }) =
      skeletons3 ++ #[probe1CRew] ++ #[] := by
    rw [Array.map_push, hSkelRew, Array.push_eq_append, Array.append_empty]
  rw [hPreC, ← Array.foldlM_toList] at hInstC
  have hProbeNeB : ∀ b ∈ bindings.toList, probe1CRew.name ≠ rsbBNm b := by
    intro b hb hEq
    have h15 := (rsbRuntimeName?_facts _ _ (hBsInv.1 b hb)).1
    have h0 : coreFamilyOfName rlRewriteProbeName = 0 := by decide +kernel
    rw [← hEq] at h15; dsimp only [probe1CRew] at h15; omega
  obtain ⟨tail1, hOut1, hInstA⟩ := hInstTransfer bindings.toList probe1CRew
    (plan2ExtProbe m3.runtimeOperations extDecls rsbRuntimeName? box) #[] fns1C rfl hProbeNeB hInstC
  have hTail1Eq : tail1 = sbFns :=
    array_append_left_cancel (by simp only [Array.size_append]; rfl) (hOut1.symm.trans hFns1CEq)
  subst tail1
  let allFns := if presentBox m3 then sbFns.push uint32DecEqFunction else sbFns
  let allExports := if presentBox m3 then Fir.Wasm.addUnique pm1C.exports uint32DecEqName else pm1C.exports
  let front := skeletons3 ++ #[plan2ExtProbe m3.runtimeOperations extDecls rsbRuntimeName? box]
  have hAllSpec : ∀ f ∈ allFns.toList, BoxOrigin suite m3.runtimeOperations f := by
    intro f hf
    by_cases h : presentBox m3 = true
    · simp only [allFns, h, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hf
      rcases hf with old | rfl
      · exact Or.inl (hSbSpec f old)
      obtain ⟨i,hi,he⟩ := (presentBox_iff m3 extImps hImps).mp h
      exact .inr ⟨rfl, ((hExtOwned i hi _ he).scalar rfl).1⟩
    · simp only [allFns, h] at hf
      exact Or.inl (hSbSpec f hf)
  have hCol1A : collectRuntimeOps (front ++ allFns) =
      m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome) := by
    dsimp only [front, plan2ExtProbe]
    rw [collectRuntimeOps_of_anyProbe skeletons3 allFns _
      (fun f hf => by rw [Array.toList_map] at hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl)
      (fun f hf => ((hAllSpec f hf).rewrites 0).2.2.1)]
    exact collectRuntimeOps_plan2ExtProbe m3.runtimeOperations extDecls rsbRuntimeName? box hRtNd
  let pm1 : Fir.Wasm.Module := {
    pm0 with
    functions := front ++ allFns
    runtimeOperations := m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome)
    imports := (m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome)).mapIdx runtimeImport ++ afterBox extImps
    exports := allExports }
  have hExpEq : bindings.foldl (fun es b => Fir.Wasm.addUnique es (rsbBNameProj b)) m3.exports = pm1C.exports :=
    congrArg Module.exports hS1C
  have hInstA' : bindings.foldlM rsbInstallBinding
      (skeletons3.push (plan2ExtProbe m3.runtimeOperations extDecls rsbRuntimeName? box)) =
      .ok (front ++ sbFns) := by
    rw [← Array.foldlM_toList]
    have hP : skeletons3.push (plan2ExtProbe m3.runtimeOperations extDecls rsbRuntimeName? box) =
        front ++ #[] := by rw [Array.push_eq_append, Array.append_empty]
    rw [hP]; exact hInstA
  have hImpFree : m3.imports.any (·.declaration? == some uint32DecEqName) = false := by
    rw [hImps, ← Array.any_toList, Array.toList_append, List.any_eq_false]
    intro i hi he
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hi
      simp [runtimeImport, Import.declaration?] at he
    · exact (hExtOwned i hi _ (beq_iff_eq.mp he)).free rfl
  have hFnsFree : pm0.functions.any (·.name == uint32DecEqName) = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro f hf he
    simp only [pm0, skeletons3, Array.toList_push, Array.toList_map, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      exact (suite.unreserved (hFnFree g hg)).2 (beq_iff_eq.mp he)
    · cases he
  have hExpsFree : m3.exports.contains uint32DecEqName = false := by
    rw [Bool.eq_false_iff]
    intro he
    exact (suite.unreserved (hExpFree _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp he)))).2 rfl
  have hSize (h : presentBox m3 = true) :
      ((m3.imports.filter (·.declaration? == some `UInt32.decEq)).size == 1) = true ∧
      ((m3.imports.filter (·.declaration? == some `UInt32.decEq))[0]!.signature == uint32DecEqSignature) = true := by
    obtain ⟨i,hi,he⟩ := (presentBox_iff m3 extImps hImps).mp h
    rw [imp_filter_single_of_valid m3 extImps hImps hExtValid _ i hi he]
    refine ⟨rfl, ?_⟩
    change (i.signature == uint32DecEqSignature) = true
    rw [((hExtOwned i hi _ he).scalar rfl).2, signature_beq_refl]
  have hBoxPush : (if presentBox m3 then (front ++ sbFns).push uint32DecEqFunction
      else front ++ sbFns) = front ++ allFns := by
    unfold allFns; split <;> simp only [Array.push_eq_append, Array.append_assoc]
  have hRaw : ResidentScalarBox.internalizeAvailable pm0 false = .ok pm1 := by
    unfold ResidentScalarBox.internalizeAvailable ResidentScalarBox.internalizeOperations
    dsimp only
    dsimp only [pm0] at hFnsFree hRewFnsA
    have hKeep := filter_box m3 extImps hImps hExtValid
    unfold presentBox at hSize hKeep hBoxPush
    simp only [Bool.false_eq_true, ↓reduceIte, pm0, hMem, hMemBeq, hImpFree, hFnsFree, hExpsFree,
      Bool.or_self]
    by_cases h : m3.imports.any (·.declaration? == some `UInt32.decEq) = true
    all_goals
      first
      | simp only [ite_eq_left h, (hSize h).1, (hSize h).2, ↓reduceIte] at hBoxPush ⊢
      | simp only [ite_eq_right h] at hBoxPush ⊢
    all_goals
      refine (congrArg (· >>= _) hBsA).trans ?_
      dsimp only [Bind.bind, Except.bind]
      rw [hRewFnsA, hInstA']
      simp only [pure, Except.pure, Except.ok.injEq]
      dsimp only [pm1, pm0]; rw [hBoxPush, hCol1A, hKeep, hExpEq, ← hMem]
      simp [allExports, presentBox, h]
  have hStep1A : rlApplyStep false .scalarBoxesAvailable pm0 = .ok pm1 := by
    unfold rlApplyStep rlTransform; dsimp only; rw [hRaw]; rfl
  refine ⟨pm1, allFns, hStep1A, rfl, rfl, rfl, hMem, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hAllSpec, ?_, ?_⟩
  · dsimp only [pm1, allExports, allFns]; split
    · rw [Array.foldl_push, ← hExpEq1C]; rfl
    · exact hExpEq1C
  · intro n hn
    dsimp only [pm1, allExports]; split
    · exact (addUnique_mem_iff _ _ _).mpr (.inl (hExpSub1C n hn))
    · exact hExpSub1C n hn
  · intro n hn
    dsimp only [pm1, allExports] at hn
    split at hn
    · rcases (addUnique_mem_iff _ _ _).mp hn with h | rfl
      · exact hExp15_1C n h
      · exact Nat.le_trans (Nat.le_of_eq box_zero) (by decide)
    · exact hExp15_1C n hn
  · unfold allFns; split
    · rw [Array.map_push, Array.toList_push, List.nodup_append]
      refine ⟨hSbNd, by simp, ?_⟩
      intro n hn y he eqy
      subst y
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hn)
      obtain ⟨_,_,_,_,eq⟩ := hSbSpec f hf
      rw [List.mem_singleton.mp he, box_zero] at eq
      cases eq
    · exact hSbNd
  · intro i hi he
    simp [allFns, (presentBox_iff m3 extImps hImps).mpr ⟨i,hi,he⟩]
  · intro op hop nm he
    obtain ⟨f,hf,hn,hs⟩ := hSbHas op hop nm he
    refine ⟨f, ?_, hn, hs⟩
    unfold allFns; split <;> simp [hf]

end Early
end Fir.Compiler.LinkCoverageGeneral

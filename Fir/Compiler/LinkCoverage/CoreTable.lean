import Fir.Compiler.LinkCoverage.CoreCode

/-!
# The runtime operation table of an accepted, supported program
-/

namespace Fir.Compiler.LinkCoverageGeneral.CoreCoverage
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

open Lean Elab Command in
local elab "table_priv " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

table_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.collectRuntimeOps_spec as collected
table_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.collectClosureDispatch_spec as dispatchSpec
table_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.collectClosureDescriptors_spec as descriptorSpec

variable {m : Spec.Module} {entry : Name} {raw : Fir.Wasm.Module}

theorem functions_validated (accepted : Accepted m entry) (supported : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    ∀ f ∈ raw.functions, InstrsOps (Traced m.program) f.body := by
  obtain ⟨_,_,rows,_,_,_,eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
  intro fn mem
  rw [eq] at mem
  simp only [loweredModule, Array.mem_append] at mem
  rcases mem with old | added
  · obtain ⟨d,hd,compiled⟩ := Coverage.filterMapM_source_of_mem rows old
    have sup : supportedDecl m.program d = true := by
      exact Array.all_eq_true'.mp supported.1 d hd
    cases value : d.value with
    | extern _ =>
      unfold lowerDeclWithClosureCandidates at compiled
      rw [value] at compiled
      cases compiled
    | code c =>
      obtain ⟨globals,params,domain,body,bound,agree,ok⟩ := declaration value sup compiled
      let ctx := Fir.Wasm.Context.mk m.program globals [] (cachedDeclarationNames m.program) none
      have sites : Sites m.program globals c := by
        intro l mem
        exact ⟨d,hd,domain,by simpa only [declLets, value] using mem⟩
      exact code c ctx (fun _ mt => mt) sites (typed_of_accepted accepted hd value)
        bound agree body (finishCompileResult_eq_ok_iff.mp ok)
  · obtain ⟨n,rfl⟩ := mem_applyFunctions added
    exact applyBody m.program _

theorem functions (accepted : Accepted m entry) (supported : WasmSupported m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    ∀ f ∈ raw.functions, InstrsOps (Traced m.program) f.body :=
  functions_validated accepted (validated_of_supported supported) low

theorem traced_validated (accepted : Accepted m entry) (supported : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    ∀ op ∈ raw.runtimeOperations, Traced m.program op := by
  obtain ⟨declared, _, _, _, _, _, eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
  have hCol := (collected _ (functions_validated accepted supported low)).1
  intro op hOp
  rw [eq] at hOp
  change op ∈ Fir.Wasm.addDeclaredCacheOps (cachedDeclarationNames m.program) declared
    (collectRuntimeOps (declared ++ applyFunctions m.program m.program.decls declared)) at hOp
  rcases mem_addDeclaredCacheOps_iff.mp hOp with hOld | ⟨name, _, _, kind, _, _, _, rfl⟩
  · have hFns : raw.functions = declared ++ applyFunctions m.program m.program.decls declared := by
      rw [eq]; rfl
    exact hCol op (hFns ▸ hOld)
  · exact ⟨trivial, fun _ _ => trivial⟩

theorem traced (accepted : Accepted m entry) (supported : WasmSupported m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    ∀ op ∈ raw.runtimeOperations, Traced m.program op :=
  traced_validated accepted (validated_of_supported supported) low

/-- All source-specific builder checks and all declaration provenance facts,
before any restriction on the lengths of literals or tables. -/
theorem operations_validated (accepted : Accepted m entry) (supported : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    ∀ op ∈ raw.runtimeOperations, Origin m.program op ∧ (Fits op → CoreLinkableRuntimeOp op) := by
  have valid := validateModule_ok_of_validated supported (Coverage.accepted_program_names_unique accepted) low
  have parts := (moduleShapeFacts_iff _).mp (ecValidateModuleParts valid).1
  intro op mem
  have abi := (validateOperations_iff _ _).mp parts.rtOpsValid op (Array.mem_toList_iff.mpr mem)
  have cond := (traced_validated accepted supported low op mem).checked
  exact ⟨cond.1,cond.2 abi.1⟩

theorem operations (accepted : Accepted m entry) (supported : WasmSupported m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    ∀ op ∈ raw.runtimeOperations, Origin m.program op ∧ (Fits op → CoreLinkableRuntimeOp op) :=
  operations_validated accepted (validated_of_supported supported) low

private def table {α : Type} [BEq α] (pick : RuntimeOp → Option α) (ops : Array RuntimeOp) : Array α :=
  ops.foldl (init := #[]) fun acc op =>
      match pick op with
      | none => acc
      | some x => if acc.contains x then acc else acc.push x

private theorem dispatchEq (ops : Array RuntimeOp) :
    collectClosureDispatch ops = table RuntimeOp.closureTarget? ops := by
  unfold collectClosureDispatch table
  congr 1
  funext acc op
  cases op.closureTarget? <;> rfl

private theorem descriptorEq (ops : Array RuntimeOp) :
    collectClosureDescriptors ops = table RuntimeOp.closureDescriptor? ops := by
  unfold collectClosureDescriptors table
  congr 1
  funext acc op
  cases op.closureDescriptor? <;> rfl

private theorem gather {α : Type} [BEq α] (pick : RuntimeOp → Option α) (ops : Array RuntimeOp) :
    let out := table pick ops
    out.size ≤ ops.size ∧ ∀ x ∈ out, ∃ op ∈ ops, pick op = some x := by
  have go : ∀ (xs : List RuntimeOp) (start : Array α),
      let out := xs.foldl (fun acc op =>
        match pick op with
        | none => acc
        | some x => if acc.contains x then acc else acc.push x) start
      out.size ≤ start.size + xs.length ∧
        ∀ x ∈ out, x ∈ start ∨ ∃ op ∈ xs, pick op = some x := by
    intro xs
    induction xs with
    | nil => simp
    | cons op xs ih =>
      intro start
      let next := match pick op with
        | none => start
        | some x => if start.contains x then start else start.push x
      have step : next.size ≤ start.size + 1 ∧ ∀ x ∈ next, x ∈ start ∨ pick op = some x := by
        unfold next
        cases pick op with
        | none => simp
        | some x =>
          dsimp only
          split
          · exact ⟨by omega, fun _ m => .inl m⟩
          · refine ⟨by simp, fun y hy => ?_⟩
            rcases Array.mem_push.mp hy with m | rfl
            · exact Or.inl m
            · exact Or.inr rfl
      obtain ⟨sz,mem⟩ := ih next
      dsimp only [List.foldl_cons, List.length_cons]
      refine ⟨Nat.le_trans sz (by have := step.1; omega),?_⟩
      intro x hx
      rcases mem x hx with left | ⟨o,h,e⟩
      · rcases step.2 x left with l | r
        · exact .inl l
        · exact .inr ⟨op,List.mem_cons_self,r⟩
      · exact .inr ⟨o,List.mem_cons_of_mem _ h,e⟩
  simpa [table, Array.foldl_toList] using go ops.toList #[]

private theorem tables {p : ImpureProgram} (low : Fir.Wasm.lower p = .ok raw) :
    raw.closureDispatch = collectClosureDispatch raw.runtimeOperations ∧
    raw.closureDescriptors = collectClosureDescriptors raw.runtimeOperations := by
  obtain ⟨_,_,_,_,_,_,eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
  rw [eq]; exact ⟨rfl,rfl⟩

theorem dispatchSubset (accepted : Accepted m entry) (supported : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    raw.closureDispatch.toList ⊆ m.program.decls.toList.map (·.name) := by
  rw [(tables low).1, dispatchEq]
  intro name mem
  obtain ⟨op,mo,eq⟩ :=
    (gather RuntimeOp.closureTarget? raw.runtimeOperations).2 name (Array.mem_toList_iff.mp mem)
  have orig := (operations_validated accepted supported low op mo).1
  cases op <;> simp only [RuntimeOp.closureTarget?] at eq <;> cases eq
  all_goals
    obtain ⟨d,hd,hn,_⟩ := orig
    exact List.mem_map.mpr ⟨d,Array.mem_toList_iff.mpr hd,hn⟩

theorem dispatchSize (accepted : Accepted m entry) (supported : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    raw.closureDispatch.size ≤ m.program.decls.size := by
  have uniq : raw.closureDispatch.toList.Nodup := by
    rw [(tables low).1]
    exact (dispatchSpec _).1
  simpa using uniq.length_le_of_subset (dispatchSubset accepted supported low)

theorem tableSizes {p : ImpureProgram} (low : Fir.Wasm.lower p = .ok raw) :
    raw.closureDispatch.size ≤ raw.runtimeOperations.size ∧
    raw.closureDescriptors.size ≤ raw.runtimeOperations.size := by
  rw [(tables low).1,(tables low).2,dispatchEq,descriptorEq]
  exact ⟨(gather RuntimeOp.closureTarget? _).1,(gather RuntimeOp.closureDescriptor? _).1⟩

theorem descriptorSources (accepted : Accepted m entry) (supported : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    raw.closureDescriptors.toList.Nodup ∧
      ∀ fields ∈ raw.closureDescriptors, Prefix m.program fields ∨ Direct m.program fields := by
  rw [(tables low).2]
  refine ⟨(descriptorSpec _).1, ?_⟩
  rw [descriptorEq]
  intro fields mem
  obtain ⟨op,mo,eq⟩ := (gather RuntimeOp.closureDescriptor? raw.runtimeOperations).2 fields mem
  have src := traced_validated accepted supported low op mo
  cases op <;> simp only [RuntimeOp.closureDescriptor?] at eq <;> cases eq
  exact src.1

theorem descriptorHit {p : ImpureProgram} (low : Fir.Wasm.lower p = .ok raw)
    {fields : Array AbiKind} (mem : fields ∈ raw.closureDescriptors) :
    ∃ op ∈ raw.runtimeOperations, op.closureDescriptor? = some fields := by
  rw [(tables low).2, descriptorEq] at mem
  exact (gather RuntimeOp.closureDescriptor? raw.runtimeOperations).2 fields mem

theorem descriptorSizes {p : ImpureProgram} (low : Fir.Wasm.lower p = .ok raw)
    (fit : ∀ op ∈ raw.runtimeOperations, Fits op) :
    ∀ d ∈ raw.closureDescriptors, d.size < UInt32.size := by
  rw [(tables low).2, descriptorEq]
  intro fields mem
  obtain ⟨op,mo,eq⟩ := (gather RuntimeOp.closureDescriptor? raw.runtimeOperations).2 fields mem
  have ok := fit op mo
  cases op <;> simp only [RuntimeOp.closureDescriptor?] at eq <;> cases eq
  exact ok.2.lt

/-- The outstanding numerical limits of the core builders on a lowered module. -/
structure Widths (raw : Fir.Wasm.Module) : Prop where
  ops : ∀ op ∈ raw.runtimeOperations, Fits op
  dispatch : raw.closureDispatch.size < UInt32.size
  descriptors : raw.closureDescriptors.size < UInt32.size

theorem core_validated (accepted : Accepted m entry) (supported : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) (fit : Widths raw) : CoreLinkableModule raw :=
  ⟨fun op mem => (operations_validated accepted supported low op mem).2 (fit.ops op mem),
    fit.dispatch, fit.descriptors, descriptorSizes low fit.ops⟩

theorem core (accepted : Accepted m entry) (supported : WasmSupported m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) (fit : Widths raw) : CoreLinkableModule raw :=
  core_validated accepted (validated_of_supported supported) low fit

private theorem stringNecessary {s : String} {k : AbiKind}
    (h : CoreLinkableRuntimeOp (.literal (.str s) k)) : StringFits s := by
  have good : (k == .object || k == .tobject) = true := h.1
  have abi : (RuntimeOp.literal (.str s) k).abiWellFormed = true := good
  have ok := h.2
  unfold StringFits
  by_cases fit : s.toUTF8.data.toList.length ≤ Concrete.maxImmediatePayload
  · exact fit
  unfold ResidentLiteral.literalFunction rlitStringFn rlitCheckedByteCount at ok
  simp only [abi, good, fit, ↓reduceIte] at ok
  cases ok

private theorem naturalNecessary {n : Nat} {k : AbiKind}
    (h : CoreLinkableRuntimeOp (.literal (.nat n) k)) : NaturalFits n := by
  by_cases small : n ≤ Concrete.maxImmediatePayload
  · exact .inl small
  have good : ResidentLiteral.isNaturalLiteral (.literal (.nat n) k) = true := h.1
  have abi : (RuntimeOp.literal (.nat n) k).abiWellFormed = true := by
    have heap := good
    simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural,
      ResidentLiteral.isBigNatural, small] at heap
    rcases heap with ⟨_,rfl | rfl⟩ <;> rfl
  have ok := h.2
  unfold ResidentLiteral.literalFunction rlitNaturalFn rlitCheckedWord at ok
  by_cases count : (Concrete.naturalLimbs n).length < UInt32.size
  · by_cases fit : Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes *
        (Concrete.naturalLimbs n).length) < UInt32.size
    · apply Or.inr
      change ((32 + 8 * (Concrete.naturalLimbs n).length + 7) / 8) * 8 < 4294967296 at fit
      change (Concrete.naturalLimbs n).length < 536870908
      omega
    · simp only [abi, good, small, count, fit, ↓reduceIte] at ok
      cases ok
  · simp only [abi, good, small, count, ↓reduceIte] at ok
    cases ok

/-- None of the numerical premises adds a restriction to core linkability. -/
theorem fits_of_core {op : RuntimeOp} (h : CoreLinkableRuntimeOp op) : Fits op := by
  cases op with
  | literal value k =>
    cases value with
    | nat n => exact naturalNecessary h
    | str s => exact stringNecessary h
    | _ => exact True.intro
  | partialApply _ _ _ _ _ => exact ⟨h.2.1,h.2.2.2⟩
  | closureMatches _ _ _ => exact h.1
  | closureProj _ _ _ i _ =>
    have off : 32 + 8 * i < UInt32.size := h.2
    change ((32 + 8 * i + 7) / 8) * 8 < UInt32.size
    omega
  | _ => exact True.intro

theorem widths_of_core (h : CoreLinkableModule raw) : Widths raw :=
  ⟨fun _ mem => fits_of_core (h.1 _ mem),h.2.1,h.2.2.1⟩

theorem core_iff_widths_validated (accepted : Accepted m entry) (supported : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) : CoreLinkableModule raw ↔ Widths raw :=
  ⟨widths_of_core, core_validated accepted supported low⟩

theorem core_iff_widths (accepted : Accepted m entry) (supported : WasmSupported m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) : CoreLinkableModule raw ↔ Widths raw :=
  core_iff_widths_validated accepted (validated_of_supported supported) low

/-- For suitably small declaration signatures, every generated closure row is
within range. This need only hold for targets that occur in the dispatch table. -/
theorem widths_of_targets (acc : Accepted m entry) (sup : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw)
    (str : ∀ s k, RuntimeOp.literal (.str s) k ∈ raw.runtimeOperations → StringFits s)
    (nat : ∀ n k, RuntimeOp.literal (.nat n) k ∈ raw.runtimeOperations → NaturalFits n)
    (targets : ∀ d ∈ m.program.decls, d.name ∈ raw.closureDispatch →
      CapturesFit (d.params.size - 1))
    (dispatch : raw.closureDispatch.size < UInt32.size)
    (descriptors : raw.closureDescriptors.size < UInt32.size) : Widths raw := by
  refine ⟨?_, dispatch, descriptors⟩
  have valid := validateModule_ok_of_validated sup (Coverage.accepted_program_names_unique acc) low
  have parts := (moduleShapeFacts_iff _).mp (ecValidateModuleParts valid).1
  intro op mem
  have abi := ((validateOperations_iff _ _).mp parts.rtOpsValid op (Array.mem_toList_iff.mpr mem)).1
  have origin := (operations_validated acc sup low op mem).1
  have target {name : Name} {a : Nat} (src : Target m.program name a)
      (e : op.closureTarget? = some name) : CapturesFit (a - 1) ∧ a < UInt32.size := by
    obtain ⟨d,hd,rfl,rfl⟩ := src
    have used : d.name ∈ raw.closureDispatch := by
      rw [(tables low).1]
      exact (dispatchSpec _).2 op mem _ e
    have cap := targets d hd used
    refine ⟨cap,?_⟩
    change ((32 + 8 * (d.params.size - 1) + 7) / 8) * 8 < 4294967296 at cap
    change _ < 4294967296
    omega
  cases op with
  | literal value k =>
    cases value with
    | nat n => exact nat n k mem
    | str s => exact str s k mem
    | _ => exact True.intro
  | closureMatches name a fixed =>
    exact (target (name := name) (a := a) origin rfl).2
  | closureProj name a fixed index k =>
    simp only [RuntimeOp.abiWellFormed, Bool.and_eq_true, decide_eq_true_eq] at abi
    exact (target (name := name) (a := a) origin rfl).1.mono (by omega)
  | partialApply name a fixed fields k =>
    simp only [RuntimeOp.abiWellFormed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at abi
    have got := target (name := name) (a := a) origin rfl
    exact ⟨got.2,got.1.mono (by omega)⟩
  | _ => exact True.intro

end Fir.Compiler.LinkCoverageGeneral.CoreCoverage

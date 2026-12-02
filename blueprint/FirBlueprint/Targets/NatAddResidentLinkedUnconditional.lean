import FirBlueprint.Targets.NatAddResidentLinked
import FirTalos.ConcreteRuntimeAlignment

/-! Kernel-checked resident linking and execution for the captured binary Nat.add. -/

set_option autoImplicit false
set_option pp.maxSteps 300

open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Concrete (Host)

private noncomputable def symbolicNatAdd (returnKind : AbiKind) : Fir.Wasm.Module := {
  imports := #[{
    key := .external ``Nat.add
    moduleName := "lean.extern"
    itemName := (``Nat.add).toString
    signature := { params := #[.tobject, .tobject], results := #[.tobject] }
    externalTypes? := some {
      params := #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject]
      result := LCNF.ImpureType.tobject } }]
  functions := #[{
    name := natAddDeclaration.name
    params := #[(natAddLeftParameter.fvarId, .tobject), (natAddRightParameter.fvarId, .tobject)]
    results := #[returnKind]
    locals := #[(natAddCall.fvarId, .tobject)]
    body := natAddSymbolicBody }]
  exports := #[natAddDeclaration.name]
  initializers := #[]
  runtimeOperations := #[] }

private theorem lower_symbolicNatAdd :
    ∃ returnKind, AbiKind.tobject.leanCompatible returnKind = true ∧
      lowerSupported natAddProgram = .ok (symbolicNatAdd returnKind) := by
  obtain ⟨source, lowered⟩ := natAddSupportedLowering.2
  obtain ⟨function, imp, functions, name, body, imported, imports, _, operations, exports⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  obtain ⟨fn, returnKind, functions', params, locals, results, compatible⟩ :=
    natAddValidatorLocalRowsOfCanonicalAbi lowered abiKind?_tobject
  have same : fn = function := by
    simpa using congrArg Array.toList (functions'.symm.trans functions)
  subst fn
  obtain ⟨dispatch, descriptors, initializers, globals, memory, segments⟩ :=
    natAddLoweringMetadataOfLowerSupported lowered
  have impEq := Except.ok.inj
    (imported.symm.trans (natAddExternalImportOfCanonicalAbi abiKind?_tobject))
  refine ⟨returnKind, compatible, ?_⟩
  rw [lowered]
  congr 1
  cases source
  cases function
  simp_all [symbolicNatAdd, natAddCacheEmpty]

private theorem validated_symbolicNatAdd :
    ∃ returnKind, AbiKind.tobject.leanCompatible returnKind = true ∧
      lowerSupported natAddProgram = .ok (symbolicNatAdd returnKind) ∧
      validateModule (symbolicNatAdd returnKind) = .ok () := by
  obtain ⟨returnKind, compatible, lowered⟩ := lower_symbolicNatAdd
  exact ⟨returnKind, compatible, lowered,
    (natAddValidateModuleIffCacheEmptyOfCanonicalAbi lowered abiKind?_tobject).2 natAddCacheEmpty⟩

open private Name.needsNoEscape Name.toStringWithSep.maybeEscape from Init.Data.ToString.Name

private def plainNamePart (s : String) : Bool :=
  decide (0 < s.utf8ByteSize) && isIdFirst s.front && (s.toRawSubstring.drop 1).all isIdRest

private def plainName : Name → Bool
  | .anonymous => true
  | .str parent part => plainName parent && plainNamePart part
  | .num parent _ => plainName parent

private theorem maybeEscape_eq_of_plainPart (s : String) (escape : Bool)
    (plain : plainNamePart s = true) :
    Name.toStringWithSep.maybeEscape escape s false = s := by
  cases escape with
  | false => rfl
  | true =>
    obtain ⟨initial, rest⟩ := Bool.and_eq_true_iff.mp plain
    obtain ⟨size, first⟩ := Bool.and_eq_true_iff.mp initial
    have nonempty : 0 < s.utf8ByteSize := of_decide_eq_true size
    change isIdFirst (s.front?.getD 'A') = true at first
    simp [Name.toStringWithSep.maybeEscape, Name.escapePart, nonempty,
      Name.needsNoEscape, first, rest]

private theorem toStringWithSep_eq_of_plainName (name : Name) (escape : Bool)
    (plain : plainName name = true) :
    Name.toStringWithSep "." escape name (fun _ => false) =
      Name.toStringWithSep "." false name (fun _ => false) := by
  induction name with
  | anonymous => rfl
  | str parent part ih =>
    obtain ⟨parentPlain, partPlain⟩ := Bool.and_eq_true_iff.mp plain
    have noEscape := maybeEscape_eq_of_plainPart part escape partPlain
    have noEscapeOff := maybeEscape_eq_of_plainPart part false partPlain
    cases parent <;> simp only [Name.toStringWithSep, Bool.and_false,
      Bool.false_eq_true, ite_false, noEscape, noEscapeOff, ih parentPlain]
  | num parent index ih =>
    cases parent <;> simp [Name.toStringWithSep, ih plain]

@[local cbv_eval] private theorem toString_eval (name : Name) (escape : Bool) :
    name.toString escape =
      if plainName name then Name.toStringWithSep "." false name (fun _ => false)
      else Name.toStringWithToken name escape (fun _ => false) := by
  split
  · exact toStringWithSep_eq_of_plainName _ _ ‹_›
  · rfl

-- Expose each step of the string searcher while preserving index proofs.
local macro "normalizeNumericSpelling" : tactic =>
  `(tactic|
    (rw [String.replace, String.Slice.replace, ← Std.Iter.foldl_toList,
        String.Slice.Pattern.Model.ForwardStringSearcher.toSearcher_eq]
     simp (disch := decide) only [String.Slice.Pattern.ToForwardSearcher.toSearcher,
       String.Slice.Pattern.ForwardSliceSearcher.iter, dite_eq_left, dite_eq_right]
     repeat' (
       rw [Std.Iter.toList_eq_match_step]
       simp (disch := decide) only [Std.Iter.step_eq, Std.Iter.toIterM,
         Id.run_pure, Std.Shrink.inflate_deflate, Std.IterM.Step.toPure_yield,
         Std.IterM.Step.toPure_done, Std.PlausibleIterStep.yield, Std.PlausibleIterStep.done,
         Std.IterM.toIter_mk, String.Slice.posGT_eq_next, String.Slice.pos!_eq_pos,
         dite_eq_left, dite_eq_right, ite_eq_left, ite_eq_right, List.foldl_cons, List.foldl_nil]
       try (conv in (String.Slice.Pos.offset (String.Slice.Pos.next _ _)) => cbv))
     all_goals first | rfl | cbv))

@[local cbv_eval] private theorem spellingIntofNat :
    "Int.ofNat".replace "." "_" = "Int_ofNat" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingIntdecLt :
    "Int.decLt".replace "." "_" = "Int_decLt" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingIntnatAbs :
    "Int.natAbs".replace "." "_" = "Int_natAbs" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingIntsub :
    "Int.sub".replace "." "_" = "Int_sub" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingNatadd :
    "Nat.add".replace "." "_" = "Nat_add" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingNatdecEq :
    "Nat.decEq".replace "." "_" = "Nat_decEq" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingNatsub :
    "Nat.sub".replace "." "_" = "Nat_sub" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingIntadd :
    "Int.add".replace "." "_" = "Int_add" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingNatdecLt :
    "Nat.decLt".replace "." "_" = "Nat_decLt" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingNatdecLe :
    "Nat.decLe".replace "." "_" = "Nat_decLe" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingIntnegSucc :
    "Int.negSucc".replace "." "_" = "Int_negSucc" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingIntneg :
    "Int.neg".replace "." "_" = "Int_neg" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingIntdecEq :
    "Int.decEq".replace "." "_" = "Int_decEq" := by normalizeNumericSpelling

@[local cbv_eval] private theorem spellingIntdecLe :
    "Int.decLe".replace "." "_" = "Int_decLe" := by normalizeNumericSpelling

open private applyStep applyPersistentPlan applyStepsPlanned requiresMaterializedBodies
  from Fir.Wasm.Emit.ResidentLinker

open private applySteps validatePolicy availableCallSiteRewrites rewriteProbeName rewriteProbeLabel
  from Fir.Wasm.Emit.ResidentLinker

local notation "linkError" => Fir.Wasm.Emit.Source.CompileError
local notation "linkStep" => ResidentLinker.Step

private def commonPrefix : List linkStep :=
  [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
   .closureMatches, .constructors, .immediateNaturals, .partialApplications,
   .setters, .increments, .releases, .tagSetters]

private def numericPrefix : List linkStep :=
  [.scalarBoxesAvailable, .numericAvailable, .bigNumeric, .natArithmeticAvailable,
   .fixedWidthAvailable, .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
   .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable,
   .stringOperationsAvailable, .hashAvailable, .nameAvailable, .stringLiterals, .fallbacksAvailable]

private theorem policySteps (kind : AbiKind) :
    (natAddResidentPolicy (symbolicNatAdd kind)).steps.toList =
      commonPrefix ++ [.cacheSets] ++ numericPrefix ++ [.directSelfTailCallsAvailable] := by
  simp only [natAddResidentPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
    ResidentLinker.closedApplicationFamilySteps, symbolicNatAdd, commonPrefix, numericPrefix]
  cbv

section

open private transform from Fir.Wasm.Emit.ResidentLinker

private noncomputable def probeInput (kind : AbiKind) : Fir.Wasm.Module :=
  let source := symbolicNatAdd kind
  { source with
    functions := #[{ source.functions[0]! with body := [] },
      { name := rewriteProbeName, params := #[], locals := #[], results := #[]
        body := [.block (rewriteProbeLabel 0) [.call (.declaration ``sourceNatAdd)],
          .block (rewriteProbeLabel 1) [.call (.declaration ``Nat.add)]] }] }

private noncomputable def allocatorPlan (kind : AbiKind) : Fir.Wasm.Module :=
  { probeInput kind with
    functions := (probeInput kind).functions ++ ResidentAllocator.functions 0
    memory := some ResidentRuntime.residentMemory
    globals := #[{ kind := .uint32, init := .i32 (UInt32.ofNat heapBase) }]
    exports := (symbolicNatAdd kind).exports ++ ResidentAllocator.helperNames }

private theorem cacheStep_noop (m : Fir.Wasm.Module)
    (memory : m.memory = some ResidentRuntime.residentMemory)
    (operations : m.runtimeOperations = #[]) :
    applyStep false .cacheSets m = .ok m := by
  simp [applyStep, transform, ResidentCache.internalizeCacheSets, memory, operations,
    pure, Except.pure, Except.mapError,
    show (ResidentRuntime.residentMemory == ResidentRuntime.residentMemory) = true from rfl]

open private incrementOnceFunction from Fir.Wasm.Emit.ResidentReferenceCount
open ResidentRelease (releaseHeaderFunction decrementOnceFunction)

private noncomputable def commonResult (kind : AbiKind) : Fir.Wasm.Module :=
  { allocatorPlan kind with
    functions := (symbolicNatAdd kind).functions ++ ResidentAllocator.functions 0 ++
      #[incrementOnceFunction, releaseHeaderFunction,
        ((decrementOnceFunction #[] true).toOption.getD default)] }

attribute [local cbv_eval] Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private theorem commonPlan_eq (kind : AbiKind) :
    applyPersistentPlan commonPrefix.toArray (symbolicNatAdd kind) = .ok (commonResult kind) := by
  cbv

private def planTargets (m : Fir.Wasm.Module) : Array CallTarget :=
  m.runtimeOperations.map CallTarget.runtime ++
    ((m.imports.filterMap (·.declaration?)).foldl
      (init := m.functions.map (·.name)) Fir.Wasm.addUnique).map CallTarget.declaration

private def planningView (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let targets := planTargets m
  let probe : Function := {
    name := rewriteProbeName
    params := #[]
    locals := #[]
    results := #[]
    body := targets.toList.zipIdx.map fun (target, index) =>
      .block (rewriteProbeLabel index) [.call target] }
  { m with functions := (m.functions.map fun f => { f with body := [] }).push probe }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private theorem scalarBoxes_noop (kind : AbiKind) :
    applyStep false .scalarBoxesAvailable (planningView (commonResult kind)) =
      .ok (planningView (commonResult kind)) := by
  cbv

open private rewriteFunction from Fir.Wasm.Emit.ResidentNumeric in
private noncomputable def afterSmallNumeric (kind : AbiKind) : Fir.Wasm.Module :=
  let m := planningView (commonResult kind)
  { m with
    functions := m.functions.map rewriteFunction ++ ResidentNumeric.internalFunctions ++
      ResidentNumeric.externalFunctions
    imports := #[]
    exports := ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique m.exports }

private theorem forIn_ok_of_yield {α ε : Type} (xs : Array α)
    (f : α → PUnit → Except ε (ForInStep PUnit))
    (ok : ∀ a ∈ xs, f a () = .ok (.yield ())) :
    forIn xs () f = .ok () := by
  rw [← Array.forIn_toList]
  have listOk (l : List α) (h : ∀ a ∈ l, f a () = .ok (.yield ())) :
      forIn l () f = .ok () := by
    induction l with
    | nil => rfl
    | cons a rest ih =>
      rw [List.forIn_cons, h a (List.mem_cons_self ..)]
      exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
  exact listOk xs.toList fun a h => ok a (Array.mem_toList_iff.mp h)

private def reserved (m : Fir.Wasm.Module) (name : Name) : Bool :=
  m.imports.any (·.declaration? == some name) ||
    m.functions.any (·.name == name) || m.exports.contains name

private theorem reserveNames_ok {ε : Type} (m : Fir.Wasm.Module) (names : Array Name)
    (err : Name → ε)
    (free : ∀ name ∈ names, reserved m name = false) :
    (forIn names () fun name _ => do
      if reserved m name then throw (err name)
      pure (ForInStep.yield ())) = (Except.ok () : Except ε PUnit) := by
  apply forIn_ok_of_yield
  intro name member
  simp [free name member, pure, Except.pure]

private theorem reserveNames_of_lists (m : Fir.Wasm.Module) (names : Array Name)
    (free : (names.toList.all fun name =>
      !(m.imports.toList.any (·.declaration? == some name) ||
        m.functions.toList.any (·.name == name) || m.exports.toList.contains name)) = true) :
    ∀ name ∈ names, reserved m name = false := by
  intro name member
  have good := List.all_eq_true.mp free name (Array.mem_toList_iff.mpr member)
  simp only [Array.any_toList, Array.contains_toList] at good
  change (!reserved m name) = true at good
  cases eq : reserved m name <;> simp [eq] at good ⊢

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem smallNumericFree (kind : AbiKind) :
    ∀ name ∈ ResidentNumeric.helperNames,
      reserved (planningView (commonResult kind)) name = false := by
  apply reserveNames_of_lists
  cbv

open private expectedSignature? from Fir.Wasm.Emit.ResidentNumeric in
set_option maxHeartbeats 400000 in
private theorem applySmallNumeric (kind : AbiKind) :
    applyStep false .numericAvailable (planningView (commonResult kind)) =
      .ok (afterSmallNumeric kind) := by
  let m := planningView (commonResult kind)
  change applyStep false .numericAvailable m = .ok (afterSmallNumeric kind)
  have allocated : m.functions.any (·.name == ResidentAllocator.allocateName) = true := by cbv
  have memory : (m.memory == some ResidentRuntime.residentMemory) = true := rfl
  have present : (ResidentNumeric.externalDeclarations.filter fun declaration =>
      m.imports.any (·.declaration? == some declaration)) = #[``Nat.add] := by cbv
  have removed : (m.imports.filter fun import_ =>
      match import_.declaration? with
      | some declaration => !(#[``Nat.add] : Array Name).contains declaration
      | none => true) = #[] := by cbv
  simp only [applyStep, transform, ResidentNumeric.internalizeAvailable, Bool.false_eq_true,
    ↓reduceIte, allocated, memory]
  erw [reserveNames_ok m ResidentNumeric.helperNames ResidentNumeric.LinkError.reservedDeclaration
    (smallNumericFree kind)]
  simp only [Bind.bind, Except.bind, present]
  have checked :
      (forIn #[``Nat.add] () fun declaration _ => do
        let imports := m.imports.filter (·.declaration? == some declaration)
        unless imports.size == 1 do
          throw (ResidentNumeric.LinkError.incompatibleExternal declaration)
        let some signature := expectedSignature? declaration |
          throw (.incompatibleExternal declaration)
        unless imports[0]!.signature == signature do
          throw (.incompatibleExternal declaration)
        pure (ForInStep.yield ())) = (Except.ok () : Except ResidentNumeric.LinkError PUnit) := by
    cbv
  erw [checked]
  simp only [pure, Except.pure, Except.mapError]
  erw [removed]
  rfl

private theorem except_ok_of_isOk {α ε : Type} [Inhabited α] (result : Except ε α)
    (ok : result.isOk = true) : result = .ok (result.toOption.getD default) := by
  cases result <;> simp_all [Except.isOk, Except.toBool, Except.toOption]

private theorem mapM_ok_of_pointwise {α β ε : Type} (f : α → Except ε β)
    (g : α → β) (xs : List α) (h : ∀ a ∈ xs, f a = .ok (g a)) :
    xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp [List.mapM_cons, h a (by simp), ih (fun b hb => h b (by simp [hb])),
      Bind.bind, Except.bind, pure, Except.pure]

private theorem arrayMapM_ok_of_pointwise {α β ε : Type} (f : α → Except ε β)
    (g : α → β) (xs : Array α) (h : ∀ a ∈ xs, f a = .ok (g a)) :
    xs.mapM f = .ok (xs.map g) := by
  rw [Array.mapM_eq_mapM_toList, mapM_ok_of_pointwise f g xs.toList
    (fun a ha => h a (Array.mem_toList_iff.mp ha))]
  rw [← Array.toList_map]
  rfl

open private internalCallSiteRewrites from Fir.Wasm.Emit.ResidentBigNumeric
open private rewriteFunction from Fir.Wasm.Emit.ResidentCallSite in
private def bigTypedRewrite (f : Function) : Except ResidentCallSite.Error Function :=
  rewriteFunction internalCallSiteRewrites f

private def typedBigFunction (f : Function) : Function :=
  (bigTypedRewrite f).toOption.getD default

open private rewriteFunction from Fir.Wasm.Emit.ResidentBigNumeric in
private noncomputable def afterBigNumeric (kind : AbiKind) : Fir.Wasm.Module :=
  let m := afterSmallNumeric kind
  { m with
    functions := m.functions.map (fun f => rewriteFunction (typedBigFunction f)) ++
      ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions
    exports := ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique m.exports }

private def eraseBody (f : Function) : Function := { f with body := [] }

private def eraseBodies (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with functions := m.functions.map eraseBody }

open private rewriteFunction from Fir.Wasm.Emit.ResidentNumeric in
private theorem eraseBody_rewriteFunction (f : Function) :
    eraseBody (rewriteFunction f) = eraseBody f := rfl

private theorem eraseBodies_afterSmallNumeric (kind : AbiKind) :
    eraseBodies (afterSmallNumeric kind) =
      { afterSmallNumeric kind with functions :=
        (planningView (commonResult kind)).functions.map eraseBody ++
          ResidentNumeric.internalFunctions.map eraseBody ++
          ResidentNumeric.externalFunctions.map eraseBody } := by
  simp only [eraseBodies, afterSmallNumeric, Array.map_append, Array.map_map,
    Function.comp_def, eraseBody_rewriteFunction]

private theorem signatureWithoutBody (m : Fir.Wasm.Module) (target : CallTarget) :
    m.callSignature? target = (eraseBodies m).callSignature? target := by
  cases target with
  | runtime op => rfl
  | declaration name =>
    have find (fs : List Function) :
        (fs.find? (·.name == name)).map Function.signature =
          ((fs.map eraseBody).find? (·.name == name)).map Function.signature := by
      induction fs with
      | nil => rfl
      | cons f fs ih =>
        simp only [List.find?_cons, List.map_cons, eraseBody]
        split <;> first | rfl | exact ih
    simp only [Module.callSignature?, eraseBodies, ← Array.find?_toList, Array.toList_map]
    rw [find]

private theorem nameScan (functions : Array Function) (name : Name) :
    (functions.any (·.name == name)) = (functions.map (·.name)).any (· == name) := by
  simp only [Array.any_map, Function.comp_apply]

private def smallHelperNames : Array Name :=
  ResidentNumeric.internalFunctions.map (·.name) ++ ResidentNumeric.externalFunctions.map (·.name)

open private rewriteFunction from Fir.Wasm.Emit.ResidentNumeric in
private theorem smallNumericNames (kind : AbiKind) :
    (afterSmallNumeric kind).functions.map (·.name) =
      (planningView (commonResult kind)).functions.map (·.name) ++ smallHelperNames := by
  have name (f : Function) : (rewriteFunction f).name = f.name := rfl
  simp only [afterSmallNumeric, Array.map_append, Array.map_map, Function.comp_def, name,
    Array.append_assoc, smallHelperNames]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem smallHelperPresent (name : Name) (member : name ∈ ResidentNumeric.helperNames) :
    name ∈ smallHelperNames := by
  have covered : ResidentNumeric.helperNames.all smallHelperNames.contains = true := by cbv
  exact Array.contains_iff_mem.mp (Array.all_eq_true'.mp covered name member)

open private rewriteFunction from Fir.Wasm.Emit.ResidentCallSite in
private theorem bigTypedRewrite_isOk (f : Function) :
    (bigTypedRewrite f).isOk =
      (ResidentCallSite.reserveLocals internalCallSiteRewrites
        (ResidentCallSite.refineFunctionLocals internalCallSiteRewrites f)).isOk := by
  unfold bigTypedRewrite
  simp only [rewriteFunction]
  cases ResidentCallSite.reserveLocals internalCallSiteRewrites
    (ResidentCallSite.refineFunctionLocals internalCallSiteRewrites f) <;> rfl

local instance : ReflBEq CallTarget where
  rfl := by
    intro a
    cases a with
    | declaration name => exact beq_self_eq_true name
    | runtime op => exact beq_self_eq_true op
local instance : LawfulBEq CallTarget where
  eq_of_beq := by
    intro a b eq
    cases a <;> cases b
    · exact congrArg CallTarget.declaration (eq_of_beq eq)
    · contradiction
    · contradiction
    · exact congrArg CallTarget.runtime (eq_of_beq eq)

set_option maxHeartbeats 350000 in
set_option maxRecDepth 8192 in
private theorem bigRegistryValid (kind : AbiKind) :
    ResidentCallSite.validateRewrites internalCallSiteRewrites (afterSmallNumeric kind) = .ok () := by
  unfold ResidentCallSite.validateRewrites
  have sig := funext (signatureWithoutBody (afterSmallNumeric kind))
  rw [eraseBodies_afterSmallNumeric] at sig
  rw [sig]
  cbv

section

open private RefinementState RefinementState.function refineFunctionLocalsOnce instructionCalls
  from Fir.Wasm.Emit.ResidentCallSite

private theorem refinePreservesBody (rewrites : Array ResidentCallSite.Rewrite) (f : Function) :
    (ResidentCallSite.refineFunctionLocals rewrites f).body = f.body := by
  have preserve (fuel : Nat) (state : RefinementState) :
      (RefinementState.function (ResidentCallSite.refineFunctionLocals.loop rewrites fuel state)).body =
        (RefinementState.function state).body := by
    induction fuel generalizing state with
    | zero => rfl
    | succ fuel ih =>
      rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
      dsimp only
      split
      · rfl
      · exact ih _
  unfold ResidentCallSite.refineFunctionLocals
  exact preserve _ _

private theorem forIn_yield_same {α β ε : Type} (xs : Array α) (state : β)
    (step : α → β → Except ε (ForInStep β))
    (pointwise : ∀ a ∈ xs, step a state = .ok (.yield state)) :
    forIn xs state step = .ok state := by
  rw [← Array.forIn_toList]
  have listOk (l : List α) (h : ∀ a ∈ l, step a state = .ok (.yield state)) :
      forIn l state step = .ok state := by
    induction l with
    | nil => rfl
    | cons a rest ih =>
      rw [List.forIn_cons, h a (List.mem_cons_self ..)]
      exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
  exact listOk xs.toList fun a h => pointwise a (Array.mem_toList_iff.mp h)

private def hasTypedSite (f : Function) : Bool :=
  internalCallSiteRewrites.any (fun rule => f.body.any (instructionCalls rule.target))

private theorem bigRewrite_ok_when_absent (f : Function) (absent : hasTypedSite f = false) :
    (bigTypedRewrite f).isOk = true := by
  rw [bigTypedRewrite_isOk]
  let refined := ResidentCallSite.refineFunctionLocals internalCallSiteRewrites f
  change (ResidentCallSite.reserveLocals internalCallSiteRewrites refined).isOk = true
  unfold ResidentCallSite.reserveLocals
  dsimp only
  have stepEmpty (rule : ResidentCallSite.Rewrite)
      (member : rule ∈ internalCallSiteRewrites) :
      (refined.body.any (instructionCalls rule.target)) = false := by
    rw [show refined.body = f.body from refinePreservesBody _ _]
    exact Bool.eq_false_of_not_eq_true (Array.any_eq_false'.mp absent rule member)
  conv in (forIn internalCallSiteRewrites (#[] : Array (FVarId × AbiKind)) _) =>
    tactic =>
      apply forIn_yield_same
      intro rule member
      simp only [stepEmpty rule member, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  rfl

set_option maxHeartbeats 1000000 in
set_option cbv.maxSteps 350000 in
set_option maxRecDepth 8192 in
private theorem bigEachRewrite_ok (kind : AbiKind) :
    ∀ f ∈ (afterSmallNumeric kind).functions, (bigTypedRewrite f).isOk = true := by
  have checked :
      ((afterSmallNumeric kind).functions.all fun f =>
        if hasTypedSite f then (bigTypedRewrite f).isOk else true) = true := by
    simp only [bigTypedRewrite_isOk]
    cbv
  intro f member
  cases site : hasTypedSite f with
  | false => exact bigRewrite_ok_when_absent f site
  | true => simpa only [site, ↓reduceIte] using Array.all_eq_true'.mp checked f member

end

private theorem bigRewrites_eq (kind : AbiKind) :
    ResidentCallSite.rewriteModuleFunctions internalCallSiteRewrites (afterSmallNumeric kind) =
      .ok ((afterSmallNumeric kind).functions.map typedBigFunction) := by
  simp only [ResidentCallSite.rewriteModuleFunctions, bigRegistryValid, Bind.bind, Except.bind]
  exact arrayMapM_ok_of_pointwise bigTypedRewrite typedBigFunction _
    (fun f member => except_ok_of_isOk _ (bigEachRewrite_ok kind f member))

set_option maxRecDepth 8192 in
private theorem compactPlanningNames (kind : AbiKind) :
    (planningView (commonResult kind)).functions.map (·.name) =
      #[``sourceNatAdd] ++ (ResidentAllocator.functions 0).map (·.name) ++
      #[ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
        ResidentRelease.decrementOnceName, rewriteProbeName] := by cbv

set_option maxHeartbeats 600000 in
set_option cbv.maxSteps 500000 in
set_option maxRecDepth 8192 in
private theorem bigNumericFree (kind : AbiKind) :
    ∀ name ∈ ResidentBigNumeric.helperNames, reserved (afterSmallNumeric kind) name = false := by
  apply reserveNames_of_lists
  have imports : (afterSmallNumeric kind).imports = #[] := rfl
  have exports : (afterSmallNumeric kind).exports =
      ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique
        (#[``sourceNatAdd] ++ ResidentAllocator.helperNames) := rfl
  simp only [imports, exports, Array.any_toList, nameScan (afterSmallNumeric kind).functions,
    smallNumericNames, compactPlanningNames]
  cbv

set_option maxHeartbeats 350000 in
set_option maxRecDepth 8192 in
private theorem applyBigNumeric (kind : AbiKind) :
    applyStep false .bigNumeric (afterSmallNumeric kind) = .ok (afterBigNumeric kind) := by
  let m := afterSmallNumeric kind
  change applyStep false .bigNumeric m = .ok (afterBigNumeric kind)
  have allocated : m.functions.any (·.name == ResidentAllocator.allocateName) = true := by cbv
  have memory : (m.memory == some ResidentRuntime.residentMemory) = true := rfl
  have requiresNumeric :
      (forIn ResidentNumeric.helperNames () fun name _ => do
        unless m.functions.any (·.name == name) do
          throw (ResidentBigNumeric.LinkError.missingNumericHelper name)
        pure (ForInStep.yield ())) = (Except.ok () : Except ResidentBigNumeric.LinkError PUnit) := by
    apply forIn_ok_of_yield
    intro name member
    have inFunctions : name ∈ m.functions.map (·.name) := by
      rw [smallNumericNames kind]
      exact Array.mem_append.mpr (Or.inr (smallHelperPresent name member))
    obtain ⟨f, member, nameEq⟩ := Array.mem_map.mp inFunctions
    have found : (m.functions.any (·.name == name)) = true :=
      Array.any_eq_true'.mpr ⟨f, member, by simp only [nameEq, beq_self_eq_true]⟩
    simp only [found, ↓reduceIte, pure, Except.pure]
  simp only [applyStep, transform, ResidentBigNumeric.internalize, Bool.false_eq_true,
    ↓reduceIte, allocated, memory]
  erw [requiresNumeric, reserveNames_ok m ResidentBigNumeric.helperNames
    ResidentBigNumeric.LinkError.reservedDeclaration (bigNumericFree kind)]
  simp only [Bind.bind, Except.bind]
  rw [bigRewrites_eq kind]
  simp only [Except.mapError, pure, Except.pure, afterBigNumeric, Array.map_map, Function.comp_def]
  rfl

private theorem applySteps_append (first rest : List linkStep) (m : Fir.Wasm.Module) :
    applySteps false (first ++ rest) m =
      (applySteps false first m >>= applySteps false rest) := by
  induction first generalizing m with
  | nil => rfl
  | cons step steps ih =>
    simp only [List.cons_append, applySteps]
    cases applyStep false step m with
    | error err => rfl
    | ok m' => exact ih m'

private theorem applySteps_noop (steps : List linkStep) (m : Fir.Wasm.Module)
    (each : ∀ s ∈ steps, applyStep false s m = .ok m) :
    applySteps false steps m = .ok m := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    rw [applySteps, each s (List.mem_cons_self ..)]
    exact ih fun t mem => each t (List.mem_cons_of_mem _ mem)

open private rewriteInstruction from Fir.Wasm.Emit.ResidentUSize in
private theorem usizeRewriteEmpty (i : Instruction) :
    rewriteInstruction #[] i = i := by
  fun_induction rewriteInstruction (#[] : Array Name) i <;>
    simp_all
  all_goals first
    | exact (List.map_congr_left ‹_›).trans (List.map_id' _)
    | exact ⟨(List.map_congr_left ‹_›).trans (List.map_id' _),
        (List.map_congr_left ‹_›).trans (List.map_id' _)⟩

open private rewriteInstruction from Fir.Wasm.Emit.ResidentLiteral in
private theorem literalRewriteEmpty (i : Instruction) :
    rewriteInstruction (Std.HashMap.emptyWithCapacity 0) i = i := by
  fun_induction rewriteInstruction (Std.HashMap.emptyWithCapacity 0) i <;>
    simp_all
  all_goals first
    | exact (List.map_congr_left ‹_›).trans (List.map_id' _)
    | exact ⟨(List.map_congr_left ‹_›).trans (List.map_id' _),
        (List.map_congr_left ‹_›).trans (List.map_id' _)⟩

open private RefinementState RefinementState.function refineFunctionLocalsOnce from Fir.Wasm.Emit.ResidentCallSite

private theorem emptyRefineOnce (s : RefinementState) :
    RefinementState.function (refineFunctionLocalsOnce #[] s) = RefinementState.function s := by
  simp only [refineFunctionLocalsOnce, Array.filterMap_empty, Array.getElem?_empty,
    Array.map_id']

private theorem emptyRefineLoop (fuel : Nat) (s : RefinementState) :
    RefinementState.function (ResidentCallSite.refineFunctionLocals.loop #[] fuel s) = RefinementState.function s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
    dsimp only
    split
    · exact emptyRefineOnce s
    · exact (ih _).trans (emptyRefineOnce s)

private theorem emptyRefine (f : Function) :
    ResidentCallSite.refineFunctionLocals #[] f = f := by
  unfold ResidentCallSite.refineFunctionLocals
  exact emptyRefineLoop _ _

open private rewriteInstruction rewriteInstructions from Fir.Wasm.Emit.ResidentCallSite in
private theorem emptyCallSiteBody (body : List Instruction) :
    rewriteInstructions #[] body = body := by
  rw [rewriteInstructions]
  cases body with
  | nil => rfl
  | cons i rest =>
    have tail : rest.flatMap (rewriteInstruction #[]) = rest := by
      simpa only [← rewriteInstructions.eq_1] using emptyCallSiteBody rest
    have head : rewriteInstruction #[] i = [i] := by
      cases i with
      | block label b => simp only [rewriteInstruction, emptyCallSiteBody b]
      | loop label b => simp only [rewriteInstruction, emptyCallSiteBody b]
      | ifElse l r => simp only [rewriteInstruction, emptyCallSiteBody l, emptyCallSiteBody r]
      | call target => simp [rewriteInstruction]
      | _ => simp [rewriteInstruction]
    simp only [List.flatMap_cons, head, tail, List.singleton_append]
termination_by sizeOf body
decreasing_by
  all_goals simp_wf
  all_goals omega

open private rewriteFunction rewriteInstructions from Fir.Wasm.Emit.ResidentCallSite in
private theorem emptyTypedRewrite (f : Function) :
    rewriteFunction #[] f = .ok f := by
  have reserved : ResidentCallSite.reserveLocals #[] f = .ok f := by
    simp [ResidentCallSite.reserveLocals]
    cases f
    rfl
  simp only [rewriteFunction, emptyRefine, reserved, Bind.bind, Except.bind, emptyCallSiteBody,
    pure, Except.pure]

open private rewriteFunction from Fir.Wasm.Emit.ResidentCallSite in
private theorem emptyRewriteModule (m : Fir.Wasm.Module) :
    ResidentCallSite.rewriteModuleFunctions #[] m = .ok m.functions := by
  have valid : ResidentCallSite.validateRewrites #[] m = .ok () := by cbv
  simp only [ResidentCallSite.rewriteModuleFunctions, valid, Bind.bind, Except.bind]
  rw [arrayMapM_ok_of_pointwise (rewriteFunction #[]) id _ (fun f _ => emptyTypedRewrite f)]
  simp

open private rewriteInstruction internalizeSelected from Fir.Wasm.Emit.ResidentArray in
private theorem arrayRewriteEmpty (i : Instruction) :
    rewriteInstruction #[] i = i := by
  fun_induction rewriteInstruction (#[] : Array Name) i <;>
    simp_all
  all_goals first
    | exact (List.map_congr_left ‹_›).trans (List.map_id' _)
    | exact ⟨(List.map_congr_left ‹_›).trans (List.map_id' _),
        (List.map_congr_left ‹_›).trans (List.map_id' _)⟩

private theorem mapBody_id (f : Instruction → Instruction) (h : ∀ i, f i = i)
    (functions : Array Function) :
    (functions.map fun fn => { fn with body := fn.body.map f }) = functions := by
  apply Array.map_id''
  intro fn
  rw [List.map_id'' h]

open private internalizeMatching rewriteFunction from Fir.Wasm.Emit.ResidentLiteral in
private theorem stringLiterals_noop (m : Fir.Wasm.Module)
    (imports : m.imports = #[]) (operations : m.runtimeOperations = #[])
    (memory : (m.memory == some ResidentRuntime.residentMemory) = true)
    (allocator : (m.functions.any (·.name == ResidentAllocator.allocateName)) = true) :
    applyStep false .stringLiterals m = .ok m := by
  have rewritten : m.functions.map (rewriteFunction (Std.HashMap.emptyWithCapacity 0)) =
      m.functions := mapBody_id _ literalRewriteEmpty _
  simp [applyStep, transform, ResidentLiteral.internalizeStrings, internalizeMatching,
    operations, imports, memory, allocator, Bind.bind, Except.bind, pure, Except.pure, Except.mapError,
    updateRuntimeOps, collectRuntimeOpsFrom, rewritten]
  cases m
  simp_all

@[local simp] private theorem filter_false {α : Type} (xs : Array α) :
    xs.filter (fun _ => false) = #[] := by
  simp [Array.filter_eq_empty_iff]

@[local simp] private theorem filter_noCallSiteRewrites (rs : Array ResidentCallSite.Rewrite) :
    (rs.filter fun r => match r.target with | .declaration _ => false | .runtime _ => false) = #[] := by
  apply Array.filter_eq_empty_iff.mpr
  intro r _
  cases r.target <;> simp

open private rewriteInstruction from Fir.Wasm.Emit.ResidentUSize in
private theorem usize_noop (m : Fir.Wasm.Module)
    (imports : m.imports = #[]) (operations : m.runtimeOperations = #[])
    (collected : collectRuntimeOps m.functions = #[])
    (memory : (m.memory == some ResidentRuntime.residentMemory) = true) :
    applyStep false .usizeAvailable m = .ok m := by
  have rewritten := mapBody_id _ usizeRewriteEmpty m.functions
  simp [applyStep, transform, ResidentUSize.internalizeAvailable,
    imports, memory, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  erw [filter_noCallSiteRewrites ResidentUSize.callSiteRewrites]
  simp [emptyRewriteModule, rewritten, collected]
  cases m
  simp_all

open private internalizeSelected trustedCalls from Fir.Wasm.Emit.ResidentArray in
private theorem trustedArrays_noop (m : Fir.Wasm.Module)
    (imports : m.imports = #[]) (operations : m.runtimeOperations = #[])
    (collected : collectRuntimeOps m.functions = #[])
    (memory : (m.memory == some ResidentRuntime.residentMemory) = true)
    (allocator : (m.functions.any (·.name == ResidentAllocator.allocateName)) = true)
    (recycle : (m.functions.any (·.name == ResidentAllocator.recycleName)) = true)
    (numeric : ∀ n ∈ #[ResidentNumeric.validateNaturalName,
      ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName], m.functions.any (·.name == n))
    (ownership : ∀ n ∈ #[ResidentReferenceCount.incrementOnceName,
      ResidentRelease.decrementOnceName], m.functions.any (·.name == n)) :
    applyStep false .arraysTrustedAvailable m = .ok m := by
  have rewritten := mapBody_id _ arrayRewriteEmpty m.functions
  have := numeric ResidentNumeric.validateNaturalName (by simp)
  have := numeric ResidentNumeric.naturalLowName (by simp)
  have := numeric ResidentNumeric.naturalHighName (by simp)
  have := ownership ResidentReferenceCount.incrementOnceName (by simp)
  have := ownership ResidentRelease.decrementOnceName (by simp)
  simp [applyStep, transform, ResidentArray.internalizeAvailableTrusted, internalizeSelected,
    trustedCalls, imports, memory, allocator, recycle, Bind.bind, Except.bind, pure, Except.pure,
    Except.mapError]
  erw [filter_noCallSiteRewrites ResidentArray.trustedCallSiteRewrites]
  simp [emptyRewriteModule, rewritten, collected]
  cases m
  simp_all

private def numericSuffix : List linkStep := numericPrefix.drop 3

private theorem skippedNumericSteps (m : Fir.Wasm.Module)
    (imports : m.imports = #[]) (operations : m.runtimeOperations = #[])
    (collected : collectRuntimeOps m.functions = #[])
    (memory : (m.memory == some ResidentRuntime.residentMemory) = true)
    (allocator : (m.functions.any (·.name == ResidentAllocator.allocateName)) = true)
    (recycle : (m.functions.any (·.name == ResidentAllocator.recycleName)) = true)
    (numeric : ∀ n ∈ #[ResidentNumeric.validateNaturalName,
      ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName], m.functions.any (·.name == n))
    (ownership : ∀ n ∈ #[ResidentReferenceCount.incrementOnceName,
      ResidentRelease.decrementOnceName], m.functions.any (·.name == n))
    (fixedWidth : (ResidentFixedWidth.externalDeclarations.filter fun n =>
      m.functions.any (·.name == n)) = #[]) :
    applySteps false numericSuffix m = .ok m := by
  apply applySteps_noop
  intro step member
  simp only [numericSuffix, numericPrefix, List.drop_succ_cons, List.drop_zero,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simp [applyStep, transform, ResidentNatArithmetic.internalizeAvailable, memory, imports,
      pure, Except.pure, Except.mapError]
  · simp [applyStep, transform, ResidentFixedWidth.internalizeAvailable, imports, fixedWidth,
      pure, Except.pure, Except.mapError]
  · simp [applyStep, transform, ResidentFloat.internalizeAvailable, imports, operations,
      pure, Except.pure, Except.mapError]
  · exact trustedArrays_noop m imports operations collected memory allocator recycle numeric ownership
  · simp [applyStep, transform, ResidentByteArray.internalizeAvailableTrusted, imports,
      pure, Except.pure, Except.mapError]
  · simp [applyStep, transform, ResidentNatMod.internalizeAvailable, imports,
      pure, Except.pure, Except.mapError]
  · simp [applyStep, transform, ResidentNatShift.internalizeAvailable, imports, memory,
      pure, Except.pure, Except.mapError]
  · simp [applyStep, transform, ResidentPlatform.internalizeAvailable, imports,
      pure, Except.pure, Except.mapError]
  · exact usize_noop m imports operations collected memory
  · simp [applyStep, transform, ResidentString.internalizeAvailable, imports,
      pure, Except.pure, Except.mapError]
  · simp [applyStep, transform, ResidentHash.internalizeAvailable, imports, memory,
      pure, Except.pure, Except.mapError]
  · simp [applyStep, transform, ResidentName.internalizeAvailable, imports, memory,
      pure, Except.pure, Except.mapError]
  · exact stringLiterals_noop m imports operations memory allocator
  · simp [applyStep, transform, ResidentFallback.internalizeAvailable, imports,
      pure, Except.pure, Except.mapError]

private def addRule : ResidentCallSite.Rewrite := ResidentBigNumeric.callSiteRewrites[0]!

private noncomputable def linkedEntry (kind : AbiKind) : Function :=
  let entry := (symbolicNatAdd kind).functions[0]!
  { entry with
    locals := entry.locals ++ addRule.locals
    body := [.localGet natAddLeftParameter.fvarId, .localGet natAddRightParameter.fvarId] ++
      addRule.body ++ [.localSet natAddCall.fvarId, .localGet natAddCall.fvarId, .ret] }

private def retainedHelpers : Array Function :=
  #[ResidentAllocator.frontierFunction 0, ResidentAllocator.setFrontierFunction 0,
    ResidentAllocator.rewindFunction 0, ResidentAllocator.allocateFunction 0,
    ResidentNumeric.allocateOneLimbFunction, ResidentNumeric.makeNaturalFunction,
    ResidentNumeric.naturalSumFunction, ResidentBigNumeric.validateCommonFunction,
    ResidentBigNumeric.naturalCountFunction, ResidentBigNumeric.naturalLowFunction,
    ResidentBigNumeric.naturalHighFunction, ResidentBigNumeric.validateNaturalFunction,
    ResidentBigNumeric.integerCountFunction, ResidentBigNumeric.integerLowFunction,
    ResidentBigNumeric.integerHighFunction, ResidentBigNumeric.magnitudeCountFunction,
    ResidentBigNumeric.magnitudeLowFunction, ResidentBigNumeric.magnitudeHighFunction,
    ResidentBigNumeric.allocateFunction, ResidentBigNumeric.sumCarryFromFunction,
    ResidentBigNumeric.writeSumFromFunction, ResidentBigNumeric.natAddFunction]

private noncomputable def linkedCandidate (kind : AbiKind) : Fir.Wasm.Module :=
  { commonResult kind with
    imports := #[]
    functions := #[linkedEntry kind] ++ retainedHelpers
    exports := #[``sourceNatAdd] ++ ResidentLinker.allocatorExports }

private noncomputable def numericResult (kind : AbiKind) : Fir.Wasm.Module :=
  let m := afterBigNumeric kind
  { m with
    functions := #[linkedEntry kind] ++ (commonResult kind).functions.extract 1 13 ++
      m.functions.extract 14 m.functions.size
    imports := #[]
    runtimeOperations := #[] }

section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1000000

open private rewriteFunction from Fir.Wasm.Emit.ResidentBigNumeric in
private def linkedSmallHelper (f : Function) : Function := rewriteFunction (typedBigFunction f)

private def smallHelperRows : Array Function :=
  ResidentNumeric.internalFunctions ++
    ResidentNumeric.externalFunctions.set! 1 (linkedSmallHelper ResidentNumeric.intNegSuccFunction)

open private rewriteFunction from Fir.Wasm.Emit.ResidentNumeric in
private noncomputable def originalHeaderRows (kind : AbiKind) : Array Function :=
  ((planningView (commonResult kind)).functions.map rewriteFunction).map linkedSmallHelper

private theorem bigPartition (kind : AbiKind) :
    (afterBigNumeric kind).functions = originalHeaderRows kind ++
      (ResidentNumeric.internalFunctions.map linkedSmallHelper ++
        ResidentNumeric.externalFunctions.map linkedSmallHelper ++
        ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions) := by
  simp only [afterBigNumeric, afterSmallNumeric, originalHeaderRows,
    Array.map_append, Array.append_assoc]
  rfl

private theorem headerCount (kind : AbiKind) : (originalHeaderRows kind).size = 14 := by
  simp only [originalHeaderRows, Array.size_map, planningView, Array.size_push]
  rfl

set_option maxHeartbeats 100000 in
private theorem generatedPartition (kind : AbiKind) :
    (afterBigNumeric kind).functions.extract 14 (afterBigNumeric kind).functions.size =
      ResidentNumeric.internalFunctions.map linkedSmallHelper ++
        ResidentNumeric.externalFunctions.map linkedSmallHelper ++
        ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions := by
  rw [bigPartition, Array.size_append, ← headerCount kind, Array.extract_append_right, Array.extract_size]

@[local simp] private theorem unchanged_allocateOneLimbFunction :
    linkedSmallHelper ResidentNumeric.allocateOneLimbFunction = ResidentNumeric.allocateOneLimbFunction := by cbv

@[local simp] private theorem unchanged_validateNaturalFunction :
    linkedSmallHelper ResidentNumeric.validateNaturalFunction = ResidentNumeric.validateNaturalFunction := by cbv

@[local simp] private theorem unchanged_naturalLowFunction :
    linkedSmallHelper ResidentNumeric.naturalLowFunction = ResidentNumeric.naturalLowFunction := by cbv

@[local simp] private theorem unchanged_naturalHighFunction :
    linkedSmallHelper ResidentNumeric.naturalHighFunction = ResidentNumeric.naturalHighFunction := by cbv

@[local simp] private theorem unchanged_validateIntegerFunction :
    linkedSmallHelper ResidentNumeric.validateIntegerFunction = ResidentNumeric.validateIntegerFunction := by cbv

@[local simp] private theorem unchanged_integerSignFunction :
    linkedSmallHelper ResidentNumeric.integerSignFunction = ResidentNumeric.integerSignFunction := by cbv

@[local simp] private theorem unchanged_integerLowFunction :
    linkedSmallHelper ResidentNumeric.integerLowFunction = ResidentNumeric.integerLowFunction := by cbv

@[local simp] private theorem unchanged_integerHighFunction :
    linkedSmallHelper ResidentNumeric.integerHighFunction = ResidentNumeric.integerHighFunction := by cbv

@[local simp] private theorem unchanged_compareMagnitudeFunction :
    linkedSmallHelper ResidentNumeric.compareMagnitudeFunction = ResidentNumeric.compareMagnitudeFunction := by cbv

@[local simp] private theorem unchanged_makeNaturalFunction :
    linkedSmallHelper ResidentNumeric.makeNaturalFunction = ResidentNumeric.makeNaturalFunction := by cbv

@[local simp] private theorem unchanged_makeIntegerFunction :
    linkedSmallHelper ResidentNumeric.makeIntegerFunction = ResidentNumeric.makeIntegerFunction := by cbv

@[local simp] private theorem unchanged_naturalSumFunction :
    linkedSmallHelper ResidentNumeric.naturalSumFunction = ResidentNumeric.naturalSumFunction := by cbv

@[local simp] private theorem unchanged_naturalDifferenceFunction :
    linkedSmallHelper ResidentNumeric.naturalDifferenceFunction = ResidentNumeric.naturalDifferenceFunction := by cbv

@[local simp] private theorem unchanged_integerSumFunction :
    linkedSmallHelper ResidentNumeric.integerSumFunction = ResidentNumeric.integerSumFunction := by cbv

@[local simp] private theorem unchanged_integerDifferenceFunction :
    linkedSmallHelper ResidentNumeric.integerDifferenceFunction = ResidentNumeric.integerDifferenceFunction := by cbv

@[local simp] private theorem unchanged_integerCombineFunction :
    linkedSmallHelper ResidentNumeric.integerCombineFunction = ResidentNumeric.integerCombineFunction := by cbv

@[local simp] private theorem unchanged_intOfNatFunction :
    linkedSmallHelper ResidentNumeric.intOfNatFunction = ResidentNumeric.intOfNatFunction := by cbv

@[local simp] private theorem unchanged_intNegFunction :
    linkedSmallHelper ResidentNumeric.intNegFunction = ResidentNumeric.intNegFunction := by cbv

@[local simp] private theorem unchanged_intDecEqFunction :
    linkedSmallHelper ResidentNumeric.intDecEqFunction = ResidentNumeric.intDecEqFunction := by cbv

@[local simp] private theorem unchanged_intDecLtFunction :
    linkedSmallHelper ResidentNumeric.intDecLtFunction = ResidentNumeric.intDecLtFunction := by cbv

@[local simp] private theorem unchanged_intDecLeFunction :
    linkedSmallHelper ResidentNumeric.intDecLeFunction = ResidentNumeric.intDecLeFunction := by cbv

@[local simp] private theorem unchanged_intNatAbsFunction :
    linkedSmallHelper ResidentNumeric.intNatAbsFunction = ResidentNumeric.intNatAbsFunction := by cbv

@[local simp] private theorem unchanged_intSubFunction :
    linkedSmallHelper ResidentNumeric.intSubFunction = ResidentNumeric.intSubFunction := by cbv

@[local simp] private theorem unchanged_natAddFunction :
    linkedSmallHelper ResidentNumeric.natAddFunction = ResidentNumeric.natAddFunction := by cbv

@[local simp] private theorem unchanged_natDecEqFunction :
    linkedSmallHelper ResidentNumeric.natDecEqFunction = ResidentNumeric.natDecEqFunction := by cbv

@[local simp] private theorem unchanged_natSubFunction :
    linkedSmallHelper ResidentNumeric.natSubFunction = ResidentNumeric.natSubFunction := by cbv

@[local simp] private theorem unchanged_intAddFunction :
    linkedSmallHelper ResidentNumeric.intAddFunction = ResidentNumeric.intAddFunction := by cbv

@[local simp] private theorem unchanged_natDecLtFunction :
    linkedSmallHelper ResidentNumeric.natDecLtFunction = ResidentNumeric.natDecLtFunction := by cbv

@[local simp] private theorem unchanged_natDecLeFunction :
    linkedSmallHelper ResidentNumeric.natDecLeFunction = ResidentNumeric.natDecLeFunction := by cbv

private theorem smallInternalRows :
    ResidentNumeric.internalFunctions.map linkedSmallHelper = ResidentNumeric.internalFunctions := by
  simp [ResidentNumeric.internalFunctions, List.map_toArray]

private theorem smallExternalRows :
    ResidentNumeric.externalFunctions.map linkedSmallHelper =
      ResidentNumeric.externalFunctions.set! 1 (linkedSmallHelper ResidentNumeric.intNegSuccFunction) := by
  simp [ResidentNumeric.externalFunctions, List.map_toArray]

private def generatedHelpers : Array Function :=
  smallHelperRows ++ ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions

private theorem generated_eq (kind : AbiKind) :
    (afterBigNumeric kind).functions.extract 14 (afterBigNumeric kind).functions.size =
      generatedHelpers := by
  rw [generatedPartition, smallInternalRows, smallExternalRows]
  rfl

private noncomputable def materializedModule (kind : AbiKind) : Fir.Wasm.Module := {
  imports := #[]
  functions := #[linkedEntry kind] ++ (commonResult kind).functions.extract 1 13 ++ generatedHelpers
  exports := ResidentBigNumeric.helperNames.foldl addUnique
    (ResidentNumeric.helperNames.foldl addUnique (#[``sourceNatAdd] ++ ResidentAllocator.helperNames))
  initializers := #[]
  runtimeOperations := #[]
  memory := some ResidentRuntime.residentMemory
  globals := #[{ kind := .uint32, init := .i32 (UInt32.ofNat Concrete.heapBase) }] }

private theorem materialized_eq (kind : AbiKind) : numericResult kind = materializedModule kind := by
  simp only [numericResult, generated_eq]
  rfl

private def plannedProbe (m : Fir.Wasm.Module) : Function := {
  name := rewriteProbeName
  params := #[]
  locals := addRule.locals
  results := #[]
  body := (planTargets m).toList.zipIdx.map fun (target, index) =>
    .block (rewriteProbeLabel index)
      (if target == .declaration ``Nat.add then addRule.body else [.call target]) }

private theorem headerParts (kind : AbiKind) :
    originalHeaderRows kind =
      ((commonResult kind).functions.map (fun f => { f with body := [] })).push
        (plannedProbe (commonResult kind)) := by
  cbv

private noncomputable def plannedModule (kind : AbiKind) : Fir.Wasm.Module :=
  { materializedModule kind with
    functions :=
      ((commonResult kind).functions.map (fun f => { f with body := [] })).push
        (plannedProbe (commonResult kind)) ++ generatedHelpers }

private theorem planned_eq (kind : AbiKind) : afterBigNumeric kind = plannedModule kind := by
  calc afterBigNumeric kind =
      { afterBigNumeric kind with functions := (afterBigNumeric kind).functions } := rfl
    _ = _ := by
      rw [bigPartition, headerParts, smallInternalRows, smallExternalRows]
      rfl

set_option maxHeartbeats 600000 in
set_option cbv.maxSteps 1000000 in
private theorem planCollected (kind : AbiKind) : collectRuntimeOps (plannedModule kind).functions = #[] := by cbv

end

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option cbv.maxSteps 2000000

open private functionCalls instructionCalls from Fir.Wasm.Emit.ResidentDeadCode
private def helperAt (i : Nat) : Function := generatedHelpers[i]?.getD default

private theorem packed_eq :
    generatedHelpers = (Array.range 68).map helperAt := by
  have count : generatedHelpers.size = 68 := by
    simp only [generatedHelpers, smallHelperRows, Array.size_append, Array.size_set!]
    rfl
  ext i h₁ h₂
  · simp [count]
  · simp only [Array.getElem_map, Array.getElem_range, helperAt,
      Array.getElem?_eq_getElem h₁, Option.getD_some]

/-- The kernel checks the quoted names and direct callees against every generated function. -/
private def helperMeta : Array (Name × List Name) := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign <| toExpr <|
      generatedHelpers.map fun f => (f.name, functionCalls f [])

set_option maxHeartbeats 1500000 in
set_option cbv.maxSteps 1000000 in
private theorem helperMeta_eq :
    generatedHelpers.map (fun f => (f.name, functionCalls f [])) = helperMeta := by cbv

private theorem fold_append (xs : List Instruction)
    (ih : ∀ i ∈ xs, ∀ p q : List Name, instructionCalls (p ++ q) i = instructionCalls p i ++ q)
    (p q : List Name) :
    xs.foldl instructionCalls (p ++ q) = xs.foldl instructionCalls p ++ q := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs tail =>
    simp only [List.foldl_cons, ih i (List.mem_cons_self ..), tail (fun j hj => ih j (List.mem_cons_of_mem _ hj)) _]

private theorem instr_append (i : Instruction) (p q : List Name) :
    instructionCalls (p ++ q) i = instructionCalls p i ++ q := by
  cases i with
  | block _ xs | loop _ xs =>
    simp only [instructionCalls]
    exact fold_append xs (fun j _ a b => instr_append j a b) _ _
  | ifElse xs ys =>
    simp only [instructionCalls, fold_append xs (fun j _ a b => instr_append j a b),
      fold_append ys (fun j _ a b => instr_append j a b)]
  | call target => cases target <;> simp [instructionCalls]
  | _ => simp [instructionCalls]
termination_by sizeOf i
decreasing_by all_goals (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

private theorem helperAt_name (i : Nat) :
    (helperAt i).name = (helperMeta[i]?.getD default).1 := by
  rw [← helperMeta_eq, Array.getElem?_map]
  unfold helperAt
  cases generatedHelpers[i]? <;> rfl

private theorem generatedNames : generatedHelpers.map (·.name) = helperMeta.map Prod.fst := by
  rw [← helperMeta_eq, Array.map_map]
  rfl
private theorem planNames (kind : AbiKind) : (plannedModule kind).functions.map (·.name) =
    ((commonResult kind).functions.map (·.name)).push rewriteProbeName ++ helperMeta.map Prod.fst := by
  simp only [plannedModule, Array.map_append, Array.map_push, Array.map_map, generatedNames]
  rfl
private theorem planAllocator (kind : AbiKind) : ((plannedModule kind).functions.any (·.name == ResidentAllocator.allocateName)) = true := by
  simp only [nameScan (plannedModule kind).functions, planNames]
  cbv

private theorem planRecycle (kind : AbiKind) : ((plannedModule kind).functions.any (·.name == ResidentAllocator.recycleName)) = true := by
  simp only [nameScan (plannedModule kind).functions, planNames]
  cbv

private theorem planNumeric (kind : AbiKind) : ∀ n ∈ #[ResidentNumeric.validateNaturalName,
      ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName], (plannedModule kind).functions.any (·.name == n) := by
  apply Array.all_eq_true'.mp
  simp only [nameScan (plannedModule kind).functions, planNames]
  cbv

private theorem planOwnership (kind : AbiKind) : ∀ n ∈ #[ResidentReferenceCount.incrementOnceName,
      ResidentRelease.decrementOnceName], (plannedModule kind).functions.any (·.name == n) := by
  apply Array.all_eq_true'.mp
  simp only [nameScan (plannedModule kind).functions, planNames]
  cbv
private def fixedNamespace (name : Name) : Bool :=
  #[`UInt8, `UInt16, `UInt32, `UInt64].contains name.getPrefix

private theorem fixedWidthAbsent (kind : AbiKind) : (ResidentFixedWidth.externalDeclarations.filter fun n =>
      (plannedModule kind).functions.any (·.name == n)) = #[] := by
  have required : ResidentFixedWidth.externalDeclarations.all fixedNamespace = true := by cbv
  have excluded : ((plannedModule kind).functions.map (·.name)).all (fun n => !fixedNamespace n) = true := by
    rw [planNames]
    cbv
  apply Array.filter_eq_empty_iff.mpr
  intro name member
  rw [nameScan]
  cases hit : ((plannedModule kind).functions.map (·.name)).any (· == name) with
  | false => simp
  | true =>
    obtain ⟨n, present, same⟩ := Array.any_eq_true'.mp hit
    have eq : n = name := eq_of_beq same
    subst name
    have pos := Array.all_eq_true'.mp required n member
    have neg := Array.all_eq_true'.mp excluded n present
    simp [pos] at neg

end

set_option maxHeartbeats 1000000 in
set_option cbv.maxSteps 1500000 in
set_option maxRecDepth 8192 in
private theorem numericPlanSteps (kind : AbiKind) :
    applySteps false numericPrefix (planningView (commonResult kind)) =
      .ok (afterBigNumeric kind) := by
  have splitPrefix : numericPrefix =
      [.scalarBoxesAvailable, .numericAvailable, .bigNumeric] ++ numericSuffix := rfl
  rw [splitPrefix, applySteps_append]
  simp only [applySteps, scalarBoxes_noop, applySmallNumeric, applyBigNumeric,
    Bind.bind, Except.bind]
  rw [planned_eq]
  exact skippedNumericSteps _ rfl rfl (planCollected kind) rfl
    (planAllocator kind) (planRecycle kind) (planNumeric kind) (planOwnership kind)
    (fixedWidthAbsent kind)

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option cbv.maxSteps 2000000

private def recollect (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let ops := collectRuntimeOps m.functions
  { m with imports := ops.mapIdx Fir.Wasm.runtimeImport, runtimeOperations := ops }

set_option maxHeartbeats 600000 in
set_option cbv.maxSteps 1000000 in
private theorem materialCollected (kind : AbiKind) :
    collectRuntimeOps (materializedModule kind).functions = #[] := by cbv

section
attribute [local cbv_opaque] helperAt generatedHelpers collectRuntimeOps
attribute [local cbv_eval] packed_eq
set_option maxHeartbeats 1500000 in
set_option cbv.maxSteps 1200000 in
private theorem restorePlan (kind : AbiKind)
    (steps : applySteps false numericPrefix (planningView (commonResult kind)) = .ok (plannedModule kind)) :
    applyPersistentPlan numericPrefix.toArray (commonResult kind) = .ok (recollect (materializedModule kind)) := by
  unfold planningView planTargets at steps
  simp only [applyPersistentPlan]
  have pending : numericPrefix.toArray.isEmpty = false := rfl
  have fresh : ((commonResult kind).functions.any (·.name == rewriteProbeName)) = false := by cbv
  simp only [pending, fresh, Bool.false_eq_true, ↓reduceIte]
  erw [steps]
  simp only [Bind.bind, Except.bind]
  cbv
end

private theorem numericPlan_eq (kind : AbiKind) :
    applyPersistentPlan numericPrefix.toArray (commonResult kind) = .ok (numericResult kind) := by
  have steps := numericPlanSteps kind
  rw [planned_eq] at steps
  rw [restorePlan kind steps, materialized_eq]
  simp only [recollect, materialCollected]
  rfl

end

open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

private theorem tailCalls_noop_of_each (m : Fir.Wasm.Module)
    (none : ∀ f ∈ m.functions, containsDirectSelfTailCall f f.body = false) :
    applyStep false .directSelfTailCallsAvailable m = .ok m := by
  let step : Array Function × Nat → Function → Array Function × Nat :=
    fun (acc, count) f =>
      let (f, rewritten) := TailCall.rewriteFunction f
      (acc.push f, count + rewritten)
  have foldl (fs : List Function) (acc : Array Function) (count : Nat)
      (noTail : ∀ f ∈ fs, containsDirectSelfTailCall f f.body = false) :
      fs.foldl step (acc, count) = (acc ++ fs.toArray, count) := by
    induction fs generalizing acc with
    | nil => simp
    | cons f rest ih =>
      have unchanged : TailCall.rewriteFunction f = (f, 0) := by
        simp [TailCall.rewriteFunction, noTail f (List.mem_cons_self ..)]
      have next : step (acc, count) f = (acc.push f, count) := by
        simp [step, unchanged]
      simp only [List.foldl_cons, next,
        ih (acc.push f) (fun g member => noTail g (List.mem_cons_of_mem _ member))]
      congr 1
      simp only [← Array.toList_inj, Array.toList_append, Array.toList_push,
        List.append_assoc, List.singleton_append]
  have folded : m.functions.foldl step (#[], 0) = (m.functions, 0) := by
    rw [← Array.foldl_toList, foldl]
    · simp
    · exact fun f member => none f (Array.mem_toList_iff.mp member)
  simp only [applyStep, TailCall.eliminateDirectSelfCalls, Bool.false_eq_true, ↓reduceIte]
  erw [folded]
  cases m
  rfl

set_option maxHeartbeats 1500000 in
set_option cbv.maxSteps 2000000 in
set_option maxRecDepth 8192 in
private theorem tailCalls_noop (kind : AbiKind) :
    applyStep false .directSelfTailCallsAvailable (numericResult kind) =
      .ok (numericResult kind) := by
  rw [materialized_eq]
  apply tailCalls_noop_of_each
  have none : ((materializedModule kind).functions.all fun f =>
      !containsDirectSelfTailCall f f.body) = true := by cbv
  intro f member
  have absent := Array.all_eq_true'.mp none f member
  cases eq : containsDirectSelfTailCall f f.body <;> simp [eq] at absent ⊢

open private remapInstruction remapGlobalIndex remapFunction from Fir.Wasm.Emit.ResidentDeadCode

private theorem remapInstruction_empty (indices : Std.HashMap Name Nat) (i : Instruction) :
    remapInstruction #[] indices 0 0 i = .ok i := by
  fun_induction remapInstruction (#[] : Array Name) indices 0 0 i <;>
    try simp only [remapGlobalIndex, Nat.not_lt_zero, ↓reduceIte,
      Nat.zero_add, Nat.sub_zero, Bind.bind, Except.bind]
  all_goals
    first
    | rfl
    | (repeat' rw [mapM_ok_of_pointwise _ id _ ‹_›]
       simp only [List.map_id, pure, Except.pure])

private theorem remapFunction_empty (indices : Std.HashMap Name Nat) (f : Function) :
    remapFunction #[] indices 0 0 f = .ok f := by
  simp only [remapFunction, mapM_ok_of_pointwise _ id _ (fun i _ =>
    remapInstruction_empty indices i), List.map_id, Bind.bind, Except.bind, pure, Except.pure]

@[local cbv_eval] private theorem remapFunctions_empty (indices : Std.HashMap Name Nat)
    (functions : Array Function) :
    (functions.mapM (remapFunction #[] indices 0 0)) = .ok functions := by
  simp only [arrayMapM_ok_of_pointwise _ id _ (fun i _ =>
    remapFunction_empty indices i), Array.map_id]

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option cbv.maxSteps 2000000

open private reachableNames functionCalls from Fir.Wasm.Emit.ResidentDeadCode
private abbrev Graph := List (Name × List Name)

/-- Replay the linker traversal on a list of names so proof reduction can omit function bodies. -/
private def explore (graph : Graph) : Nat → List Name → List Name → Option (List Name)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, n :: rest, seen =>
    if seen.contains n then explore graph fuel rest seen
    else do explore graph fuel ((← graph.lookup n) ++ rest) (n :: seen)

private theorem moreCalls (f : Function) (pending : List Name) :
    functionCalls f pending = functionCalls f [] ++ pending := by
  simpa only [functionCalls, List.nil_append] using fold_append f.body (fun j _ => instr_append j) [] pending

private theorem explore_correct (graph : Graph) (fuel : Nat) (pending seen finalSeen : List Name)
    (functions : Std.HashMap Name Function) (imports visited : Std.HashSet Name)
    (visitedEq : ∀ n, visited.contains n = seen.contains n)
    (lookup : ∀ n, seen.contains n = false →
      (functions[n]?).map (fun f => functionCalls f []) = graph.lookup n)
    (ok : explore graph fuel pending seen = some finalSeen) :
    ∃ finalSet, reachableNames functions imports pending visited = .ok finalSet ∧
      ∀ n, finalSet.contains n = finalSeen.contains n := by
  induction fuel generalizing pending seen functions visited with
  | zero =>
    cases pending with
    | nil =>
      cases ok
      exact ⟨_, by rw [reachableNames.eq_def]; rfl, visitedEq⟩
    | cons => contradiction
  | succ fuel ih =>
    cases pending with
    | nil =>
      cases ok
      exact ⟨_, by rw [reachableNames.eq_def]; rfl, visitedEq⟩
    | cons n rest =>
      rw [explore] at ok
      rw [reachableNames.eq_def]
      dsimp only
      rw [visitedEq]
      split at ok
      next already =>
        simp only [already, ↓reduceIte]
        exact ih rest seen functions visited visitedEq lookup ok
      next fresh =>
        have fresh' : seen.contains n = false := Bool.eq_false_iff.mpr fresh
        simp only [fresh', Bool.false_eq_true, ↓reduceIte]
        have value := lookup n fresh'
        cases found : functions[n]? with
        | none =>
          simp only [found, Option.map_none] at value
          simp [← value] at ok
        | some f =>
          simp only [found, Option.map_some] at value
          simp only [← value, Bind.bind, Option.bind] at ok
          dsimp only
          rw [moreCalls]
          apply ih _ (n :: seen) _ _ _ _ ok
          · intro a
            by_cases e : n = a
            · simp [e]
            · have no : (n == a) = false := beq_eq_false_iff_ne.mpr e
              simp [Std.HashSet.contains_insert, no, visitedEq, Ne.symm e]
          · intro a absent
            simp only [List.contains_cons, Bool.or_eq_false_iff] at absent
            have prior := absent.2
            have ne : n ≠ a := by
              intro e
              subst a
              simp at absent
            rw [Std.HashMap.getElem?_erase]
            simp [ne, lookup a prior]

private def callMap (fs : Array Function) : Std.HashMap Name Function :=
  fs.foldl (fun acc f => acc.insert f.name f) (Std.HashMap.emptyWithCapacity fs.size)

private def callGraph (fs : Array Function) : Graph :=
  fs.toList.foldl (fun acc f => (f.name, functionCalls f []) :: acc) []

private theorem mapLookup (fs : Array Function) (a : Name) :
    ((callMap fs)[a]?).map (fun f => functionCalls f []) = (callGraph fs).lookup a := by
  have folded (xs : List Function) (m : Std.HashMap Name Function) (g : Graph)
      (h : ∀ a, (m[a]?).map (fun f => functionCalls f []) = g.lookup a) :
      ∀ a, ((xs.foldl (fun (t : Std.HashMap Name Function) f => t.insert f.name f) m)[a]?).map
          (fun f => functionCalls f []) =
        (xs.foldl (fun (t : Graph) f => (f.name, functionCalls f []) :: t) g).lookup a := by
    induction xs generalizing m g with
    | nil => exact h
    | cons f xs ih =>
      simp only [List.foldl_cons]
      apply ih
      intro k
      simp only [Std.HashMap.getElem?_insert, List.lookup_cons]
      by_cases eq : f.name = k
      · simp [eq]
      · have no : (k == f.name) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
        simp [eq, no, h]
  simp only [callMap, callGraph, ← Array.foldl_toList]
  exact folded _ _ _ (by simp) _
/-- The entry contributes the calls in the Nat.add rewrite. The remaining rows come from the resident helpers. -/
private def concreteGraph : Graph := by
  run_tac
    let headers := ResidentAllocator.functions 0 ++ #[incrementOnceFunction,
      ResidentRelease.releaseHeaderFunction, (ResidentRelease.decrementOnceFunction #[] true).toOption.getD default]
    let entry : Function := { name := ``sourceNatAdd, params := #[], locals := #[], results := #[], body := addRule.body }
    let rows := (#[entry] ++ headers).map (fun f => (f.name, functionCalls f [])) ++ helperMeta
    (← Lean.Elab.Tactic.getMainGoal).assign (toExpr rows.toList.reverse)

private def publicNames : Array Name := #[``sourceNatAdd] ++ ResidentLinker.allocatorExports

private def visitedNames : List Name := by
  run_tac
    let some names := explore concreteGraph 500 publicNames.toList [] | throwError "incomplete function graph"
    (← Lean.Elab.Tactic.getMainGoal).assign (toExpr names)

private theorem graphEq (kind : AbiKind) : callGraph (materializedModule kind).functions = concreteGraph := by
  cbv

private theorem concreteReach : explore concreteGraph 500 publicNames.toList [] = some visitedNames := by cbv

private theorem publicPresent : publicNames.all (fun n => (concreteGraph.lookup n).isSome) = true := by cbv

private theorem reached (kind : AbiKind) (imports visited : Std.HashSet Name)
    (empty : ∀ n, visited.contains n = false) :
    ∃ finalSet, reachableNames (callMap (materializedModule kind).functions) imports publicNames.toList visited =
      .ok finalSet ∧ ∀ n, finalSet.contains n = visitedNames.contains n :=
  explore_correct concreteGraph 500 _ [] visitedNames _ imports visited empty
    (fun n _ => (mapLookup _ n).trans (congrArg (List.lookup n) (graphEq kind))) concreteReach

private theorem hasRoot (kind : AbiKind) (name : Name) (h : name ∈ publicNames) :
    (callMap (materializedModule kind).functions).contains name = true := by
  have look := mapLookup (materializedModule kind).functions name
  rw [graphEq] at look
  have ok := Array.all_eq_true'.mp publicPresent name h
  rw [← look, Option.isSome_map] at ok
  simpa using ok
private theorem pruneGraph (m : Fir.Wasm.Module) (exports : Array Name) (seen : List Name)
    (imports : m.imports = #[]) (inits : m.initializers = #[])
    (published : ∀ n ∈ exports, m.exports.contains n = true)
    (roots : ∀ n ∈ exports, (callMap m.functions).contains n = true)
    (reach : ∀ (i v : Std.HashSet Name), (∀ n, v.contains n = false) →
      ∃ s, reachableNames (callMap m.functions) i exports.toList v = .ok s ∧
        ∀ n, s.contains n = seen.contains n) :
    ResidentDeadCode.pruneToExports m exports false =
      .ok (recollect { m with functions := m.functions.filter (fun f => seen.contains f.name), exports }) := by
  let check (p : Name → Bool) (err : Name → ResidentDeadCode.PruneError)
      (h : ∀ n ∈ exports, p n = true) :
      (forIn exports () fun n _ => do
        unless p n do throw (err n)
        pure (ForInStep.yield ())) = (Except.ok () : Except ResidentDeadCode.PruneError PUnit) := by
    apply forIn_ok_of_yield
    intro n hn
    simp [h n hn, pure, Except.pure]
  unfold ResidentDeadCode.pruneToExports
  rw [check _ _ published]
  simp only [Bind.bind, Except.bind]
  unfold ResidentDeadCode.prune
  simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
  erw [check _ _ roots]
  obtain ⟨s, good, membership⟩ := reach _ (Std.HashSet.emptyWithCapacity _) (by simp)
  erw [good]
  simp only [imports, inits, Array.filter_empty, membership]
  simp [Module.cacheGlobalKinds, recollect]
  rw [remapFunctions_empty]
private def retainedPacked : Array Function :=
  #[ResidentAllocator.frontierFunction 0, ResidentAllocator.setFrontierFunction 0,
    ResidentAllocator.rewindFunction 0, ResidentAllocator.allocateFunction 0] ++
    #[0, 9, 11, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42, 43, 47, 48, 62].map helperAt
private theorem retainedPacked_eq : retainedPacked = retainedHelpers := by cbv
section
attribute [local cbv_opaque] helperAt generatedHelpers collectRuntimeOps
attribute [local cbv_eval] packed_eq helperAt_name

private theorem keptRows (kind : AbiKind) :
    (materializedModule kind).functions.filter (fun f => visitedNames.contains f.name) =
      #[linkedEntry kind] ++ retainedPacked := by cbv
end
private theorem linkedCollected (kind : AbiKind) :
    collectRuntimeOps (linkedCandidate kind).functions = #[] := by cbv

private theorem published (kind : AbiKind) :
    ∀ n ∈ publicNames, (materializedModule kind).exports.contains n = true := by
  apply Array.all_eq_true'.mp
  cbv
private theorem pruned_eq (kind : AbiKind) :
    ResidentDeadCode.pruneToExports (numericResult kind)
      (#[``sourceNatAdd] ++ ResidentLinker.allocatorExports) false = .ok (linkedCandidate kind) := by
  rw [materialized_eq]
  change ResidentDeadCode.pruneToExports _ publicNames false = _
  rw [pruneGraph _ _ visitedNames rfl rfl (published kind) (hasRoot kind) (reached kind),
    keptRows, retainedPacked_eq]
  change Except.ok (recollect (linkedCandidate kind)) = _
  simp only [recollect, linkedCollected]
  rfl

end

private theorem queues (kind : AbiKind) :
    applyStepsPlanned (natAddResidentPolicy (symbolicNatAdd kind)).steps.toList
      #[] (symbolicNatAdd kind) =
      (do
        let common ← applyPersistentPlan commonPrefix.toArray (symbolicNatAdd kind)
        let cached ← applyStep false .cacheSets common
        let numeric ← applyPersistentPlan numericPrefix.toArray cached
        let tailed ← applyStep false .directSelfTailCallsAvailable numeric
        return tailed) := by
  rw [policySteps]
  have noPending (m : Fir.Wasm.Module) : applyPersistentPlan #[] m = .ok m := rfl
  have bindOk (r : Except linkError Fir.Wasm.Module) :
      (r >>= fun m => Except.ok m) = r := by cases r <;> rfl
  simp only [commonPrefix, numericPrefix, List.cons_append, List.nil_append,
    applyStepsPlanned, requiresMaterializedBodies, Bool.false_eq_true, ↓reduceIte,
    noPending, bindOk]
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private theorem policyValid (kind : AbiKind) :
    validatePolicy (natAddResidentPolicy (symbolicNatAdd kind)) = .ok () := by
  cbv

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem registryValid (kind : AbiKind) :
    ResidentCallSite.validateRewrites
      (availableCallSiteRewrites (natAddResidentPolicy (symbolicNatAdd kind)).steps
        (symbolicNatAdd kind)) (symbolicNatAdd kind) = .ok () := by
  cbv

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem refinedInput (kind : AbiKind) :
    ResidentRelease.specializeCheckedDecrements {
      symbolicNatAdd kind with
      functions := (symbolicNatAdd kind).functions.map
        (ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites (natAddResidentPolicy (symbolicNatAdd kind)).steps
            (symbolicNatAdd kind))) } = symbolicNatAdd kind := by
  cbv

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem linkedShape (kind : AbiKind) :
    validateModuleShape (linkedCandidate kind) = .ok () := by
  cbv

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option cbv.maxSteps 2000000

/- Quote the executable adapter output as constructor data. The row equations and layout equality
   below certify this witness against the production adapter. -/
open Lean.Elab Lean.Elab.Tactic in
set_option maxRecDepth 8192 in
private def observedWasm : Wasm.Module := by
  run_tac
    let program ← Fir.Compiler.Lcnf.Reify.readDefinition ``natAddProgram
    let .ok symbolic := lowerSupported program | throwError "lowering failed"
    let .ok linked := ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic |
      throwError "linking failed"
    let .ok target := FirTalos.adapt linked | throwError "adaptation failed"
    let term ← ofExcept <| Parser.runParserCategory (← getEnv) `term
      ((repr target.wasmModule).pretty 1000000)
    let witness ← Term.elabTermEnsuringType term (mkConst ``Wasm.Module)
    Term.synthesizeSyntheticMVarsNoPostponing
    (← getMainGoal).assign (← instantiateMVars witness)

private theorem terminal_ret (m : Fir.Wasm.Module) (f : Function)
    (last : f.body.getLast? = some .ret) : FirTalos.functionTerminal m f = [] := by
  simp only [FirTalos.functionTerminal, last, ite_self]
  split <;> rfl

set_option maxHeartbeats 150000 in
set_option maxRecDepth 8192 in
private theorem entryInstructions (kind : AbiKind) :
    let cold : Wasm.Program := [.localGet 3, .localGet 4, .call 22, .localSet 6]
    FirTalos.instructions (linkedCandidate kind) (linkedEntry kind) [] (linkedEntry kind).body =
      .ok (natAddResidentEntry cold cold).body := by
  dsimp only
  cbv

private theorem entryPhysical (kind : AbiKind) (h : AbiKind.tobject.leanCompatible kind = true) :
    FirTalos.abiKind kind = .i32 := by cases kind <;> first | rfl | cases h

private theorem entryEquation (kind : AbiKind) (h : AbiKind.tobject.leanCompatible kind = true) :
    let cold : Wasm.Program := [.localGet 3, .localGet 4, .call 22, .localSet 6]
    FirTalos.function (linkedCandidate kind) (linkedEntry kind) =
      .ok (natAddResidentEntry cold cold) := by
  dsimp only
  rw [FirTalos.function, entryInstructions kind, terminal_ret _ _ (by rfl)]
  simp only [Bind.bind, Except.bind, List.append_nil, pure, Except.pure]
  congr 2
  change [FirTalos.abiKind kind] = [.i32]
  rw [entryPhysical kind h]

private theorem entryValid_object : validateFunction (linkedCandidate .object) (linkedEntry .object) = .ok () := by cbv
private theorem entryValid_tagged : validateFunction (linkedCandidate .tagged) (linkedEntry .tagged) = .ok () := by cbv
private theorem entryValid_tobject : validateFunction (linkedCandidate .tobject) (linkedEntry .tobject) = .ok () := by cbv
private theorem entryValid (kind : AbiKind) (h : AbiKind.tobject.leanCompatible kind = true) :
    validateFunction (linkedCandidate kind) (linkedEntry kind) = .ok () := by
  have kinds : kind = .object ∨ kind = .tagged ∨ kind = .tobject := by
    cases kind <;> simp_all (config := { decide := true })
  rcases kinds with rfl | rfl | rfl
  · exact entryValid_object
  · exact entryValid_tagged
  · exact entryValid_tobject

private def CheckedRow (m : Fir.Wasm.Module) (f : Function) (g : Wasm.Function) : Prop :=
  validateFunction m f = .ok () ∧ FirTalos.function m f = .ok g

private theorem checkedRow1 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentAllocator.frontierFunction 0) (observedWasm.funcs[1]!) := by
  constructor <;> cbv

private theorem checkedRow2 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentAllocator.setFrontierFunction 0) (observedWasm.funcs[2]!) := by
  constructor <;> cbv

private theorem checkedRow3 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentAllocator.rewindFunction 0) (observedWasm.funcs[3]!) := by
  constructor <;> cbv

private theorem checkedRow4 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentAllocator.allocateFunction 0) (observedWasm.funcs[4]!) := by
  constructor <;> cbv

private theorem checkedRow5 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentNumeric.allocateOneLimbFunction) (observedWasm.funcs[5]!) := by
  constructor <;> cbv

private theorem checkedRow6 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentNumeric.makeNaturalFunction) (observedWasm.funcs[6]!) := by
  constructor <;> cbv

private theorem checkedRow7 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentNumeric.naturalSumFunction) (observedWasm.funcs[7]!) := by
  constructor <;> cbv

private theorem checkedRow8 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.validateCommonFunction) (observedWasm.funcs[8]!) := by
  constructor <;> cbv

private theorem checkedRow9 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.naturalCountFunction) (observedWasm.funcs[9]!) := by
  constructor <;> cbv

private theorem checkedRow10 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.naturalLowFunction) (observedWasm.funcs[10]!) := by
  constructor <;> cbv

private theorem checkedRow11 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.naturalHighFunction) (observedWasm.funcs[11]!) := by
  constructor <;> cbv

private theorem checkedRow12 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.validateNaturalFunction) (observedWasm.funcs[12]!) := by
  constructor <;> cbv

private theorem checkedRow13 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.integerCountFunction) (observedWasm.funcs[13]!) := by
  constructor <;> cbv

private theorem checkedRow14 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.integerLowFunction) (observedWasm.funcs[14]!) := by
  constructor <;> cbv

private theorem checkedRow15 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.integerHighFunction) (observedWasm.funcs[15]!) := by
  constructor <;> cbv

private theorem checkedRow16 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.magnitudeCountFunction) (observedWasm.funcs[16]!) := by
  constructor <;> cbv

private theorem checkedRow17 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.magnitudeLowFunction) (observedWasm.funcs[17]!) := by
  constructor <;> cbv

private theorem checkedRow18 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.magnitudeHighFunction) (observedWasm.funcs[18]!) := by
  constructor <;> cbv

private theorem checkedRow19 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.allocateFunction) (observedWasm.funcs[19]!) := by
  constructor <;> cbv

private theorem checkedRow20 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.sumCarryFromFunction) (observedWasm.funcs[20]!) := by
  constructor <;> cbv

private theorem checkedRow21 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.writeSumFromFunction) (observedWasm.funcs[21]!) := by
  constructor <;> cbv

private theorem checkedRow22 (kind : AbiKind) :
    CheckedRow (linkedCandidate kind) (ResidentBigNumeric.natAddFunction) (observedWasm.funcs[22]!) := by
  constructor <;> cbv

private theorem checkedRows (kind : AbiKind) (h : AbiKind.tobject.leanCompatible kind = true) :
    List.Forall₂ (CheckedRow (linkedCandidate kind))
      (linkedCandidate kind).functions.toList observedWasm.funcs := by
  have rows : (linkedCandidate kind).functions.toList = linkedEntry kind :: retainedHelpers.toList := by
    simp [linkedCandidate]
  rw [rows]
  have observed : observedWasm.funcs =
      [observedWasm.funcs[0]!, observedWasm.funcs[1]!, observedWasm.funcs[2]!, observedWasm.funcs[3]!,
       observedWasm.funcs[4]!, observedWasm.funcs[5]!, observedWasm.funcs[6]!, observedWasm.funcs[7]!,
       observedWasm.funcs[8]!, observedWasm.funcs[9]!, observedWasm.funcs[10]!, observedWasm.funcs[11]!,
       observedWasm.funcs[12]!, observedWasm.funcs[13]!, observedWasm.funcs[14]!, observedWasm.funcs[15]!,
       observedWasm.funcs[16]!, observedWasm.funcs[17]!, observedWasm.funcs[18]!, observedWasm.funcs[19]!,
       observedWasm.funcs[20]!, observedWasm.funcs[21]!, observedWasm.funcs[22]!] := by rfl
  rw [observed]
  refine .cons ⟨entryValid kind h, entryEquation kind h⟩ ?_
  simp only [retainedHelpers, List.toList_toArray]
  refine .cons (checkedRow1 kind) ?_
  refine .cons (checkedRow2 kind) ?_
  refine .cons (checkedRow3 kind) ?_
  refine .cons (checkedRow4 kind) ?_
  refine .cons (checkedRow5 kind) ?_
  refine .cons (checkedRow6 kind) ?_
  refine .cons (checkedRow7 kind) ?_
  refine .cons (checkedRow8 kind) ?_
  refine .cons (checkedRow9 kind) ?_
  refine .cons (checkedRow10 kind) ?_
  refine .cons (checkedRow11 kind) ?_
  refine .cons (checkedRow12 kind) ?_
  refine .cons (checkedRow13 kind) ?_
  refine .cons (checkedRow14 kind) ?_
  refine .cons (checkedRow15 kind) ?_
  refine .cons (checkedRow16 kind) ?_
  refine .cons (checkedRow17 kind) ?_
  refine .cons (checkedRow18 kind) ?_
  refine .cons (checkedRow19 kind) ?_
  refine .cons (checkedRow20 kind) ?_
  refine .cons (checkedRow21 kind) ?_
  refine .cons (checkedRow22 kind) ?_
  exact .nil

private theorem validRows {m : Fir.Wasm.Module} {fs : List Function} {gs : List Wasm.Function}
    (rows : List.Forall₂ (CheckedRow m) fs gs) :
    fs.forM (validateFunction m) = .ok () ∧ fs.mapM (FirTalos.function m) = .ok gs := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons row _ ih =>
    obtain ⟨valid, adapted⟩ := row
    obtain ⟨restValid, restAdapted⟩ := ih
    simp only [List.forM_eq_forM, List.forM_cons, List.mapM_cons, valid, adapted,
      Bind.bind, Except.bind, pure, Except.pure]
    exact ⟨restValid, by rw [restAdapted]⟩

open private validateModuleShapeWithIndex validateLazyCacheInitializers validateFunctionWithIndex from Fir.Wasm.Validate
private theorem arrayForM {α ε : Type} (fs : Array α) (f : α → Except ε PUnit) :
    fs.forM f = fs.toList.forM f := by
  obtain ⟨l⟩ := fs
  rw [Array.forM_eq_forM, List.forM_toArray]

private theorem moduleValidOfRows (m : Fir.Wasm.Module)
    (shape : validateModuleShape m = .ok ())
    (cache : validateLazyCacheInitializers m = .ok ())
    (rows : m.functions.toList.forM (validateFunction m) = .ok ()) :
    validateModule m = .ok () := by
  unfold validateModuleShape at shape
  simp only [validateModule, shape, cache, Bind.bind, Except.bind]
  exact (arrayForM m.functions (validateFunction m)).trans rows

private theorem linkedValid (kind : AbiKind) (h : AbiKind.tobject.leanCompatible kind = true) :
    validateModule (linkedCandidate kind) = .ok () :=
  moduleValidOfRows _ (linkedShape kind) (by cbv) (validRows (checkedRows kind h)).1

private noncomputable def targetLayout (kind : AbiKind) : Wasm.Module :=
  let m := linkedCandidate kind
  { funcs := observedWasm.funcs
    imports := m.imports.toList.map FirTalos.importDecl
    exports := m.exports.toList.filterMap fun name =>
      (m.functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := m.imports.size + index }
    memory := m.memory.map fun memory =>
      { pagesMin := memory.pagesMin, pagesMax := memory.pagesMax }
    memoryExports := m.memory.toList.filterMap fun memory =>
      memory.exportName.map fun name => (name, 0)
    globals := FirTalos.globalDecls m }

private theorem layoutEq (kind : AbiKind) : targetLayout kind = observedWasm := by
  cbv

private theorem targetValid : observedWasm.validate = .ok () := by cbv

private theorem linkedAdapted (kind : AbiKind) (h : AbiKind.tobject.leanCompatible kind = true) :
    ∃ target, FirTalos.adapt (linkedCandidate kind) = .ok target ∧ target.wasmModule = observedWasm := by
  have mapped := (validRows (checkedRows kind h)).2
  simp only [FirTalos.adapt, linkedValid kind h, mapped, pure, Except.pure, Bind.bind, Except.bind]
  have layout := layoutEq kind
  unfold targetLayout at layout
  rw [layout, targetValid]
  exact ⟨_, rfl, rfl⟩

private theorem linkedEntryFound :
    ∃ nonImmediate overflow,
      observedWasm.findExport natAddDeclaration.name.toString = some 0 ∧
      observedWasm.funcs[0]? = some (natAddResidentEntry nonImmediate overflow) := by
  let cold : Wasm.Program := [.localGet 3, .localGet 4, .call 22, .localSet 6]
  exact ⟨cold, cold, by cbv, by cbv⟩

end

open private checkPostconditions from Fir.Wasm.Emit.ResidentLinker

private theorem closedPostconditions (kind : AbiKind)
    (compatible : AbiKind.tobject.leanCompatible kind = true) :
    checkPostconditions (natAddResidentPolicy (symbolicNatAdd kind)) (linkedCandidate kind) =
      .ok () := by
  simp only [checkPostconditions, linkedValid kind compatible]
  cbv

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem linkedByProduction (kind : AbiKind)
    (compatible : AbiKind.tobject.leanCompatible kind = true)
    (valid : validateModule (symbolicNatAdd kind) = .ok ()) :
    ResidentLinker.linkModule (natAddResidentPolicy (symbolicNatAdd kind)) (symbolicNatAdd kind) =
      .ok (linkedCandidate kind) := by
  have releases : ((natAddResidentPolicy (symbolicNatAdd kind)).steps.contains .releases) =
      true := by cbv
  have planned : (natAddResidentPolicy (symbolicNatAdd kind)).validateEachStep = false := rfl
  have publicExports : (natAddResidentPolicy (symbolicNatAdd kind)).publicExports =
      some (#[``sourceNatAdd] ++ ResidentLinker.allocatorExports) := rfl
  have cache : applyStep false .cacheSets (commonResult kind) = .ok (commonResult kind) :=
    cacheStep_noop _ rfl rfl
  simp only [ResidentLinker.linkModule, policyValid, valid, registryValid, releases, ↓reduceIte,
    refinedInput, planned, Bool.false_eq_true, queues, publicExports, commonPlan_eq, cache,
    numericPlan_eq, tailCalls_noop, transform, pruned_eq, closedPostconditions kind compatible,
    Bind.bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem closedPipeline : ∃ symbolic linked target entry nonImmediate overflow,
    lowerSupported natAddProgram = .ok symbolic ∧
    ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
    FirTalos.adapt linked = .ok target ∧
    target.wasmModule.findExport natAddDeclaration.name.toString = some entry ∧
    target.wasmModule.funcs[entry]? = some (natAddResidentEntry nonImmediate overflow) := by
  obtain ⟨kind, compatible, lowered, valid⟩ := validated_symbolicNatAdd
  obtain ⟨target, adapted, layout⟩ := linkedAdapted kind compatible
  obtain ⟨nonImmediate, overflow, exported, found⟩ := linkedEntryFound
  exact ⟨_, _, target, 0, nonImmediate, overflow, lowered,
    linkedByProduction kind compatible valid, adapted, layout ▸ exported, layout ▸ found⟩


end

private theorem preservationOfClosedPipeline
    (closed : ∃ symbolic linked target entry nonImmediate overflow,
      lowerSupported natAddProgram = .ok symbolic ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      FirTalos.adapt linked = .ok target ∧
      target.wasmModule.findExport natAddDeclaration.name.toString = some entry ∧
      target.wasmModule.funcs[entry]? = some (natAddResidentEntry nonImmediate overflow)) :
    ∃ symbolic linked target entry,
      lowerSupported natAddProgram = .ok symbolic ∧
      validateModule symbolic = .ok () ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      validateModule linked = .ok () ∧
      linked.imports = #[] ∧
      FirTalos.adapt linked = .ok target ∧
      target.wasmModule.imports = [] ∧
      target.wasmModule.findExport natAddDeclaration.name.toString = some entry ∧
      ∀ (runtime : RuntimeState) (left right : Nat) (sumFits : left + right ≤ 2147483647)
        (observation : Observation) (value : Value),
        ExecEvaluates validationExternals
          (initialState natAddProgram natAddDeclaration.name
            #[natAddTaggedValue left, natAddTaggedValue right] runtime) observation →
        observation.outcome = .returned value →
        value = natAddTaggedValue (left + right) ∧ observation.heap = runtime.heap ∧
        Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) target.wasmModule entry
          (FirTalos.Concrete.initialStore linked target.wasmModule)
          [natAddImmediateWord right (by change right ≤ 2147483647; omega),
            natAddImmediateWord left (by change left ≤ 2147483647; omega)]
          (fun final values =>
            final = FirTalos.Concrete.initialStore linked target.wasmModule ∧
            values = [natAddImmediateWord (left + right) sumFits]) := by
  obtain ⟨symbolic, linked, target, entry, nonImmediate, overflow, lowered,
    linkedOk, adapted, exported, found⟩ := closed
  obtain ⟨linkedValid, emptySymbolicImports, _⟩ := natAddResidentLinkPostconditions linkedOk
  obtain ⟨_, _, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
  have emptyImports : target.wasmModule.imports = [] := by simp [layout, emptySymbolicImports]
  have symbolicValid :=
    (natAddValidateModuleIffCacheEmptyOfCanonicalAbi lowered abiKind?_tobject).2 natAddCacheEmpty
  refine ⟨symbolic, linked, target, entry, lowered, symbolicValid,
    linkedOk, linkedValid, emptySymbolicImports, adapted, emptyImports, exported, ?_⟩
  intro runtime left right sumFits observation value evaluated returned
  obtain ⟨_, _, _, _, valueEq, heapEq, actualEntry, actualExported, termination⟩ :=
    natAddResidentLinkedPreservation lowered linkedOk adapted
      ⟨entry, nonImmediate, overflow, exported, found⟩ runtime left right sumFits
      evaluated returned
  have sameEntry := Option.some.inj (actualExported.symm.trans exported)
  exact ⟨valueEq, heapEq, sameEntry ▸ termination⟩

private theorem twentyTwentyTwoOfClosedPipeline
    (closed : ∃ symbolic linked target entry nonImmediate overflow,
      lowerSupported natAddProgram = .ok symbolic ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      FirTalos.adapt linked = .ok target ∧
      target.wasmModule.findExport natAddDeclaration.name.toString = some entry ∧
      target.wasmModule.funcs[entry]? = some (natAddResidentEntry nonImmediate overflow)) :
    ∃ (linked : Fir.Wasm.Module) (target : FirTalos.AdaptedModule) (entry : Nat),
      target.wasmModule.imports = [] ∧
      target.wasmModule.findExport natAddDeclaration.name.toString = some entry ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) target.wasmModule entry
        (FirTalos.Concrete.initialStore linked target.wasmModule) [.i32 45, .i32 41]
        (fun final values =>
          final = FirTalos.Concrete.initialStore linked target.wasmModule ∧ values = [.i32 85]) := by
  obtain ⟨_, linked, target, entry, _, _, _, _, _, _, imports, exported, preserve⟩ :=
    preservationOfClosedPipeline closed
  obtain ⟨_, evaluated, returned, _⟩ := natAddResidentSourceObservation {} 20 22 (by decide)
  exact ⟨linked, target, entry, imports, exported, (preserve {} 20 22 (by decide) _ _ evaluated returned).2.2⟩

/-- Production lowering, linking, and adaptation preserve immediate Nat addition. -/
theorem natAddResidentLinkedPreservation_unconditional :
    ∃ symbolic linked target entry,
      lowerSupported natAddProgram = .ok symbolic ∧
      validateModule symbolic = .ok () ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      validateModule linked = .ok () ∧
      linked.imports = #[] ∧
      FirTalos.adapt linked = .ok target ∧
      target.wasmModule.imports = [] ∧
      target.wasmModule.findExport natAddDeclaration.name.toString = some entry ∧
      ∀ (runtime : RuntimeState) (left right : Nat) (sumFits : left + right ≤ 2147483647)
        (observation : Observation) (value : Value),
        ExecEvaluates validationExternals
          (initialState natAddProgram natAddDeclaration.name
            #[natAddTaggedValue left, natAddTaggedValue right] runtime) observation →
        observation.outcome = .returned value →
        value = natAddTaggedValue (left + right) ∧ observation.heap = runtime.heap ∧
        Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) target.wasmModule entry
          (FirTalos.Concrete.initialStore linked target.wasmModule)
          [natAddImmediateWord right (by change right ≤ 2147483647; omega),
            natAddImmediateWord left (by change left ≤ 2147483647; omega)]
          (fun final values =>
            final = FirTalos.Concrete.initialStore linked target.wasmModule ∧
            values = [natAddImmediateWord (left + right) sumFits]) :=
  preservationOfClosedPipeline closedPipeline

/-- The resident entry returns the tagged representation of 42 for 20 and 22. -/
theorem natAddResidentLinked_20_22_unconditional :
    ∃ (linked : Fir.Wasm.Module) (target : FirTalos.AdaptedModule) (entry : Nat),
      target.wasmModule.imports = [] ∧
      target.wasmModule.findExport natAddDeclaration.name.toString = some entry ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) target.wasmModule entry
        (FirTalos.Concrete.initialStore linked target.wasmModule) [.i32 45, .i32 41]
        (fun final values =>
          final = FirTalos.Concrete.initialStore linked target.wasmModule ∧ values = [.i32 85]) :=
  twentyTwentyTwoOfClosedPipeline closedPipeline

end FirBlueprint.Targets

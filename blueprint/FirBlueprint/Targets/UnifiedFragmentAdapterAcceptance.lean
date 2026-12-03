import FirBlueprint.Targets.UnifiedFragmentPhysicalAcceptance
import FirBlueprint.Targets.UnifiedFragmentValidationAcceptance

open Lean Fir.Wasm FirTalos FirTalos.Correctness FirTalos.Concrete
open FirBlueprint.Contracts.UnifiedFragment
open private FirBlueprint.Targets.CoreFragment.physicalSignatureAt FirBlueprint.Targets.CoreFragment.physicalSignature
  FirBlueprint.Targets.CoreFragment.numericNamedSlot FirBlueprint.Targets.CoreFragment.explicitTerminal
  from FirBlueprint.Targets.CoreFragmentAcceptance
open private FirBlueprint.Targets.ScalarFragment.scalarNumericSlot FirBlueprint.Targets.ScalarFragment.scalarPhysicalKind
  FirBlueprint.Targets.ScalarFragment.scalarPhysicalLanes FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix.cons FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix.nil
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix.append
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.get FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.set
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.const32 FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.const64
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.call FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.eq32
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.eq64 FirBlueprint.Targets.ScalarFragment.ScalarPhysicalBody.ret
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalBody.unreachable from FirBlueprint.Targets.ScalarFragmentUniversalLowering

namespace FirBlueprint.Targets.UnifiedFragment

open private liveStack from FirBlueprint.Targets.UnifiedFragmentSymbolicAcceptance
open private FirBlueprint.Targets.CoreFragment.terminalMarker from FirBlueprint.Targets.CoreFragmentAcceptance
open private corresponding from FirBlueprint.Targets.UnifiedFragmentValidationAcceptance
open private externalRows from FirBlueprint.Targets.UnifiedFragmentShapeAcceptance

local notation "signatureAt" => FirBlueprint.Targets.CoreFragment.physicalSignatureAt
local notation "physicalSig" => FirBlueprint.Targets.CoreFragment.physicalSignature
local notation "explicitEnd" => FirBlueprint.Targets.CoreFragment.explicitTerminal
local notation "prefixCons" => FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix.cons
local notation "prefixNil" => FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix.nil
local notation "stepGet" => FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.get
local notation "stepSet" => FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.set
local notation "step32" => FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.const32
local notation "step64" => FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.const64
local notation "stepEq32" => FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.eq32
local notation "stepEq64" => FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.eq64

private abbrev functionRows (fn : Fir.Wasm.Function) := (fn.params ++ fn.locals).toList
private abbrev Prefix (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function) :=
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix (signatureAt m) ((functionRows fn).map Prod.snd)

private def NumericCall (m : Fir.Wasm.Module) (target : CallTarget) (sig : Signature) :=
  ∃ i, callIndex? m target = some i ∧ signatureAt m i = some (physicalSig sig)

private structure CallsAt (p : Fir.LeanIR.ImpureProgram) (m : Fir.Wasm.Module) (tape : List Instruction) : Prop where
  named : ∀ {name sig}, CallTyping p (.declaration name) sig → NumericCall m (.declaration name) sig
  runtime : ∀ op ∈ tape.flatMap runtimeCalls, NumericCall m (.runtime op) op.signature

private theorem CallsAt.restrict {p m a b} (c : CallsAt p m a)
    (sub : ∀ op ∈ b.flatMap runtimeCalls, op ∈ a.flatMap runtimeCalls) : CallsAt p m b :=
  ⟨c.named, fun op h => c.runtime op (sub op h)⟩

private theorem moduleCalls {program entry m fn} (source : UnifiedProgram program entry) (mod : UnifiedModule program m)
    (lowered : lowerSupported program = .ok m) (member : fn ∈ m.functions) : CallsAt program m fn.body := by
  refine ⟨fun call => FirBlueprint.Targets.CoreFragment.numericNamedSlot (mod.namedSignature source lowered call), ?_⟩
  intro op used
  obtain ⟨_, imp⟩ := mod.runtimeRow member used
  let pred := fun row : Fir.Wasm.Import => row.operation? == some op
  have found := Array.findIdx?_eq_some_of_exists (p := pred)
    ⟨_, Array.mem_of_getElem? imp, by simp [pred, runtimeImport, Import.operation?]⟩
  let slot := m.imports.findIdx pred
  have tested := Array.of_findIdx?_eq_some found
  cases eq : m.imports[slot]? with
  | none =>
    have absent : m.imports[m.imports.findIdx pred]? = none := eq
    rw [absent] at tested
    cases tested
  | some row =>
    have select : row.operation? = some op := by
      have hit : m.imports[m.imports.findIdx pred]? = some row := eq
      rw [hit] at tested
      exact beq_iff_eq.mp (show pred row = true from tested)
    have good : row.signature = op.signature := by
      obtain ⟨exts, emitted, shape⟩ := mod.shape
      have mem := Array.mem_of_getElem? eq
      rw [congrArg Fir.Wasm.Module.imports shape] at mem
      rcases Array.mem_append.mp mem with runtime | external
      · obtain ⟨i, hi, rfl⟩ := Array.exists_of_mem_mapIdx runtime
        simp [runtimeImport, Import.operation?] at select
        simp [runtimeImport, select]
      · have rows := externalRows source emitted
        obtain ⟨d, _, e⟩ := corresponding (R := fun i d => externalImport d = .ok i) rows.flip
          (Array.mem_toList_iff.mpr external)
        simp [Import.operation?, (externalImport_metadata e).1] at select
    exact ⟨slot, by simpa [callIndex?, findImportTarget?, pred, slot] using found,
      by simp [FirBlueprint.Targets.CoreFragment.physicalSignatureAt, eq, good]⟩

private theorem localRead {m fn labels id k} (slot : findLocalKind? (functionRows fn) id = some k) :
    ∃ i, instruction m fn labels (.localGet id) = .ok (.localGet i) ∧ ((functionRows fn).map Prod.snd)[i]? = some k := by
  obtain ⟨i, n, k⟩ := FirBlueprint.Targets.ScalarFragment.scalarNumericSlot slot
  exact ⟨i, instruction_localGet (by simpa only [functionRows, Array.toList_append] using n), k⟩

private theorem localWrite {m fn labels id k} (slot : findLocalKind? (functionRows fn) id = some k) :
    ∃ i, instruction m fn labels (.localSet id) = .ok (.localSet i) ∧ ((functionRows fn).map Prod.snd)[i]? = some k := by
  obtain ⟨i, n, k⟩ := FirBlueprint.Targets.ScalarFragment.scalarNumericSlot slot
  exact ⟨i, instruction_localSet (by simpa only [functionRows, Array.toList_append] using n), k⟩

private theorem OperandTape.adapted {fn tape ks} (read : OperandTape (functionRows fn) tape ks)
    (m : Fir.Wasm.Module) (labels : LabelContext) (stack : List Wasm.ValueType) :
    ∃ out, instructions m fn labels tape = .ok out ∧ Prefix m fn stack ((ks.map FirTalos.abiKind).reverse ++ stack) out := by
  induction read generalizing stack with
  | nil => exact ⟨[], by simp [instructions, pure, Except.pure], prefixNil⟩
  | @erased tape ks _ ih =>
    obtain ⟨out, emit, typed⟩ := ih (.i32 :: stack)
    refine ⟨.const 0 :: out, by simp [instructions, instruction, emit, Bind.bind, Except.bind, pure, Except.pure], ?_⟩
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      show FirTalos.abiKind .erased = .i32 from rfl] using
      prefixCons (step32 0 stack) typed
  | @read id k tape ks slot _ ih =>
    obtain ⟨i, read, atSlot⟩ := localRead (m := m) (labels := labels) slot
    obtain ⟨out, emit, typed⟩ := ih (FirTalos.abiKind k :: stack)
    refine ⟨.localGet i :: out, by simp [instructions, read, emit, Bind.bind, Except.bind, pure, Except.pure], ?_⟩
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      prefixCons (stepGet atSlot) typed

private theorem ValueTyping.adapted {m fn p k tape} (value : ValueTyping p (functionRows fn) k tape)
    (calls : CallsAt p m tape) (labels : LabelContext) :
    ∃ out, instructions m fn labels tape = .ok out ∧ Prefix m fn [] [FirTalos.abiKind k] out := by
  cases value with
  | @const32 _ n width =>
    refine ⟨[.const n], by simp [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure], ?_⟩
    rw [FirTalos.abiKind, width]; exact prefixCons (step32 _ []) prefixNil
  | @const64 _ n width =>
    refine ⟨[.constI64 n], by simp [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure], ?_⟩
    rw [FirTalos.abiKind, width]; exact prefixCons (step64 _ []) prefixNil
  | @call reads args target sig k read typed fits one =>
    obtain ⟨argsOut, emit, vals⟩ := read.adapted m labels []
    have call : NumericCall m target sig := by
      cases typed with
      | named f ps rs => exact calls.named (.named f ps rs)
      | runtime op => exact calls.runtime _ (by simp [List.flatMap_append, runtimeCalls])
    obtain ⟨i, idx, signature⟩ := call
    have enc : instructions m fn labels [.call target] = .ok [.call i] := by
      simp [instructions, instruction_call idx, Bind.bind, Except.bind, pure, Except.pure]
    refine ⟨_, instructions_append_of_success emit enc, ?_⟩
    simp only [List.append_nil, FirBlueprint.Targets.ScalarFragment.scalarPhysicalLanes fits] at vals
    exact vals.append (prefixCons (FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.call (params := sig.params.toList) (by simpa [FirBlueprint.Targets.CoreFragment.physicalSignature, one] using signature)) prefixNil)

private theorem TransferTyping.adapted {fn reads writes} (pairs : TransferTyping (functionRows fn) reads writes)
    (m : Fir.Wasm.Module) (labels : LabelContext) (stack : List Wasm.ValueType) :
    ∃ out, instructions m fn labels (reads ++ writes) = .ok out ∧ Prefix m fn stack stack out := by
  induction pairs generalizing stack with
  | nil => exact ⟨[], by simp [instructions, pure, Except.pure], prefixNil⟩
  | @cons src dst k e reads writes read write fit _ ih =>
    obtain ⟨i, get, gi⟩ := localRead (m := m) (labels := labels) read
    obtain ⟨j, set, sj⟩ := localWrite (m := m) (labels := labels) write
    obtain ⟨out, emit, valid⟩ := ih (FirTalos.abiKind k :: stack)
    have store : instructions m fn labels [.localSet dst] = .ok [.localSet j] := by
      simp [instructions, set, Bind.bind, Except.bind, pure, Except.pure]
    have full := instructions_append_of_success emit store
    refine ⟨.localGet i :: (out ++ [.localSet j]), ?_, prefixCons (stepGet gi) (valid.append ?_)⟩
    · simp only [List.cons_append, ← List.append_assoc, instructions, get, full, Bind.bind, Except.bind, pure, Except.pure]
    · rw [FirBlueprint.Targets.ScalarFragment.scalarPhysicalKind fit]
      exact prefixCons (stepSet sj) prefixNil

private abbrev LabelsAt (labels : LabelContext) (ids : List FVarId) :=
  ∀ id ∈ ids, ∃ i < labels.length, findLabel? labels id = some i

private theorem anonymousLabel {labels ids} (h : LabelsAt labels ids) : LabelsAt (none :: labels) ids := by
  intro id mem
  obtain ⟨i, hi, found⟩ := h id mem
  exact ⟨i+1, by simpa using hi, by simp [findLabel?, found]⟩

private theorem namedLabel {labels ids} (h : LabelsAt labels ids) (label : FVarId) :
    LabelsAt (some label :: labels) (label :: ids) := by
  intro id mem
  by_cases eq : label.name = id.name
  · exact ⟨0, by simp, by simp [findLabel?, eq]⟩
  · have ne : label ≠ id := fun same => eq (congrArg FVarId.name same)
    obtain ⟨i, hi, found⟩ := h id ((List.mem_cons.mp mem).resolve_left ne.symm)
    exact ⟨i+1, by simpa using hi, by simp [findLabel?, eq, found]⟩

private theorem suffixEnd {p ls r ids tail} (typed : BodyTyping p ls r ids tail) (before : List Instruction) :
    explicitEnd (before ++ tail) = explicitEnd tail := by
  have nonempty : tail ≠ [] := by cases typed <;> simp [caseTagTest]
  cases h : tail.getLast? with
  | none => exact (nonempty (List.getLast?_eq_none_iff.mp h)).elim
  | some i => simp [FirBlueprint.Targets.CoreFragment.explicitTerminal, List.getLast?_append, h]

private theorem BodyTyping.adapted {p m fn result ids tape} (body : BodyTyping p (functionRows fn) result ids tape)
    (calls : CallsAt p m tape) (labels : LabelContext) (visible : LabelsAt labels ids) :
    ∃ out, instructions m fn labels tape = .ok out ∧
      PhysicalBody (signatureAt m) ((functionRows fn).map Prod.snd) result labels.length out (explicitEnd tape) := by
  induction body generalizing labels with
  | ret slot fits =>
    obtain ⟨i, get, gi⟩ := localRead (m := m) (labels := labels) slot
    refine ⟨[.localGet i, .ret], by simp [instructions, get, instruction, Bind.bind, Except.bind, pure, Except.pure],
      .plain (FirBlueprint.Targets.ScalarFragment.ScalarPhysicalBody.ret (p := [.localGet i]) ?_)⟩
    rw [← FirBlueprint.Targets.ScalarFragment.scalarPhysicalKind fits]
    exact prefixCons (stepGet gi) prefixNil
  | unreachable =>
    exact ⟨_, by simp [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure],
      .plain FirBlueprint.Targets.ScalarFragment.ScalarPhysicalBody.unreachable⟩
  | @letBind ids val k id tail value write body ih =>
    obtain ⟨out, hv, pv⟩ := value.adapted (calls.restrict (fun op h => by simp [List.flatMap_append, h])) labels
    obtain ⟨j, set, sj⟩ := localWrite (m := m) (labels := labels) write
    obtain ⟨rest, ht, pt⟩ := ih (calls.restrict (fun op h => by simp [List.flatMap_append, h])) labels visible
    have store : instructions m fn labels [.localSet id] = .ok [.localSet j] := by
      simp [instructions, set, Bind.bind, Except.bind, pure, Except.pure]
    exact ⟨_, instructions_append_of_success (instructions_append_of_success hv store) ht,
      (suffixEnd body _).symm ▸ PhysicalBody.letBind (pv.append (prefixCons (stepSet sj) prefixNil)) pt⟩
  | @effect ids id k op tail read fit sig body ih =>
    obtain ⟨i, get, gi⟩ := localRead (m := m) (labels := labels) read
    obtain ⟨j, idx, signature⟩ := calls.runtime op (by simp [runtimeCalls])
    obtain ⟨rest, ht, pt⟩ := ih (calls.restrict (fun o h => by simp [h])) labels visible
    have enc := instruction_call (source := fn) (labels := labels) idx
    refine ⟨.localGet i :: .call j :: rest, by simp [instructions, get, enc, ht, Bind.bind, Except.bind, pure, Except.pure],
      (suffixEnd body _).symm ▸ PhysicalBody.effect (p := [.localGet i]) ?_ ?_ pt⟩
    · have eq : FirTalos.abiKind k = .i32 := FirBlueprint.Targets.ScalarFragment.scalarPhysicalKind fit
      rw [← eq]; exact prefixCons (stepGet gi) prefixNil
    · rw [sig] at signature; exact signature
  | @jump ids label reads writes inScope args =>
    obtain ⟨out, ht, pt⟩ := args.adapted m labels []
    obtain ⟨i, hi, f⟩ := visible label inScope
    have br : instructions m fn labels [.br label] = .ok [.br i] := by
      simp [instructions, instruction_br f, Bind.bind, Except.bind, pure, Except.pure]
    refine ⟨_, instructions_append_of_success ht br, ?_⟩
    simpa [FirBlueprint.Targets.CoreFragment.explicitTerminal, List.getLast?_append] using PhysicalBody.jump (result := result) pt hi
  | @joinPoint ids label entry dest a b inner outer =>
    obtain ⟨e, he, pe⟩ := inner (calls.restrict (fun op h => by simp [runtimeCalls, h])) _ (namedLabel visible label)
    obtain ⟨t, ht, pt⟩ := outer (calls.restrict (fun op h => by simp [h])) labels visible
    have enc := instruction_block he
    refine ⟨.block 0 0 e :: t, ?_, (suffixEnd b _).symm ▸ PhysicalBody.joinPoint pe pt⟩
    simp [instructions, enc, ht, Bind.bind, Except.bind, pure, Except.pure]
  | @branch ids id k mode info yes no read selected _ _ iy ino =>
    obtain ⟨i, get, gi⟩ := localRead (m := m) (labels := labels) read
    obtain ⟨y, hy, py⟩ := iy (calls.restrict (fun op h => by simp [List.flatMap_append, runtimeCalls, h])) _
      (anonymousLabel visible)
    obtain ⟨n, hn, pn⟩ := ino (calls.restrict (fun op h => by simp [List.flatMap_append, runtimeCalls, h])) _
      (anonymousLabel visible)
    have arms := instruction_ifElse hy hn
    cases mode with
    | scalarUInt8 =>
      obtain rfl : k = .uint8 := by cases k <;> first | rfl | contradiction
      refine ⟨[.localGet i, .const (UInt32.ofNat info.cidx), .eq, .iff 0 0 y n], ?_,
        .branch (p := [_, _, _]) (prefixCons (stepGet gi) (prefixCons (step32 _ _) (prefixCons stepEq32 prefixNil))) py pn⟩
      simp [caseTagTest, caseTagEq, instructions, get, arms, instruction, Bind.bind, Except.bind, pure, Except.pure]
    | objectTag =>
      obtain ⟨j, idx, sig⟩ := calls.runtime .getTag (by simp [caseTagTest, runtimeCalls])
      have tag := instruction_call (source := fn) (labels := labels) idx
      have lane : FirTalos.abiKind k = .i32 := by cases k <;> first | rfl | contradiction
      have tagSig : signatureAt m j = some ⟨[FirTalos.abiKind k], [FirTalos.abiKind .uint64]⟩ := by
        rw [lane]; exact sig
      refine ⟨[.localGet i, .call j, .constI64 (UInt64.ofNat info.cidx), .eqI64, .iff 0 0 y n], ?_,
        .branch (p := [_, _, _, _]) (prefixCons (stepGet gi) (prefixCons (FirBlueprint.Targets.ScalarFragment.ScalarPhysicalStep.call (params := [k]) tagSig)
          (prefixCons (step64 _ _) (prefixCons stepEq64 prefixNil)))) py pn⟩
      simp [caseTagTest, caseTagEq, instructions, get, tag, arms, instruction, Bind.bind, Except.bind, pure, Except.pure]

structure AdaptedUnifiedFunction (symbolic : Fir.Wasm.Module) (fn : Function) (target : Wasm.Function) : Prop where
  signature : {params := target.params, results := target.results : Wasm.FuncType} =
    FirBlueprint.Targets.CoreFragment.physicalSignature fn.signature
  locals : target.params ++ target.locals = ((functionRows fn).map Prod.snd).map FirTalos.abiKind
  code : ∃ kind body ends, target.results = [FirTalos.abiKind kind] ∧
    PhysicalBody (FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) ((functionRows fn).map Prod.snd)
      kind 0 body ends ∧ target.body = body ++ FirBlueprint.Targets.CoreFragment.terminalMarker ends

private theorem adaptFunction (source : UnifiedProgram program entryName) (profile : UnifiedModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic)
    (fn : Function) (member : fn ∈ symbolic.functions) :
    ∃ target, FirTalos.function symbolic fn = .ok target ∧ AdaptedUnifiedFunction symbolic fn target := by
  have facts := profile.functionsTyped _ (Array.mem_toList_iff.mpr member)
  obtain ⟨kind, result, typed⟩ := facts.stack
  obtain ⟨body, adapted, valid⟩ := typed.adapted (moduleCalls source profile lowered member) [] (by simp [LabelsAt])
  let ctx : CheckContext := {module := symbolic, function := fn, locals := functionRows fn}
  have lookup : CallLookup program ctx fn.body := by
    refine ⟨fun call => profile.namedSignature source lowered call, ?_⟩
    intro op used
    obtain ⟨_, hit⟩ := profile.runtimeRow member used
    have present : symbolic.imports.any (·.key == .runtime op) = true := Array.any_eq_true'.mpr
      ⟨_, Array.mem_of_getElem? hit, by simp [runtimeImport]⟩
    change symbolic.callSignature? (.runtime op) = _
    simp [Module.callSignature?, present]
  obtain ⟨bs, checked, bound⟩ := typed.checked ctx (fun h => h) lookup result true (by intro id h; cases h)
  obtain rfl : bs = [] := List.eq_nil_iff_forall_not_mem.mpr fun id h => nomatch bound id h
  let ends := FirBlueprint.Targets.CoreFragment.explicitTerminal fn.body
  have terminal : FirTalos.functionTerminal symbolic fn = FirBlueprint.Targets.CoreFragment.terminalMarker ends := by
    unfold FirTalos.functionTerminal
    dsimp only
    simp only [ctx, functionRows, liveStack, ↓reduceIte] at checked
    rw [checked]
    unfold ends FirBlueprint.Targets.CoreFragment.terminalMarker FirBlueprint.Targets.CoreFragment.explicitTerminal
    cases fn.body.getLast? with
    | none => rfl
    | some i => cases i <;> rfl
  let target : Wasm.Function := {
    params := fn.params.toList.map fun row => FirTalos.abiKind row.2
    locals := fn.locals.toList.map fun row => FirTalos.abiKind row.2
    results := fn.results.toList.map FirTalos.abiKind
    body := body ++ FirBlueprint.Targets.CoreFragment.terminalMarker ends }
  exact ⟨target, by simp [FirTalos.function, adapted, terminal, target, Bind.bind, Except.bind, pure, Except.pure],
    by simp [target, FirBlueprint.Targets.CoreFragment.physicalSignature, Function.signature, List.map_map, Function.comp_def],
    by simp [target, functionRows, List.map_map, Function.comp_def], kind, body, ends,
    by simp [target, result], valid, rfl⟩

theorem unifiedAdaptedFunctions (source : UnifiedProgram program entryName) (profile : UnifiedModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic) :
    ∃ fns, symbolic.functions.toList.mapM (FirTalos.function symbolic) = .ok fns ∧
      List.Forall₂ (AdaptedUnifiedFunction symbolic) symbolic.functions.toList fns := by
  have go (fns : List Function) (mem : ∀ fn ∈ fns, fn ∈ symbolic.functions) :
      ∃ target, fns.mapM (FirTalos.function symbolic) = .ok target ∧
        List.Forall₂ (AdaptedUnifiedFunction symbolic) fns target := by
    induction fns with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons hd tl ih =>
      obtain ⟨f, adapted, verified⟩ := adaptFunction source profile lowered hd (mem hd (by simp))
      obtain ⟨fs, rest, others⟩ := ih fun f member => mem f (List.mem_cons_of_mem _ member)
      exact ⟨f :: fs, by simp [adapted, rest, Bind.bind, Except.bind, pure, Except.pure], .cons verified others⟩
  exact go _ fun fn h => Array.mem_toList_iff.mp h

end FirBlueprint.Targets.UnifiedFragment

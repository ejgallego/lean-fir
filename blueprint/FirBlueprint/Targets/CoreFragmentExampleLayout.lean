import FirBlueprint.Targets.BinaryNaturalRequest
import FirBlueprint.Targets.CoreFragmentAcceptance

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open private resolveImports from FirTalos.ConcreteResolver
open private importedRuntime linkedRuntimeSignature indexDeclarationLookup coreBodyChecked
  explicitTerminal terminalMarker from FirBlueprint.Targets.CoreFragmentAcceptance
open private obj param bind declaration ctor makePairName from FirBlueprint.Targets.CoreFragmentAcceptance
open FirBlueprint.Contracts.CoreFragment
open private parameterABI parameterRows compileNamedArgs coreResultKind externalResultKind validateCoreSupported
  loweredExternals from FirBlueprint.Targets.CoreFragmentLowering

/-! Exact production layout for the two Tier 2 execution examples.
The selector for straight-line result kinds is opaque to the kernel. All
of its object-family results have the same physical lane. -/

namespace FirBlueprint.Targets.CoreFragment.Examples

set_option maxRecDepth 4096

private def bodyOf (decl : LCNF.Decl .impure) : LCNF.Code .impure :=
  match decl.value with
  | .code b => b
  | .extern _ => .unreach LCNF.ImpureType.tobject

private def rows (names : List Name) : LocalKinds := names.map fun n => (⟨n⟩, .tobject)
private def entryDecl := optionPairProgram.decls[0]
private def pairDecl := optionPairProgram.decls[1]
private theorem optionCore : CoreProgram optionPairProgram optionPairEntry := by decide +kernel
private theorem optionCanonical : CanonicalCoreProgram optionPairProgram := by decide +kernel
private theorem entryMem : entryDecl ∈ optionPairProgram.decls.toList := by simp [entryDecl]
private theorem pairMem : pairDecl ∈ optionPairProgram.decls.toList := by simp [pairDecl]

@[local simp] private theorem exampleBind (name : Name) (value : LCNF.LetValue .impure)
    (tail : LCNF.Code .impure) : bind name value tail =
      .let { fvarId := ⟨name⟩, binderName := name, type := LCNF.ImpureType.tobject, value } tail := rfl

private theorem optionEntryRaw : collectLocals [] (bodyOf entryDecl) =
    .ok (rows [`nonePair, `fallback, `somePair, `item]) := by
  simp [collectLocals, collectLocalKindInsertions, collectLocalKindInsertionsAlts,
    entryDecl, optionPairProgram, bodyOf, declaration, LCNF.Cases.alts, letValueKind,
    abiKind, abiKind?_tobject, checkedAbiKind, LCNF.Alt.getCode, rows,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem optionEntryRows (k : AbiKind) (h : effectiveDeclarationResultKind? pairDecl = some k)
    (objKind : k.isObjectLike = true) : refineNamedCallLocalKinds optionPairProgram
    (rows [`nonePair, `fallback, `somePair, `item]) (bodyOf entryDecl) =
      .ok [(⟨`nonePair⟩, k), (⟨`fallback⟩, .tobject), (⟨`somePair⟩, k), (⟨`item⟩, .tobject)] := by
  simp [pairDecl, optionPairProgram, declaration, obj, makePairName] at h
  have compatible := coreObjectCompatible objKind (rfl : AbiKind.tobject.isObjectLike = true)
  simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
    collectEffectiveLocalKindUpdatesAlts, effectiveLetValueKind,
    bodyOf, entryDecl, optionPairProgram, declaration, letValueKind, checkedAbiKind, abiKind, abiKind?_tobject,
    obj, LCNF.Cases.alts, LCNF.Alt.getCode, Bind.bind, Except.bind, pure, Except.pure,
    rows, Fir.LeanIR.Program.findDecl?, optionPairEntry, makePairName, h, compatible]
  rfl

private def someIR : List Instruction :=
  [.localGet ⟨`input⟩, .call (.runtime (.objectProj 0 .tobject)), .localSet ⟨`item⟩,
    .localGet ⟨`item⟩, .call (.declaration makePairName), .localSet ⟨`somePair⟩, .localGet ⟨`somePair⟩, .ret]

private def noneIR : List Instruction :=
  [.call (.runtime (.literal (.nat 0) .tobject)), .localSet ⟨`fallback⟩,
    .localGet ⟨`fallback⟩, .call (.declaration makePairName), .localSet ⟨`nonePair⟩, .localGet ⟨`nonePair⟩, .ret]

private def optionIR (kEntry kPair : AbiKind) : Function :=
  { name := optionPairEntry, params := #[(⟨`input⟩, .tobject)],
    locals := #[(⟨`item⟩, .tobject), (⟨`somePair⟩, kPair), (⟨`fallback⟩, .tobject), (⟨`nonePair⟩, kPair)],
    results := #[kEntry], body := [.localGet ⟨`input⟩, .call (.runtime .getTag), .i64Const .uint64 1,
      .i64Eq, .ifElse someIR noneIR] }

private def optionContext (k : AbiKind) : Context :=
  { program := optionPairProgram, localKinds := ((optionIR .tobject k).params ++ (optionIR .tobject k).locals).toList }

private theorem optionBody (k : AbiKind) : compileCode (optionContext k) (bodyOf entryDecl) =
    .ok (optionIR .tobject k).body := by
  apply compileCode_cases (fallback := noneIR)
  · change compileCaseFallback (optionContext k) [.ctorAlt _ _, .default _] = _
    unfold compileCaseFallback compileCaseFallbackWithM
    change compileCode (optionContext k) _ = .ok noneIR
    simp only [noneIR, exampleBind]
    refine compileCode_let (valueCode := [.call (.runtime (.literal (.nat 0) .tobject))]) rfl ?_
    refine compileCode_let (valueCode := [.localGet ⟨`fallback⟩, .call (.declaration makePairName)]) ?_ ?_
    · apply compileCoreCall (name := makePairName) (args := #[.fvar ⟨`fallback⟩])
        (target := pairDecl) (instructions := [.localGet ⟨`fallback⟩]) (kinds := #[.tobject]) rfl rfl rfl (by decide)
      apply compileNamedArgs (parameterABI optionCore optionCanonical pairMem)
        (rows := [(⟨`fallback⟩, .tobject)]) rfl _ rfl
      intro row mem
      have same : row = (⟨`fallback⟩, .tobject) := by simpa using mem
      subst row
      exact ⟨rfl, rfl⟩
    · exact compileCoreReturn (kind := k) rfl
  · apply compileCoreCaseArm rfl (by decide)
    · unfold someIR
      simp only [exampleBind]
      refine compileCode_let (valueCode := [.localGet ⟨`input⟩, .call (.runtime (.objectProj 0 .tobject))]) rfl ?_
      refine compileCode_let (valueCode := [.localGet ⟨`item⟩, .call (.declaration makePairName)]) ?_ ?_
      · apply compileCoreCall (name := makePairName) (args := #[.fvar ⟨`item⟩])
          (target := pairDecl) (instructions := [.localGet ⟨`item⟩]) (kinds := #[.tobject]) rfl rfl rfl (by decide)
        apply compileNamedArgs (parameterABI optionCore optionCanonical pairMem)
          (rows := [(⟨`item⟩, .tobject)]) rfl _ rfl
        intro row mem
        have same : row = (⟨`item⟩, .tobject) := by simpa using mem
        subst row
        exact ⟨rfl, rfl⟩
      · exact compileCoreReturn (kind := k) rfl
    · simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure]

private def pairIR (kind : AbiKind) : Function :=
  { name := makePairName, params := #[(⟨`value⟩, .tobject)],
    locals := #[(⟨`zero⟩, .tobject), (⟨`pair⟩, .tobject)], results := #[kind],
    body := [.call (.runtime (.literal (.nat 0) .tobject)), .localSet ⟨`zero⟩,
      .localGet ⟨`value⟩, .localGet ⟨`zero⟩, .call (.runtime (.allocCtor (ctor ``Prod.mk 0 2) #[.tobject, .tobject] .tobject)),
      .localSet ⟨`pair⟩, .localGet ⟨`pair⟩, .ret] }

private theorem optionOps (kEntry kPair : AbiKind) : collectRuntimeOps #[optionIR kEntry kPair, pairIR kPair] =
    #[.getTag, .objectProj 0 .tobject, .literal (.nat 0) .tobject,
      .allocCtor (ctor ``Prod.mk 0 2) #[.tobject, .tobject] .tobject] := by
  simp [collectRuntimeOps, collectRuntimeOpsFrom,
    collectRuntimeOpsFrom.collectInstruction, optionIR, pairIR, someIR, noneIR]

private theorem optionEntryLowered {ke kp : AbiKind}
    (entryR : effectiveDeclarationResultKind? entryDecl = some ke)
    (pairR : effectiveDeclarationResultKind? pairDecl = some kp) (pairObj : kp.isObjectLike = true) :
    lowerDeclWithClosureCandidates optionPairProgram #[] none entryDecl = .ok (some (optionIR ke kp)) := by
  have code : entryDecl.value = .code (bodyOf entryDecl) := rfl
  have params : addDeclarationParams optionPairProgram entryDecl = .ok (rows [`input]) :=
    (parameterRows (parameterABI optionCore optionCanonical entryMem)).2
  simp only [lowerDeclWithClosureCandidates, code, params, optionEntryRaw, optionEntryRows _ pairR pairObj,
    Bind.bind, Except.bind, pure, Except.pure, entryR]
  have emitted : compileCode
      { program := optionPairProgram, localKinds := (rows [`input]).reverse ++
        [(⟨`nonePair⟩, kp), (⟨`fallback⟩, .tobject), (⟨`somePair⟩, kp), (⟨`item⟩, .tobject)].reverse }
      (bodyOf entryDecl) = .ok (optionIR ke kp).body := optionBody kp
  rw [emitted]
  rfl

private theorem pairRaw : collectLocals [] (bodyOf pairDecl) = .ok (rows [`pair, `zero]) := by
  simp [collectLocals, collectLocalKindInsertions, bodyOf, pairDecl, optionPairProgram,
    declaration, letValueKind, checkedAbiKind, abiKind, abiKind?_tobject, rows,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem pairRows : refineNamedCallLocalKinds optionPairProgram (rows [`pair, `zero]) (bodyOf pairDecl) =
    .ok (rows [`pair, `zero]) := by
  simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates, bodyOf, pairDecl,
    optionPairProgram, declaration, letValueKind, checkedAbiKind, abiKind, abiKind?_tobject,
    effectiveLetValueKind, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private def pairContext : Context :=
  { program := optionPairProgram, localKinds := rows [`value, `zero, `pair] }

private theorem pairBody : compileCode pairContext (bodyOf pairDecl) = .ok (pairIR .tobject).body := by
  change compileCode pairContext (bind `zero _ (bind `pair _ (.return ⟨`pair⟩))) = _
  simp only [pairIR, exampleBind]
  refine compileCode_let (valueCode := [.call (.runtime (.literal (.nat 0) .tobject))]) rfl ?_
  refine compileCode_let (valueCode := [.localGet ⟨`value⟩, .localGet ⟨`zero⟩,
    .call (.runtime (.allocCtor (ctor ``Prod.mk 0 2) #[.tobject, .tobject] .tobject))]) rfl ?_
  exact compileCoreReturn (kind := .tobject) rfl

private theorem pairLowered {kp : AbiKind}
    (result : effectiveDeclarationResultKind? pairDecl = some kp) :
    lowerDeclWithClosureCandidates optionPairProgram #[] none pairDecl = .ok (some (pairIR kp)) := by
  have code : pairDecl.value = .code (bodyOf pairDecl) := rfl
  have params : addDeclarationParams optionPairProgram pairDecl = .ok (rows [`value]) :=
    (parameterRows (parameterABI optionCore optionCanonical pairMem)).2
  simp only [lowerDeclWithClosureCandidates, code, params, pairRaw, pairRows,
    Bind.bind, Except.bind, pure, Except.pure, result]
  have emitted : compileCode
      { program := optionPairProgram, localKinds := (rows [`value]).reverse ++ (rows [`pair, `zero]).reverse }
      (bodyOf pairDecl) = .ok (pairIR kp).body := pairBody
  rw [emitted]
  rfl

private theorem lowerWithRows {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    (core : CoreProgram program entry) (canonical : CanonicalCoreProgram program)
    {fns : Array Function} {ops : Array RuntimeOp}
    (functions : program.decls.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok fns)
    (operations : collectRuntimeOps fns = ops) (wellFormed : ops.all RuntimeOp.abiWellFormed = true)
    (dispatch : collectClosureDispatch ops = #[]) (descriptors : collectClosureDescriptors ops = #[]) :
    lowerSupported program = .ok (coreSymbolicModule program fns) := by
  have external := loweredExternals core canonical
  simp only [pure, Except.pure] at external
  simp only [lowerSupported, validateCoreSupported core canonical, lower, lowerWithClosureTargetFilter,
    coreCacheEmpty core, functions, Option.map_none, operations,
    wellFormed, dispatch, descriptors, coreSymbolicModule, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern Array.filterMapM _ program.decls
    tactic =>
      apply Eq.trans ?_ external
      congr 1

private theorem optionLowered {ke kp : AbiKind}
    (entryR : effectiveDeclarationResultKind? entryDecl = some ke)
    (pairR : effectiveDeclarationResultKind? pairDecl = some kp) (pairObj : kp.isObjectLike = true) :
    lowerSupported optionPairProgram = .ok (coreSymbolicModule optionPairProgram #[optionIR ke kp, pairIR kp]) := by
  refine lowerWithRows optionCore optionCanonical ?_ (optionOps ke kp) (by decide +kernel) rfl rfl
  rw [← Array.toArray_toList (xs := optionPairProgram.decls), List.filterMapM_toArray]
  change (([entryDecl, pairDecl].filterMapM (lowerDeclWithClosureCandidates optionPairProgram #[] none)).map List.toArray) = _
  simp [List.filterMapM_cons, optionEntryLowered entryR pairR pairObj, pairLowered pairR,
    Bind.bind, Except.bind, pure, Except.pure, Except.map]

private theorem coreTerminal {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {symbolic : Fir.Wasm.Module} (source : CoreProgram program entry) (profile : CoreModule program symbolic)
    {fn : Function} (member : fn ∈ symbolic.functions) :
    FirTalos.functionTerminal symbolic fn = terminalMarker (explicitTerminal fn.body) := by
  obtain ⟨declaration, _, _, info⟩ := profile.functions fn member
  obtain ⟨kind, _, result, object⟩ := info.result
  let ctx : CheckContext := { module := symbolic, function := fn, locals := (fn.params ++ fn.locals).toList }
  have callLookup (target : CallTarget) (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target := by
    cases target with
    | declaration name => exact (indexDeclarationLookup symbolic name).symm
    | runtime op =>
      obtain ⟨index, imported⟩ := importedRuntime profile available
      rw [linkedRuntimeSignature profile available]
      have hit : symbolic.imports.any (·.key == .runtime op) = true := Array.any_eq_true'.mpr
        ⟨_, Array.mem_of_getElem? imported, by simp [runtimeImport]⟩
      change symbolic.callSignature? (.runtime op) = _
      simp only [Module.callSignature?, hit, ↓reduceIte]
  have checked := coreBodyChecked source profile (profile.bodies fn member) ctx (fun row h => h.1)
    callLookup object result
  unfold FirTalos.functionTerminal
  dsimp only
  dsimp only [ctx] at checked
  rw [checked]
  unfold terminalMarker explicitTerminal
  cases h : fn.body.getLast? with
  | none => rfl
  | some i => cases i <;> rfl

private def optionSym (ke kp : AbiKind) : Fir.Wasm.Module :=
  coreSymbolicModule optionPairProgram #[optionIR ke kp, pairIR kp]

private def optionImports : Array Fir.Wasm.Import :=
  #[runtimeImport 0 .getTag, runtimeImport 1 (.objectProj 0 .tobject),
    runtimeImport 2 (.literal (.nat 0) .tobject),
    runtimeImport 3 (.allocCtor (ctor ``Prod.mk 0 2) #[.tobject, .tobject] .tobject)]

private theorem optionImports_eq (ke kp : AbiKind) : (optionSym ke kp).imports = optionImports := by
  apply Array.toList_inj.mp
  simp [optionSym, coreSymbolicModule, optionOps, optionImports,
    show coreExternalImports optionPairProgram = #[] by
      simp [coreExternalImports, optionPairProgram, declaration, isCodeDecl]]

private def someWasm : Wasm.Program :=
  [.localGet 0, .call 1, .localSet 1, .localGet 1, .call 5, .localSet 2, .localGet 2, .ret]

private def noneWasm : Wasm.Program :=
  [.call 2, .localSet 3, .localGet 3, .call 5, .localSet 4, .localGet 4, .ret]

private def optionWasm : Wasm.Function :=
  { params := [.i32], locals := [.i32, .i32, .i32, .i32], results := [.i32]
    body := [.localGet 0, .call 0, .constI64 1, .eqI64,
      .iff 0 0 someWasm noneWasm, .unreachable] }

private def pairWasm : Wasm.Function :=
  { params := [.i32], locals := [.i32, .i32], results := [.i32]
    body := [.call 2, .localSet 1, .localGet 0, .localGet 1, .call 3, .localSet 2, .localGet 2, .ret] }

private theorem optionCallSlots (ke kp : AbiKind) :
    FirTalos.callIndex? (optionSym ke kp) (.runtime .getTag) = some 0 ∧
    FirTalos.callIndex? (optionSym ke kp) (.runtime (.objectProj 0 .tobject)) = some 1 ∧
    FirTalos.callIndex? (optionSym ke kp) (.runtime (.literal (.nat 0) .tobject)) = some 2 ∧
    FirTalos.callIndex? (optionSym ke kp) (.runtime (.allocCtor (ctor ``Prod.mk 0 2) #[.tobject, .tobject] .tobject)) = some 3 ∧
    FirTalos.callIndex? (optionSym ke kp) (.declaration makePairName) = some 5 := by
  simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?, optionImports_eq]
  simp [optionImports, runtimeImport, Fir.Wasm.Import.operation?, Fir.Wasm.Import.declaration?,
    List.findIdx?_cons, optionSym, coreSymbolicModule, optionIR, pairIR, optionPairEntry, makePairName]

private theorem optionNumeric (ke kp : AbiKind) : FirTalos.instructions (optionSym ke kp) (optionIR ke kp) []
    (optionIR ke kp).body = .ok (optionWasm.body.take 5) := by
  obtain ⟨tag, proj, literal, _, call⟩ := optionCallSlots ke kp
  simp [FirTalos.instructions, FirTalos.instruction, optionIR, someIR, noneIR, optionWasm, tag, proj, literal, call,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem pairNumeric (ke kp : AbiKind) : FirTalos.instructions (optionSym ke kp) (pairIR kp) []
    (pairIR kp).body = .ok pairWasm.body := by
  obtain ⟨_, _, literal, ctorCall, _⟩ := optionCallSlots ke kp
  simp [FirTalos.instructions, FirTalos.instruction, pairIR, pairWasm, literal, ctorCall,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem optionPhysical (ke kp : AbiKind) (keObj : ke.isObjectLike = true) (kpObj : kp.isObjectLike = true)
    (profile : CoreModule optionPairProgram (optionSym ke kp)) :
    (optionSym ke kp).functions.toList.mapM (FirTalos.function (optionSym ke kp)) =
      .ok [optionWasm, pairWasm] := by
  have entryMem : optionIR ke kp ∈ (optionSym ke kp).functions := by simp [optionSym, coreSymbolicModule]
  have pairMem : pairIR kp ∈ (optionSym ke kp).functions := by simp [optionSym, coreSymbolicModule]
  have terminalEntry : FirTalos.functionTerminal (optionSym ke kp) (optionIR ke kp) = [.unreachable] :=
    coreTerminal optionCore profile entryMem
  have terminalPair : FirTalos.functionTerminal (optionSym ke kp) (pairIR kp) = [] :=
    coreTerminal optionCore profile pairMem
  have entryPhysical : FirTalos.abiKind ke = .i32 := by cases ke <;> first | rfl | cases keObj
  have pairPhysical : FirTalos.abiKind kp = .i32 := by cases kp <;> first | rfl | cases kpObj
  change [optionIR ke kp, pairIR kp].mapM (FirTalos.function (optionSym ke kp)) = _
  simp [List.mapM_cons, FirTalos.function, optionNumeric, pairNumeric, terminalEntry, terminalPair,
    Bind.bind, Except.bind, pure, Except.pure]
  simp [optionIR, pairIR, optionWasm, pairWasm, entryPhysical, pairPhysical]
  rfl

open FirTalos.Correctness (adapt_preserves_module_layout)

def optionExampleModule : Wasm.Module :=
  { funcs := [optionWasm, pairWasm]
    imports := optionImports.toList.map FirTalos.importDecl
    exports := [{ name := optionPairEntry.toString, funcIdx := 4 }, { name := makePairName.toString, funcIdx := 5 }] }

def optionExampleHosts : ResolvedHosts := {
  hosts := [{ key := .runtime .getTag, function := getTagFn },
    { key := .runtime (.objectProj 0 .tobject), function := objectProjFn 0 },
    { key := .runtime (.literal (.nat 0) .tobject), function := naturalLiteralFn 0 },
    { key := .runtime (.allocCtor (ctor ``Prod.mk 0 2) #[.tobject, .tobject] .tobject),
      function := allocCtorFn (ctor ``Prod.mk 0 2) #[.tobject, .tobject] .tobject }] }

private theorem coreProfile {program : Fir.LeanIR.ImpureProgram} {entry : Name} {symbolic : Fir.Wasm.Module}
    (core : CoreProgram program entry) (canonical : CanonicalCoreProgram program)
    (lowered : lowerSupported program = .ok symbolic) : CoreModule program symbolic := by
  obtain ⟨other, production, profile⟩ := coreFragmentLowering core canonical
  rw [lowered] at production
  cases production
  exact profile

theorem optionExampleLayout {symbolic : Fir.Wasm.Module} {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
    (lowered : lowerSupported optionPairProgram = .ok symbolic) (adapted : FirTalos.adapt symbolic = .ok target)
    (resolved : resolveHosts symbolic = .ok hosts) :
    target.wasmModule = optionExampleModule ∧ hosts = optionExampleHosts := by
  obtain ⟨ke, entryKind, entryObject⟩ := coreResultKind (optionCanonical _ entryMem)
  obtain ⟨kp, pairKind, pairObject⟩ := coreResultKind (optionCanonical _ pairMem)
  have exactSymbolic : symbolic = optionSym ke kp :=
    Except.ok.inj (lowered.symm.trans (optionLowered entryKind pairKind pairObject))
  have profile := coreProfile optionCore optionCanonical lowered
  subst symbolic
  constructor
  · obtain ⟨fns, rows, physical⟩ := adapt_preserves_module_layout adapted
    rw [optionPhysical ke kp entryObject pairObject profile] at rows
    cases rows
    have names : (optionSym ke kp).exports.toList = [optionPairEntry, makePairName] := by
      simp [optionSym, coreSymbolicModule, optionIR, pairIR]
    rw [physical, optionImports_eq, names]
    simp [optionExampleModule, optionImports, optionSym, coreSymbolicModule,
      FirTalos.globalDecls, Module.cacheGlobalKinds,
      List.findIdx?_cons, optionIR, pairIR, optionPairEntry, makePairName]
  · simp only [resolveHosts, coreFragmentValidated optionCore profile, optionImports_eq,
      Bind.bind, Except.bind, pure, Except.pure] at resolved
    have resolvedRows : resolveImports 0 optionImports.toList = .ok optionExampleHosts.hosts := by
      simp [resolveImports, optionImports, optionExampleHosts, runtimeImport, hostFn?,
        RuntimeOp.abiWellFormed, RuntimeOp.signature, AbiKind.isObjectField, AbiKind.refines,
        getTagFn, objectProjFn, naturalLiteralFn, allocCtorFn, FirTalos.abiKind, AbiKind.valueType,
        FirTalos.valueType, AbiKind.acceptsLiteral, ctor, constructorKind,
        Bind.bind, Except.bind, pure, Except.pure]
      rfl
    rw [resolvedRows] at resolved
    exact (Except.ok.inj resolved).symm

private def lengthDecl := recursiveLengthProgram.decls[0]
private def additionDecl := recursiveLengthProgram.decls[1]

private theorem lengthCore : CoreProgram recursiveLengthProgram `listLength := by decide +kernel
private theorem lengthCanonical : CanonicalCoreProgram recursiveLengthProgram := by decide +kernel
private theorem lengthMem : lengthDecl ∈ recursiveLengthProgram.decls.toList := by simp [lengthDecl]
private theorem additionMem : additionDecl ∈ recursiveLengthProgram.decls.toList := by simp [additionDecl]

private theorem additionKind : effectiveDeclarationResultKind? additionDecl = some .tobject :=
  externalResultKind (lengthCanonical _ additionMem) rfl

private theorem lengthRaw : collectLocals [] (bodyOf lengthDecl) =
    .ok (rows [`zero, `total, `one, `rest, `tail]) := by
  simp [collectLocals, collectLocalKindInsertions, collectLocalKindInsertionsAlts,
    lengthDecl, recursiveLengthProgram, bodyOf, declaration, LCNF.Cases.alts, letValueKind,
    abiKind, abiKind?_tobject, checkedAbiKind, LCNF.Alt.getCode, rows,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem lengthRows {kind : AbiKind} (result : effectiveDeclarationResultKind? lengthDecl = some kind)
    (object : kind.isObjectLike = true) :
    refineNamedCallLocalKinds recursiveLengthProgram (rows [`zero, `total, `one, `rest, `tail])
      (bodyOf lengthDecl) =
      .ok [(⟨`zero⟩, .tobject), (⟨`total⟩, .tobject), (⟨`one⟩, .tobject), (⟨`rest⟩, kind), (⟨`tail⟩, .tobject)] := by
  have added := additionKind
  simp [lengthDecl, additionDecl, recursiveLengthProgram, declaration, obj] at result added
  have compatible := coreObjectCompatible object (rfl : AbiKind.tobject.isObjectLike = true)
  simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
    collectEffectiveLocalKindUpdatesAlts, effectiveLetValueKind,
    bodyOf, lengthDecl, recursiveLengthProgram, declaration, letValueKind, checkedAbiKind, abiKind, abiKind?_tobject,
    obj, LCNF.Cases.alts, LCNF.Alt.getCode, Bind.bind, Except.bind, pure, Except.pure,
    rows, Fir.LeanIR.Program.findDecl?, result, added, compatible]
  rfl

private def consIR : List Instruction :=
  [.localGet ⟨`input⟩, .call (.runtime (.objectProj 1 .tobject)), .localSet ⟨`tail⟩,
    .localGet ⟨`tail⟩, .call (.declaration `listLength), .localSet ⟨`rest⟩,
    .call (.runtime (.literal (.nat 1) .tobject)), .localSet ⟨`one⟩,
    .localGet ⟨`rest⟩, .localGet ⟨`one⟩, .call (.declaration ``Nat.add), .localSet ⟨`total⟩,
    .localGet ⟨`total⟩, .ret]

private def nilIR : List Instruction :=
  [.call (.runtime (.literal (.nat 0) .tobject)), .localSet ⟨`zero⟩, .localGet ⟨`zero⟩, .ret]

private def lengthIR (kind : AbiKind) : Function :=
  { name := `listLength, params := #[(⟨`input⟩, .tobject)],
    locals := #[(⟨`tail⟩, .tobject), (⟨`rest⟩, kind), (⟨`one⟩, .tobject),
      (⟨`total⟩, .tobject), (⟨`zero⟩, .tobject)],
    results := #[kind], body := [.localGet ⟨`input⟩, .call (.runtime .getTag), .i64Const .uint64 1,
      .i64Eq, .ifElse consIR nilIR] }

private def lengthContext (kind : AbiKind) : Context :=
  { program := recursiveLengthProgram, localKinds := ((lengthIR kind).params ++ (lengthIR kind).locals).toList }

private theorem lengthBody (kind : AbiKind) (object : kind.isObjectLike = true) :
    compileCode (lengthContext kind) (bodyOf lengthDecl) = .ok (lengthIR kind).body := by
  apply compileCode_cases (fallback := nilIR)
  · change compileCaseFallback (lengthContext kind) [.ctorAlt _ _, .default _] = _
    unfold compileCaseFallback compileCaseFallbackWithM
    change compileCode (lengthContext kind) _ = .ok nilIR
    simp only [nilIR, exampleBind]
    refine compileCode_let (valueCode := [.call (.runtime (.literal (.nat 0) .tobject))]) rfl ?_
    exact compileCoreReturn (kind := .tobject) rfl
  · apply compileCoreCaseArm rfl (by decide)
    · simp only [consIR, exampleBind]
      refine compileCode_let (valueCode := [.localGet ⟨`input⟩, .call (.runtime (.objectProj 1 .tobject))]) rfl ?_
      refine compileCode_let (valueCode := [.localGet ⟨`tail⟩, .call (.declaration `listLength)]) ?_ ?_
      · apply compileCoreCall (name := `listLength) (args := #[.fvar ⟨`tail⟩])
          (target := lengthDecl) (instructions := [.localGet ⟨`tail⟩]) (kinds := #[.tobject])
          rfl rfl rfl (by decide)
        apply compileNamedArgs (parameterABI lengthCore lengthCanonical lengthMem)
          (rows := [(⟨`tail⟩, .tobject)]) rfl _ rfl
        intro row member
        have same : row = (⟨`tail⟩, .tobject) := by simpa using member
        subst row
        exact ⟨rfl, rfl⟩
      · refine compileCode_let (valueCode := [.call (.runtime (.literal (.nat 1) .tobject))]) rfl ?_
        refine compileCode_let (valueCode := [.localGet ⟨`rest⟩, .localGet ⟨`one⟩, .call (.declaration ``Nat.add)]) ?_ ?_
        · apply compileCoreCall (name := ``Nat.add) (args := #[.fvar ⟨`rest⟩, .fvar ⟨`one⟩])
            (target := additionDecl) (instructions := [.localGet ⟨`rest⟩, .localGet ⟨`one⟩])
            (kinds := #[kind, .tobject]) rfl rfl rfl (by decide)
          apply compileNamedArgs (parameterABI lengthCore lengthCanonical additionMem)
            (rows := [(⟨`rest⟩, kind), (⟨`one⟩, .tobject)]) rfl _ rfl
          intro row member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact ⟨rfl, object⟩
          · exact ⟨rfl, rfl⟩
        · exact compileCoreReturn (kind := .tobject) rfl
    · simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure]

private theorem lengthRowLowered {kind : AbiKind} (result : effectiveDeclarationResultKind? lengthDecl = some kind)
    (object : kind.isObjectLike = true) :
    lowerDeclWithClosureCandidates recursiveLengthProgram #[] none lengthDecl = .ok (some (lengthIR kind)) := by
  have code : lengthDecl.value = .code (bodyOf lengthDecl) := rfl
  have params : addDeclarationParams recursiveLengthProgram lengthDecl = .ok (rows [`input]) :=
    (parameterRows (parameterABI lengthCore lengthCanonical lengthMem)).2
  simp only [lowerDeclWithClosureCandidates, code, params, lengthRaw, lengthRows result object,
    Bind.bind, Except.bind, pure, Except.pure, result]
  have emitted : compileCode
      { program := recursiveLengthProgram, localKinds := (rows [`input]).reverse ++
        [(⟨`zero⟩, .tobject), (⟨`total⟩, .tobject), (⟨`one⟩, .tobject), (⟨`rest⟩, kind), (⟨`tail⟩, .tobject)].reverse }
      (bodyOf lengthDecl) = .ok (lengthIR kind).body := lengthBody kind object
  rw [emitted]
  rfl

private theorem lengthOps (kind : AbiKind) : collectRuntimeOps #[lengthIR kind] =
    #[.getTag, .objectProj 1 .tobject, .literal (.nat 1) .tobject, .literal (.nat 0) .tobject] := by
  simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
    lengthIR, consIR, nilIR]

private def lengthSym (kind : AbiKind) : Fir.Wasm.Module :=
  coreSymbolicModule recursiveLengthProgram #[lengthIR kind]

private theorem lengthLowered {kind : AbiKind} (result : effectiveDeclarationResultKind? lengthDecl = some kind)
    (object : kind.isObjectLike = true) :
    lowerSupported recursiveLengthProgram = .ok (lengthSym kind) := by
  refine lowerWithRows lengthCore lengthCanonical ?_ (lengthOps kind) (by decide +kernel) rfl rfl
  rw [← Array.toArray_toList (xs := recursiveLengthProgram.decls), List.filterMapM_toArray]
  change (([lengthDecl, additionDecl].filterMapM
    (lowerDeclWithClosureCandidates recursiveLengthProgram #[] none)).map List.toArray) = _
  have external : lowerDeclWithClosureCandidates recursiveLengthProgram #[] none additionDecl = .ok none := rfl
  simp [List.filterMapM_cons, lengthRowLowered result object, external,
    Bind.bind, Except.bind, pure, Except.pure, Except.map]

private def lengthImports : Array Fir.Wasm.Import :=
  #[runtimeImport 0 .getTag, runtimeImport 1 (.objectProj 1 .tobject),
    runtimeImport 2 (.literal (.nat 1) .tobject), runtimeImport 3 (.literal (.nat 0) .tobject),
    NatFragment.additionImport]

private theorem lengthImports_eq (kind : AbiKind) : (lengthSym kind).imports = lengthImports := by
  apply Array.toList_inj.mp
  simp [lengthSym, coreSymbolicModule, lengthOps, lengthImports, coreExternalImports,
    recursiveLengthProgram, declaration, isCodeDecl]

private theorem lengthCallSlots (kind : AbiKind) :
    FirTalos.callIndex? (lengthSym kind) (.runtime .getTag) = some 0 ∧
    FirTalos.callIndex? (lengthSym kind) (.runtime (.objectProj 1 .tobject)) = some 1 ∧
    FirTalos.callIndex? (lengthSym kind) (.runtime (.literal (.nat 1) .tobject)) = some 2 ∧
    FirTalos.callIndex? (lengthSym kind) (.runtime (.literal (.nat 0) .tobject)) = some 3 ∧
    FirTalos.callIndex? (lengthSym kind) (.declaration ``Nat.add) = some 4 ∧
    FirTalos.callIndex? (lengthSym kind) (.declaration `listLength) = some 5 := by
  simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?, lengthImports_eq]
  simp [lengthImports, runtimeImport, NatFragment.additionImport, Fir.Wasm.Import.operation?,
    Fir.Wasm.Import.declaration?, List.findIdx?_cons, lengthSym, coreSymbolicModule, lengthIR]

private def consWasm : Wasm.Program :=
  [.localGet 0, .call 1, .localSet 1, .localGet 1, .call 5, .localSet 2,
    .call 2, .localSet 3, .localGet 2, .localGet 3, .call 4, .localSet 4, .localGet 4, .ret]

private def nilWasm : Wasm.Program :=
  [.call 3, .localSet 5, .localGet 5, .ret]

private def lengthWasm : Wasm.Function :=
  { params := [.i32], locals := [.i32, .i32, .i32, .i32, .i32], results := [.i32]
    body := [.localGet 0, .call 0, .constI64 1, .eqI64, .iff 0 0 consWasm nilWasm, .unreachable] }

private theorem lengthNumeric (kind : AbiKind) : FirTalos.instructions (lengthSym kind) (lengthIR kind) []
    (lengthIR kind).body = .ok (lengthWasm.body.take 5) := by
  obtain ⟨tag, proj, one, zero, add, recurse⟩ := lengthCallSlots kind
  simp [FirTalos.instructions, FirTalos.instruction, lengthIR, consIR, nilIR, lengthWasm,
    tag, proj, one, zero, add, recurse, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem lengthPhysical (kind : AbiKind) (object : kind.isObjectLike = true)
    (profile : CoreModule recursiveLengthProgram (lengthSym kind)) :
    (lengthSym kind).functions.toList.mapM (FirTalos.function (lengthSym kind)) = .ok [lengthWasm] := by
  have member : lengthIR kind ∈ (lengthSym kind).functions := by simp [lengthSym, coreSymbolicModule]
  have terminal : FirTalos.functionTerminal (lengthSym kind) (lengthIR kind) = [.unreachable] :=
    coreTerminal lengthCore profile member
  have physical : FirTalos.abiKind kind = .i32 := by cases kind <;> first | rfl | cases object
  change [lengthIR kind].mapM (FirTalos.function (lengthSym kind)) = _
  simp [List.mapM_cons, FirTalos.function, lengthNumeric, terminal,
    Bind.bind, Except.bind, pure, Except.pure]
  simp [lengthIR, lengthWasm, physical]
  rfl

def lengthExampleModule : Wasm.Module :=
  { funcs := [lengthWasm]
    imports := lengthImports.toList.map FirTalos.importDecl
    exports := [{ name := (`listLength : Name).toString, funcIdx := 5 }] }

def lengthExampleHosts : ResolvedHosts := {
  hosts := [{ key := .runtime .getTag, function := getTagFn },
    { key := .runtime (.objectProj 1 .tobject), function := objectProjFn 1 },
    { key := .runtime (.literal (.nat 1) .tobject), function := naturalLiteralFn 1 },
    { key := .runtime (.literal (.nat 0) .tobject), function := naturalLiteralFn 0 },
    { key := .external ``Nat.add, function := externalFn natAddExternalOperation .tobject }] }

theorem lengthExampleLayout {symbolic : Fir.Wasm.Module} {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
    (lowered : lowerSupported recursiveLengthProgram = .ok symbolic) (adapted : FirTalos.adapt symbolic = .ok target)
    (resolved : resolveHosts symbolic = .ok hosts) :
    target.wasmModule = lengthExampleModule ∧ hosts = lengthExampleHosts := by
  obtain ⟨kind, result, object⟩ := coreResultKind (lengthCanonical _ lengthMem)
  have exactSymbolic : symbolic = lengthSym kind :=
    Except.ok.inj (lowered.symm.trans (lengthLowered result object))
  have profile := coreProfile lengthCore lengthCanonical lowered
  subst symbolic
  constructor
  · obtain ⟨fns, rows, physical⟩ := adapt_preserves_module_layout adapted
    rw [lengthPhysical kind object profile] at rows
    cases rows
    have names : (lengthSym kind).exports.toList = [`listLength] := by
      simp [lengthSym, coreSymbolicModule, lengthIR]
    rw [physical, lengthImports_eq, names]
    simp [lengthExampleModule, lengthImports, lengthSym, coreSymbolicModule,
      FirTalos.globalDecls, Module.cacheGlobalKinds, List.findIdx?_cons, lengthIR]
  · simp only [resolveHosts, coreFragmentValidated lengthCore profile, lengthImports_eq,
      Bind.bind, Except.bind, pure, Except.pure] at resolved
    have resolvedRows : resolveImports 0 lengthImports.toList = .ok lengthExampleHosts.hosts := by
      simp [resolveImports, lengthImports, lengthExampleHosts, runtimeImport, hostFn?,
        RuntimeOp.abiWellFormed, RuntimeOp.signature, getTagFn, objectProjFn, naturalLiteralFn,
        FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType, AbiKind.acceptsLiteral,
        NatFragment.additionImport, natAddExternalOperation, Bind.bind, Except.bind, pure, Except.pure]
      rfl
    rw [resolvedRows] at resolved
    exact (Except.ok.inj resolved).symm

end FirBlueprint.Targets.CoreFragment.Examples

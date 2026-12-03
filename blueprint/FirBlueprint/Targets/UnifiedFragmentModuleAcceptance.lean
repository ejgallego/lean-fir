import FirBlueprint.Targets.UnifiedFragmentAdapterAcceptance

open Lean Fir.Wasm FirTalos FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment
open private FirBlueprint.Targets.CoreFragment.physicalModule FirBlueprint.Targets.CoreFragment.physicalSignatureAt
  FirBlueprint.Targets.CoreFragment.physicalSignature FirBlueprint.Targets.CoreFragment.forIn_ok
  FirBlueprint.Targets.CoreFragment.terminalMarker FirBlueprint.Targets.CoreFragment.numericTape
  from FirBlueprint.Targets.CoreFragmentAcceptance
open private FirBlueprint.Targets.ScalarFragment.scalarCheckState FirBlueprint.Targets.ScalarFragment.scalarTapeAppend
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalRef.unreachable from FirBlueprint.Targets.ScalarFragmentUniversalLowering
namespace FirBlueprint.Targets.UnifiedFragment
open private functionRows from FirBlueprint.Targets.UnifiedFragmentAdapterAcceptance
variable {program : ImpureProgram} {entryName : Name} {symbolic : Fir.Wasm.Module}

private theorem adaptedSignatures {fns : List Wasm.Function}
    (aligned : List.Forall₂ (AdaptedUnifiedFunction symbolic) symbolic.functions.toList fns) :
    (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).funcSig? =
      FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic := by
  have sigs : fns.map (fun f => {params := f.params, results := f.results : Wasm.FuncType}) =
      symbolic.functions.toList.map (FirBlueprint.Targets.CoreFragment.physicalSignature ∘ Function.signature) := by
    generalize symbolic.functions.toList = fs at aligned ⊢
    induction aligned with
    | nil => rfl
    | cons row _ ih => simp only [List.map_cons, row.signature, Function.comp_apply, ih]
  funext i
  unfold Wasm.Module.funcSig? FirBlueprint.Targets.CoreFragment.physicalSignatureAt
  simp only [FirBlueprint.Targets.CoreFragment.physicalModule, List.getElem?_map, List.length_map,
    Array.length_toList, Array.getElem?_toList]
  cases imported : symbolic.imports[i]? with
  | some row => rfl
  | none =>
    have eq := congrArg (fun rows : List Wasm.FuncType => rows[i - symbolic.imports.size]?) sigs
    simp only [List.getElem?_map, Array.getElem?_toList] at eq
    cases bound : fns[i - symbolic.imports.size]? <;> simpa only [imported, Option.map, bound] using eq

private theorem physicalInterface (source : UnifiedProgram program entryName) (profile : UnifiedModule program symbolic)
    {fns : List Wasm.Function}
    (sig : (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).funcSig? =
      FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) :
    (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).checkInterface = .ok () := by
  let target := FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns
  have exports : symbolic.exports = symbolic.functions.map Function.name := by
    obtain ⟨_, _, shape⟩ := profile.shape
    exact congrArg Fir.Wasm.Module.exports shape
  have names : (target.exports.map (·.name)) = symbolic.exports.toList.map Name.toString := by
    simp only [target, FirBlueprint.Targets.CoreFragment.physicalModule, List.map_filterMap]
    rw [← List.filterMap_eq_map']
    apply List.filterMap_congr rfl
    intro name mem
    rw [exports, Array.toList_map] at mem
    obtain ⟨fn, present, named⟩ := List.mem_map.mp mem
    have idx := Array.findIdx?_eq_some_of_exists (p := fun (f : Function) => f.name == name)
      ⟨fn, Array.mem_toList_iff.mp present, by simp [named]⟩
    simp [idx]
  have unique : (target.exports.map (·.name)).Nodup := by
    rw [names, exports, Array.toList_map, profile.names]
    simpa [List.map_map, Function.comp_def] using source.exportsUnique
  have exported : ∀ exp ∈ target.exports, ∃ s, target.funcSig? exp.funcIdx = some s := by
    intro exp mem
    obtain ⟨name, _, exported⟩ := List.mem_filterMap.mp mem
    cases eq : symbolic.functions.findIdx? (·.name == name) with
    | none => simp [eq] at exported
    | some i =>
      simp only [eq, Option.map_some, Option.some.injEq] at exported
      have bound := (Array.findIdx?_eq_some_iff_getElem.mp eq).choose
      have noImp : symbolic.imports[symbolic.imports.size + i]? = none := Array.getElem?_eq_none (by omega)
      rw [← exported, sig, FirBlueprint.Targets.CoreFragment.physicalSignatureAt, noImp, Nat.add_sub_cancel_left,
        Array.getElem?_eq_getElem bound]
      exact ⟨_, rfl⟩
  change target.checkInterface = _
  have checks : (forIn target.exports PUnit.unit fun exp _ => do
      if (target.funcSig? exp.funcIdx).isNone then throw "unknown function"
      pure (.yield PUnit.unit) : Except String PUnit) = .ok PUnit.unit := by
    apply FirBlueprint.Targets.CoreFragment.forIn_ok
    intro exp mem
    obtain ⟨s, found⟩ := exported exp mem
    simp [found, pure, Except.pure]
  simp only [Wasm.Module.checkInterface, show target.globalExports = [] from rfl,
    show target.tableExports = [] from rfl, show target.memoryExports = [] from rfl,
    List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure]
  simp only [Bind.bind, Except.bind, pure, Except.pure] at checks
  erw [checks]
  simp [unique, show target.startFunc = none from rfl, Wasm.Module.checkStart]

private theorem functionTypecheck {fn : Function} {f : Wasm.Function} {m : Wasm.Module}
    (signatureEq : m.funcSig? = FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic)
    (info : AdaptedUnifiedFunction symbolic fn f) : m.checkFuncStraight f = .ok () := by
  obtain ⟨kind, body, ends, results, typed, terminal⟩ := info.code
  have valid : PhysicalBody m.funcSig? ((functionRows fn).map Prod.snd) kind 0 body ends := signatureEq ▸ typed
  obtain ⟨last, empty, unreach, checked⟩ := valid.checked [(1, some [FirTalos.abiKind kind])] (fun i h => by omega) (List.range f.params.length) []
  have evaluation : ∃ final,
      Wasm.Program.checkTypes m (f.params ++ f.locals) f.results [(1, some [FirTalos.abiKind kind])] f.body
        {stack := [], initialized := List.range f.params.length} = .ok (some final) ∧
      final.stack = [] ∧ final.unreachable = true := by
    rw [info.locals, results, terminal]
    change ∃ final, Wasm.Program.checkTypes m _ _ _ _ (FirBlueprint.Targets.ScalarFragment.scalarCheckState [] (List.range f.params.length) []) =
      .ok (some final) ∧ final.stack = [] ∧ final.unreachable = true
    rw [checked]
    cases ends with
    | true => exact ⟨last, by simp [FirBlueprint.Targets.CoreFragment.terminalMarker, Wasm.Program.checkTypes,
        pure, Except.pure], empty, unreach⟩
    | false => exact ⟨{last with stack := [], unreachable := true}, by simp [FirBlueprint.Targets.CoreFragment.terminalMarker,
        Wasm.Program.checkTypes, Bind.bind, Except.bind, pure, Except.pure], rfl, rfl⟩
  obtain ⟨final, checked, empty, noFallthrough⟩ := evaluation
  unfold Wasm.Module.checkFuncStraight
  rw [results]
  simp only [List.length_singleton, results] at checked ⊢
  rw [checked]
  simp [Wasm.CheckState.requireArity, noFallthrough, empty, Wasm.checkedCompat,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem physicalValidated (source : UnifiedProgram program entryName) (profile : UnifiedModule program symbolic)
    {fns : List Wasm.Function} (aligned : List.Forall₂ (AdaptedUnifiedFunction symbolic) symbolic.functions.toList fns) :
    (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).validate = .ok () := by
  have memberInfo (f : Wasm.Function) (member : f ∈ fns) : ∃ fn, AdaptedUnifiedFunction symbolic fn f := by
    generalize symbolic.functions.toList = fs at aligned
    induction aligned with
    | nil => simp at member
    | @cons hd f' tl ts info _ ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨hd, info⟩
      · exact ih member
  let target := FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns
  have signatureEq : target.funcSig? = FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic := adaptedSignatures aligned
  have interface : target.checkInterface = .ok () := physicalInterface source profile signatureEq
  have refs (f : Wasm.Function) (member : f ∈ fns) :
      ∀ i ∈ f.body.allInstrs, PhysicalReference target (f.params.length + f.locals.length) i := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨kind, body, ends, results, valid, eq⟩ := info.code
    have known : PhysicalBody target.funcSig? _ _ _ _ _ := signatureEq ▸ valid
    have count : f.params.length + f.locals.length = ((functionRows fn).map Prod.snd).length := by
      simpa only [List.length_append, List.length_map] using congrArg List.length info.locals
    rw [count, eq, FirBlueprint.Targets.ScalarFragment.scalarTapeAppend]
    intro i mem
    rcases List.mem_append.mp mem with earlier | marker
    · exact known.references i earlier
    · cases ends with
      | true =>
        rw [FirBlueprint.Targets.CoreFragment.terminalMarker, ite_eq_left rfl,
          FirBlueprint.Targets.CoreFragment.numericTape] at marker
        simp at marker
      | false =>
        rw [FirBlueprint.Targets.CoreFragment.terminalMarker, ite_eq_right (by decide),
          FirBlueprint.Targets.CoreFragment.numericTape] at marker
        have same : i = .unreachable := by simpa using marker
        subst i
        exact .scalar FirBlueprint.Targets.ScalarFragment.ScalarPhysicalRef.unreachable
  have control (f : Wasm.Function) (member : f ∈ fns) : f.body.checkBranchDepth 0 = .ok () := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨kind, body, ends, _, valid, eq⟩ := info.code
    rw [eq]
    apply valid.depth
    cases ends <;> rw [FirBlueprint.Targets.CoreFragment.terminalMarker, Wasm.Program.checkBranchDepth.eq_def] <;> rfl
  have typecheck (f : Wasm.Function) (member : f ∈ fns) : target.checkFuncStraight f = .ok () := by
    obtain ⟨_, info⟩ := memberInfo f member
    exact functionTypecheck signatureEq info
  change target.validate = _
  simp only [Wasm.Module.validate, interface, show target.tables = [] from rfl,
    show target.memory = none from rfl, show target.elements = [] from rfl,
    show target.globals = [] from rfl, show target.gcTypes = [] from rfl,
    show target.dataWithoutMemory = false from rfl, show target.funcs = fns from rfl,
    List.zipIdx_nil, List.forIn_nil, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn fns PUnit.unit _ : Except String PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro f member
      conv_lhs =>
        pattern (forIn f.body.allInstrs PUnit.unit _ : Except String PUnit)
        tactic =>
          refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
          apply FirBlueprint.Targets.CoreFragment.forIn_ok
          intro i mem
          have admissible := refs f member i mem
          cases admissible
          case' scalar ref => cases ref
          all_goals
            try have outside := Nat.not_le.mpr (‹_ < _› : _ < f.params.length + f.locals.length)
          all_goals
            simp [Wasm.Instruction.gcTypeRefs, Wasm.Instruction.checkBulkMemoryRefs,
              Wasm.Instruction.checkTableSegmentRefs, Wasm.Instruction.checkGlobalRefs,
              Wasm.Instruction.checkLocalRefs, Wasm.Instruction.checkFunctionRefs,
              Wasm.Instruction.checkSimdImmediates, Wasm.Instruction.checkSelectAnnotation,
              Wasm.Instruction.isScalarMemoryAccess, Wasm.Instruction.isSimdMemoryAccess,
              pure, Except.pure, *]
  conv_lhs =>
    pattern (forIn fns PUnit.unit _ : Except String PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro f member
      simp [control f member, typecheck f member]

/-- Production Talos adaptation succeeds and validates the translated module. -/
theorem unifiedAdapted (source : UnifiedProgram program entryName) (profile : UnifiedModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic) :
    ∃ target, FirTalos.adapt symbolic = .ok target := by
  obtain ⟨functions, adapted, aligned⟩ := unifiedAdaptedFunctions source profile lowered
  have targetValid := physicalValidated source profile aligned
  obtain ⟨_, _, shape⟩ := profile.shape
  have memory : symbolic.memory = none := congrArg Fir.Wasm.Module.memory shape
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers shape
  have globals : symbolic.globals = #[] := congrArg Fir.Wasm.Module.globals shape
  have noGlobals : FirTalos.globalDecls symbolic = [] := by
    simp [FirTalos.globalDecls, Fir.Wasm.Module.cacheGlobalKinds, init, globals]
  let target : AdaptedModule := {
    wasmModule := FirBlueprint.Targets.CoreFragment.physicalModule symbolic functions
    sourceMap := {functionOrigins := symbolic.imports.map (FirTalos.FunctionOrigin.import ·.key) ++
      symbolic.functions.map (FirTalos.FunctionOrigin.definition ·.name)} }
  refine ⟨target, ?_⟩
  simp only [FirTalos.adapt, profile.validate source lowered, adapted, memory, noGlobals,
    Option.map_none, Option.toList_none, List.filterMap_nil, pure, Except.pure, Bind.bind, Except.bind]
  change (match (FirBlueprint.Targets.CoreFragment.physicalModule symbolic functions).validate with
    | .ok _ => _
    | .error error => throw (FirTalos.AdapterError.targetValidation error)) = _
  rw [targetValid]
  rfl

/-- Source admission suffices for all four stages of unified compiler acceptance. -/
theorem unifiedCompilerAcceptance_sourceOnly (source : UnifiedProgram program entryName) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧ cachedDeclarationNames program = #[] ∧
    ∃ symbolic target hosts, lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts := by
  obtain ⟨symbolic, lowered, profile⟩ := unifiedLowering source
  have validated := profile.validate source lowered
  obtain ⟨target, adapted⟩ := unifiedAdapted source profile lowered
  obtain ⟨hosts, resolved⟩ := profile.resolved validated
  exact ⟨source.namesUnique, source.supported.impureHygienic, source.supported, unifiedCacheEmpty source,
    symbolic, target, hosts, lowered, validated, adapted, resolved⟩

end FirBlueprint.Targets.UnifiedFragment

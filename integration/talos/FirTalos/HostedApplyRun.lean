module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedApplyReturn
import all FirTalos.HostedContinuation
import all FirTalos.HostedEntry
import all FirTalos.HostedGeneralSimulation
import all FirTalos.HostedGeneralClosureCall

/-!
# Running a row of an apply function

- `boxed_kinds`: the kinds of a function that closures may have.
- `load_passed` and `passed_loaded`: the row passes the arguments that the
  function takes. Their words are related like the captures.
- `store_emitted` and `excess_emitted`: the emitted code after the call.
- `enter_function`: the step into the function of the closure.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open FirTalos.ClosureShapes (projects)
open private split_program from FirTalos.HostedContinuation
open private bind_success from FirTalos.HostedEntry
open private binderNamesUnique_jmp_step from FirTalos.HostedGeneralSimulation
open private kinds_at call_words from FirTalos.HostedGeneralClosureCall

/-! ## Kinds -/

private theorem passable_field {t : ImpureType} (field : t.isObjectField = true) :
    ∃ k, impureTypeToAbiKind? t = some k ∧ Passable k := by
  cases t <;> first
    | (cases field; done)
    | exact ⟨_, rfl, .inr rfl⟩
    | exact ⟨_, rfl, .inl rfl⟩

/-- A function that closures may have passes objects and erased values only. -/
theorem boxed_kinds {program : ImpureProgram} {decl : Spec.Decl} (boxed : Spec.boxedABI decl = true) :
    ∃ params k, declarationParameterKinds? program decl = some params ∧ params.size = decl.params.size ∧
      (∀ p ∈ params, Passable p) ∧ effectiveDeclarationResultKind? decl = some k ∧ Passable k := by
  unfold Spec.boxedABI at boxed
  simp only [Bool.and_eq_true] at boxed
  obtain ⟨⟨_, all⟩, result⟩ := boxed
  have one : ∀ p ∈ decl.params, ∃ k, declarationParamKind? program decl p = some k ∧ Passable k := by
    intro p mem
    have here := Array.all_eq_true'.mp all p mem
    simp only [Bool.and_eq_true, Option.any_eq_true] at here
    obtain ⟨_, t, type, field⟩ := here
    obtain ⟨k, kind, passes⟩ := passable_field field
    unfold declarationParamKind?
    rw [abiKind?_eq_impureType_ofExpr? _ _ type, kind]
    dsimp only
    split
    · exact ⟨_, rfl, .inl rfl⟩
    · exact ⟨_, rfl, passes⟩
  have many : ∀ ps : List Spec.Param, (∀ p ∈ ps, ∃ k, declarationParamKind? program decl p = some k ∧ Passable k) →
      ∃ ks, ps.mapM (declarationParamKind? program decl) = some ks ∧ ks.length = ps.length ∧ ∀ k ∈ ks, Passable k := by
    intro ps
    induction ps with
    | nil => intro _; exact ⟨[], rfl, rfl, by simp⟩
    | cons p ps ih =>
      intro each
      obtain ⟨k, kind, passes⟩ := each p (by simp)
      obtain ⟨ks, kinds, count, all⟩ := ih fun q mem => each q (by simp [mem])
      refine ⟨k :: ks, by rw [List.mapM_cons, kind, kinds]; rfl, by simp [count], fun q mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact passes
      · exact all q mem
  obtain ⟨ks, kinds, count, passes⟩ := many decl.params.toList fun p mem => one p (Array.mem_toList_iff.mp mem)
  rw [Option.any_eq_true] at result
  obtain ⟨t, type, field⟩ := result
  obtain ⟨declared, kind, passesD⟩ := passable_field field
  have classified := (abiKind?_eq_impureType_ofExpr? _ _ type).trans (congrArg _ kind)
  have resultKind : ∃ k, effectiveDeclarationResultKind? decl = some k ∧ (k = declared ∨ k.refines .tobject = true) := by
    unfold effectiveDeclarationResultKind?
    rw [classified]
    simp only [bind, Option.bind]
    split
    · exact ⟨_, rfl, .inl rfl⟩
    · next same =>
      have same : declared = .tobject := by simpa using same
      subst declared
      split
      · split
        · split
          · split
            · next yes => exact ⟨_, rfl, .inr yes⟩
            · exact ⟨_, rfl, .inl rfl⟩
          · exact ⟨_, rfl, .inl rfl⟩
        · exact ⟨_, rfl, .inl rfl⟩
      · exact ⟨_, rfl, .inl rfl⟩
  obtain ⟨k, result, which⟩ := resultKind
  refine ⟨ks.toArray, k, ?_, by simp [count], fun p mem => passes p (by simpa using mem), result, ?_⟩
  · unfold declarationParameterKinds?
    rw [Array.mapM_eq_mapM_toList, kinds]
    rfl
  · rcases which with rfl | fits
    · exact passesD
    · cases k <;> first | (cases fits; done) | exact .inr rfl

/-! ## The arguments -/

section
variable {source : Fir.Wasm.Module} {program : ImpureProgram} {targets : Array Spec.Decl} {n : Nat}
  {labels : LabelContext} {module : Wasm.Module} {env : Wasm.HostEnv Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {start : StructuredWasmState Host} {store : Wasm.Store Host}
  {ls : Wasm.Locals}

/-- The word that the row passes for a parameter of kind `k`. -/
def passedWord (k : AbiKind) (w : Word32) : Word32 := if k == .erased then .zero else w

/-- **The row passes its arguments.** -/
theorem load_passed {word : Nat → Word32} (loads : ∀ i < n, ls.get (i + 1) = some (objectArg (word i))) :
    ∀ (l : List (AbiKind × Nat)) (_ : ∀ p ∈ l, p.2 < n) (code : Wasm.Program)
      (_ : instructions source (applyFunction program targets n) labels (l.map fun p => passed p.1 p.2) = .ok code),
      List.Forall₂ (LoadsWord ls) code (l.map fun p => passedWord p.1 (word p.2)) := by
  intro l
  induction l with
  | nil =>
    intro _ code emit
    simp only [List.map_nil, instructions, pure, Except.pure, Except.ok.injEq] at emit
    subst code
    exact .nil
  | cons p l ih =>
    intro inside code emit
    obtain ⟨k, i⟩ := p
    have lt : i < n := inside (k, i) (by simp)
    rw [List.map_cons, ← List.singleton_append] at emit
    obtain ⟨first, later, emitFirst, emitLater, rfl⟩ := split_program emit
    have others := ih (fun q mem => inside q (by simp [mem])) later emitLater
    unfold passed at emitFirst
    rw [List.map_cons]
    unfold passedWord
    by_cases gone : (k == .erased) = true
    · simp only [gone, ↓reduceIte, instructions, instruction, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at emitFirst ⊢
      subst first
      exact .cons (.inl ⟨rfl, rfl⟩) others
    · have slot := (apply_slots (program := program) (targets := targets) n).2.2.2 i lt
      simp only [gone, Bool.false_eq_true, ↓reduceIte, instructions, instruction, slot, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at emitFirst ⊢
      subst first
      exact .cons (.inr ⟨_, rfl, loads i lt⟩) others

/-- The code that stores the result of the call. -/
theorem store_emitted {k : AbiKind} {code : Wasm.Program}
    (emit : instructions source (applyFunction program targets n) labels (storeResult k) = .ok code) :
    code = storeProg n k := by
  obtain ⟨_, result, erased, _⟩ := apply_slots (program := program) (targets := targets) n
  unfold storeResult at emit
  unfold storeProg
  split at emit
  · next gone =>
    simp only [instructions, instruction, result, erased, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emit
    simp only [gone, ↓reduceIte, ← emit]
  · next kept =>
    simp only [instructions, instruction, result, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emit
    simp only [kept, Bool.false_eq_true, ↓reduceIte, ← emit]

/-- The code that applies the result to the arguments that are left. -/
theorem excess_emitted {taken : Nat} {code : Wasm.Program}
    (emit : instructions source (applyFunction program targets n) labels (applyExcess n taken) = .ok code) :
    ∃ callee, callIndex? source (.declaration (applyName (n - taken))) = some callee ∧
      code = excessProg n taken callee := by
  obtain ⟨_, result, _, args⟩ := apply_slots (program := program) (targets := targets) n
  unfold applyExcess at emit
  obtain ⟨_, c2, front, e2, rfl⟩ := split_program emit
  obtain ⟨c0, c1, e0, e1, rfl⟩ := split_program front
  have gets : ∀ (l : List Nat) (_ : ∀ i ∈ l, taken + i < n) (c : Wasm.Program),
      instructions source (applyFunction program targets n) labels
        (l.map fun i => .localGet (applyArgId (taken + i))) = .ok c → c = l.map fun i => .localGet (taken + i + 1) := by
    intro l
    induction l with
    | nil => intro _ c ok; simp only [List.map_nil, instructions, pure, Except.pure, Except.ok.injEq] at ok; simp [← ok]
    | cons i l ih =>
      intro inside c ok
      rw [List.map_cons, ← List.singleton_append] at ok
      obtain ⟨a, b, first, later, rfl⟩ := split_program ok
      simp only [instructions, instruction, args _ (inside i (by simp)), bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at first
      rw [ih (fun j mem => inside j (by simp [mem])) b later, ← first]
      rfl
  have all := gets (List.range (n - taken)) (fun i mem => by have := List.mem_range.mp mem; omega) _ e1
  simp only [instructions, instruction, result, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e0
  cases found : callIndex? source (.declaration (applyName (n - taken))) with
  | none => simp [instructions, instruction, found, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at e2
  | some callee =>
    simp only [instructions, instruction, found, result, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e2
    exact ⟨callee, rfl, by rw [← e0, ← e2, all]; rfl⟩
end

/-- **The words that the row passes are related like captures.** -/
theorem passed_loaded {am : AddrMap} {params : Array AbiKind} {fixed args : Array (Spec.Value .bits32)}
    {words fields : List Word32} {taken : Nat} (inside : fixed.size + taken ≤ params.size) (enough : taken ≤ args.size)
    (captures : List.Forall₂ (fun i w => ∀ v, fixed[i]? = some v → LoadedCapture am params i w v)
      (List.range fixed.size) words)
    (values : TraceRel (SpecValueRel am) (fields.map ConcreteValue.word32).toArray args) :
    List.Forall₂ (fun i w => ∀ v, ((fixed ++ args).extract 0 (fixed.size + taken))[i]? = some v →
        LoadedCapture am params i w v) (List.range ((fixed ++ args).extract 0 (fixed.size + taken)).size)
      (words ++ (params.extract fixed.size (fixed.size + taken)).toList.zipIdx.map
        fun p => passedWord p.1 (fields[p.2]?.getD .zero)) := by
  have wordSize : words.length = fixed.size := by simpa using captures.length_eq.symm
  have fieldSize : fields.length = args.size := by simpa using values.1
  have allSize : ((fixed ++ args).extract 0 (fixed.size + taken)).size = fixed.size + taken := by
    simp only [Array.size_extract, Array.size_append]; omega
  rw [allSize]
  refine List.forall₂_iff_get.mpr ⟨by simp [wordSize]; omega, fun i left right v at_ => ?_⟩
  have lt : i < fixed.size + taken := by simpa using left
  simp only [List.get_eq_getElem, List.getElem_range] at at_ ⊢
  have at_ : (fixed ++ args)[i]? = some v := by
    rw [Array.getElem?_extract] at at_
    split at at_
    · simpa using at_
    · cases at_
  by_cases old : i < fixed.size
  · rw [Array.getElem?_append_left old] at at_
    have loaded := (List.forall₂_iff_get.mp captures).2 i (by simpa using old) (by omega) v (by simpa using at_)
    simp only [List.get_eq_getElem, List.getElem_range] at loaded
    rw [List.getElem_append_left (by omega)]
    exact loaded
  · have ge : fixed.size ≤ i := by omega
    rw [Array.getElem?_append_right ge] at at_
    obtain ⟨inArgs, here⟩ := Array.getElem?_eq_some_iff.mp at_
    have rel := values.2 (i - fixed.size) (by simpa using (show i - fixed.size < fields.length by omega)) inArgs
    rw [here] at rel
    simp only [List.getElem_toArray, List.getElem_map] at rel
    rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_map, List.getElem_zipIdx, Array.getElem_toList, Array.getElem_extract, wordSize, Nat.zero_add]
    have same : fixed.size + (i - fixed.size) = i := by omega
    simp only [same]
    rw [List.getElem?_eq_getElem (show i - fixed.size < fields.length by omega), Option.getD_some]
    unfold LoadedCapture projects passedWord
    rw [Array.getElem?_eq_getElem (show i < params.size by omega)]
    generalize params[i] = k
    by_cases gone : k = .erased
    · subst k; simp
    · have no : (k == AbiKind.erased) = false := by simpa using gone
      simp only [no, Bool.false_eq_true, ↓reduceIte]
      cases k <;> first | exact rel | exact (gone rfl).elim

/-! ## Entering the function -/

variable {mod : Spec.Module} {entry : Name} {art : HostedArtifact} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {services : HostServices} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
  {budgetGuard : Prop} {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
  {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}

/-- **A row calls the function of the closure.** The step enters the function, or the source faults. `st` is the
state where the step begins. -/
theorem enter_function (checked : Spec.checkModule .bits32 mod = true)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse)
    {decl : Spec.Decl} {params : Array AbiKind} {k : AbiKind} (found : mod.program.findDecl? decl.name = some decl)
    (boxed : Spec.boxedABI decl = true)
    (plain : ∀ p ∈ decl.params, erasedOnlyParameter mod.program decl p = false)
    (paramKinds : declarationParameterKinds? mod.program decl = some params)
    (resultKind : effectiveDeclarationResultKind? decl = some k)
    (callee : ∀ body, decl.value = .code body →
      Nonempty (GeneralInternalFuncEntry mod art caches closureCands decl body))
    {rt : Spec.Runtime .bits32} {store : Wasm.Store Host} {am : AddrMap} (sameTrace : rt.trace = st.rt.trace)
    (around : Around mod art tables services oracle tgt budgetGuard input init am0 reuse rt am store)
    {sf : List (Spec.Frame .bits32)}
    (top : (∃ sc y t k rest, sf = .bind sc y t k :: rest) ∨ ∃ xs rest, sf = .apply xs :: rest)
    {n time : Nat} (nLe : st.n ≤ n) (timeLe : st.time ≤ time) {whole : Array (Spec.Value .bits32)}
    (full : whole.size = decl.params.size) {words : List Word32}
    (loaded : List.Forall₂ (fun i w => ∀ v, whole[i]? = some v → LoadedCapture am params i w v)
      (List.range whole.size) words)
    (source : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.call decl.name whole, sf, rt⟩)
    {ls : Wasm.Locals} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (framed : CustomFrame sf (.call 1 [] { ls with values := (fieldValues words).reverse } rest :: frames) am k)
    {callId : Nat} (called : callIndex? art.symbolic (.declaration decl.name) = some callId)
    (reached : atTime (returnMachine (readInstance art init) (services.trap tgt) art.adapted.wasmModule hosts.env)
      initial time = .inr ⟨store, .running { ls with values := (fieldValues words).reverse } (.call callId :: rest),
        frames⟩) : Nonempty (GeneralStepOutcome st) := by
  have declMem : decl ∈ mod.program.decls := Array.mem_of_find?_eq_some found
  have some_ : 0 < whole.size := by
    rw [full]
    unfold Spec.boxedABI at boxed
    simp only [Bool.and_eq_true] at boxed
    have := boxed.1.1.1.1
    simp only [Bool.not_eq_true', Array.isEmpty_eq_false_iff] at this
    exact Array.size_pos_iff.mpr this
  rcases source_call source found boxed some_ top with fault | ⟨body, resTy, env, isCode, result, bound, atNext⟩
  · exact ⟨.sourceFault (n + 1) rt.trace fault sameTrace (.other source trivial)⟩
  obtain ⟨entered⟩ := callee body isCode
  cases Option.some.inj (called.symm.trans entered.callId)
  have paramCount : params.size = decl.params.size := by
    obtain ⟨params', _, kinds', count, _⟩ := boxed_kinds (program := mod.program) boxed
    cases Option.some.inj (kinds'.symm.trans paramKinds)
    exact count
  obtain ⟨bs, bsCount, envEq, boundRel⟩ :=
    call_words (program := mod.program) (ctx := { program := mod.program, localKinds := [] })
      (sc := { env := [], result := none }) (raw := #[]) (args := #[]) (code := []) (kinds := #[])
      (arity := whole.size) (fields := []) plain
      (fun _ found => by cases found) paramKinds (by rw [paramCount, full]) rfl (by simp [pure, Except.pure])
      (by rw [show params.extract whole.size whole.size = #[] by simp]; simp [kindsLeanCompatible]) (by simpa using bound) loaded ⟨rfl, fun i left _ => by simp at left⟩
  rw [List.append_nil] at boundRel
  have wordCount : (words.map ConcreteValue.word32).length = decl.params.size := by
    have := boundRel.1
    simp only [List.size_toArray] at this
    rw [this, bsCount]
  have physical : fieldValues words = (words.map ConcreteValue.word32).map fun c => physicalOfLane c.toLaneValue := by
    rw [List.map_map]; rfl
  rw [physical] at reached framed
  have atBody := enter_callee entered (ls := ls) wordCount reached
  have hValidatedMod := adapt_source_valid art.adaptedFromSource
  have fnMem : entered.fnSym ∈ art.symbolic.functions := Array.mem_of_getElem? entered.symAt
  have notVoid : resTy ≠ .void := by
    rintro rfl
    unfold Spec.boxedABI at boxed
    simp [result, ImpureType.isObjectField] at boxed
  obtain ⟨calleeKind, resultsEq, resultSound⟩ :=
    lowerDeclWithClosureCandidates_resultKind_sound_not_void isCode result notVoid entered.lowered
  have sameKind : calleeKind = k := by
    obtain ⟨_, _, _, _, results, _, _, _, _, here, _, _, fnResults, _⟩ :=
      Fir.Compiler.Coverage.lowerDecl_code_success_fields isCode entered.lowered
    rw [resultKind] at here
    have := (resultsEq.symm.trans fnResults).trans here
    simpa using this
  subst calleeKind
  have unique := checkedModule_declarationParams_nodup checked found
  have calleeImage : Nonempty (LocalImage am { env := env, result := some resTy } (fun _ => True) entered.fnSym
      (entered.fWasm.toLocals ((words.map ConcreteValue.word32).map fun c => physicalOfLane c.toLaneValue))) := by
    rw [envEq]
    exact callee_entry_locals entered.paramOrder unique bsCount boundRel entered.adaptedFn
  obtain ⟨calleeImage⟩ := calleeImage
  obtain ⟨_, gCallee, _, _, calleeCheck⟩ := (Spec.checkModule_sound checked).typed.declarations decl declMem
  rw [isCode] at calleeCheck
  obtain ⟨calleeFlow, calleeValid⟩ := entered.validated
  have calleeHygiene : ImpureHygiene.BinderNamesUnique
      (env.map Prod.fst ++ [] ++ ImpureHygiene.codeBinders body) := by
    have hygienic := Array.all_eq_true_iff_forall_mem.mp (Spec.checkModule_sound checked).typed.hygiene decl declMem
    have names := ImpureHygiene.declHygienic_binderNamesUnique hygienic
    simp only [ImpureHygiene.declBinders, isCode] at names
    rw [envEq, List.append_nil]
    simpa [List.append_nil] using
      (binderNamesUnique_jmp_step (jcEnv := []) (jcJoins := []) rfl
        (by rw [Array.length_toList]; exact bsCount)
        (by simpa [ImpureHygiene.paramIds] using names)).2
  exact ⟨.next
    { n := n + 1
      time := time + 1
      decl := decl, declBody := body, fn := entered.fnSym
      labels := [], joinsCtx := [], checkLabels := [], curFlow := calleeFlow
      sc := { env := env, result := some resTy }, body := body
      sFrames := sf, rt := rt
      am := am, store := store, ls := _
      code := entered.fnSym.body, prog := entered.calleeProg
      outer := functionTerminal art.symbolic entered.fnSym
      curLabels := []
      restWasm := _
      resTy := resTy, retKind := k
      declMem := declMem, declCode := isCode
      lowered := entered.lowered, results := fun _ => resultsEq
      bodySub := .refl body
      checkCode := ⟨gCallee, calleeCheck⟩
      declTy := result, resEq := rfl, retSound := resultSound
      compiled := entered.compiled, emitted := entered.emitted
      validated := calleeValid, nodup := validateFunction_localsNodup hValidatedMod fnMem
      image := calleeImage, emptyStack := rfl
      kindSound := lowerDeclWithClosureCandidates_param_kindSound unique isCode entered.lowered plain bound
      hygiene := calleeHygiene, labelStack := .nil
      stackRel := .custom framed
      sourceAt := atNext
      traceRel := around.traceRel, worldEq := around.worldEq, hiddenWorld := around.hiddenWorld
      cachesRel := around.cachesRel, cacheLayout := st.cacheLayout, genuineLift := around.genuineLift
      amExt := around.amExt, heapRel := around.heapRel
      descriptors := around.descriptors, ready := around.ready
      idle := around.idle, dispatch := around.dispatch
      chargeKeep := around.chargeKeep, targetAt := atBody }
    (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩

end FirTalos.HostedSteps

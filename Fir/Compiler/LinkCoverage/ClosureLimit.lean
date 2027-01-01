import Fir.Compiler.LinkCoverage.TableLimit

/-!
# Widths of generated closure rows

A call of a one-argument closure also generates rows for other declarations.
The family below varies the arity of an unrelated declaration without varying
the source closure or its argument.
-/

namespace Fir.Compiler.LinkCoverageGeneral.ClosureLimit
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

private def unary (name : Name) (body : LCNF.Code .impure) : LCNF.Decl .impure := {
  name
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.object, borrow := false }]
  value := .code body
  inlineAttr? := none }

private def call : LCNF.Code .impure :=
  .let { fvarId := ⟨`f⟩, binderName := `f, type := LCNF.ImpureType.object,
         value := .pap `site #[] }
    (.let { fvarId := ⟨`r⟩, binderName := `r, type := LCNF.ImpureType.object,
            value := .fvar ⟨`f⟩ #[.fvar ⟨`u⟩] } (.return ⟨`r⟩))

private def site := unary `site call

private def arg (i : Nat) : LCNF.Param .impure := {
  fvarId := ⟨.num `pad i⟩
  binderName := `pad
  type := LCNF.ImpureType.object
  borrow := false }

private def wide (n : Nat) : LCNF.Decl .impure :=
  { unary `wide (.unreach LCNF.ImpureType.object) with params := ((List.range n).map arg).toArray }

def program (n : Nat) : ImpureProgram := {decls := #[site, wide n]}
def source (n : Nat) := Spec.Module.ofProgram (program n)
def entries : Array Name := #[`site]

private theorem names (n : Nat) :
    ImpureHygiene.BinderNamesUnique (ImpureHygiene.paramIds (wide n).params) := by
  simp only [ImpureHygiene.BinderNamesUnique, ImpureHygiene.paramIds, wide, List.toList_toArray,
    List.pairwise_map]
  exact List.nodup_range.imp (by intro a b h; simp [arg, h])

private theorem hygienic (n : Nat) : ImpureHygiene.declHygienic (wide n) = true := by
  have scopeObj (xs : List FVarId) :
      ImpureHygiene.exprScoped xs LCNF.ImpureType.object = true := by
    exact ImpureHygiene.exprScoped_const _ _ _
  have ok := (TableLimit.binderChecks _ (names n)).1
  simp only [ImpureHygiene.declHygienic, wide, unary, ImpureHygiene.codeBinders, List.append_nil,
    ImpureHygiene.codeScoped, scopeObj, Bool.and_true, Bool.and_eq_true, Array.all_eq_true',
    List.mem_toArray] at ok ⊢
  refine ⟨ok, ?_⟩
  rintro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact scopeObj _

private theorem siteHygienic : ImpureHygiene.declHygienic site = true := by
  simp [ImpureHygiene.declHygienic, site, unary, call, ImpureHygiene.paramIds,
    ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go,
    ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped] <;> decide +kernel

private theorem typedWide (n : Nat) :
    (Spec.Check.declaration .bits32 .leanC (program n) (wide n)).isOk = true := by
  let step := fun (vs : List (FVarId × ImpureType)) (p : LCNF.Param .impure) => do
    return (p.fvarId, ← Spec.Check.classify p.type) :: vs
  have added (xs : List Nat) (vs : List (FVarId × ImpureType)) :
      ∃ vs', (xs.map arg).foldlM step vs = .ok vs' := by
    induction xs generalizing vs with
    | nil => exact ⟨_, rfl⟩
    | cons x xs ih =>
        rw [List.map_cons, List.foldlM_cons]
        exact ih (((arg x).fvarId, .object) :: vs)
  obtain ⟨vs, hv⟩ := added (List.range n) []
  have ctx : Spec.Check.Context.addParams
      { arch := .bits32, limits := .leanC, program := program n, result := .object }
      (wide n).params = .ok
        { arch := .bits32, limits := .leanC, program := program n, result := .object, vars := vs } := by
    unfold Spec.Check.Context.addParams
    simp only [wide, List.foldlM_toArray]
    unfold step at hv
    rw [hv]
    rfl
  change (Spec.Check.Context.addParams _ (wide n).params >>= _).isOk = true
  rw [ctx]
  simp only [wide, unary, Spec.Check.code]
  rfl'

private theorem typed (n : Nat) :
    Spec.checkTypedImpureProgram .bits32 .leanC (program n) = true := by
  simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
  refine ⟨⟨by rfl, ?_⟩, ?_⟩
  · simp [program, siteHygienic, hygienic]
  · have hs : (Spec.Check.declaration .bits32 .leanC (program n) site).isOk = true := by
      change (Spec.Check.code {
        arch := .bits32, limits := .leanC, program := program n,
        result := .object, vars := [(⟨`u⟩, .object)] } call).isOk = true
      simp only [call, Spec.Check.code]
      rfl'
    simpa [Array.all_eq_true', program] using And.intro hs (typedWide n)

private theorem checked (n : Nat) (ne : 0 < n) :
    Spec.checkModule .bits32 (source n) = true := by
  have validWide : (source n).validDecl (wide n) = true := by
    have lookup : ((source n).metaOf `wide).boxedABI = Spec.boxedABI (wide n) := by rfl'
    have nz : (wide n).params.isEmpty = false := by simp [wide, Array.isEmpty, Nat.ne_of_gt ne]
    unfold Spec.Module.validDecl
    simp only [show (wide n).name = `wide from rfl, lookup, bne_self_eq_false, nz]
    rfl'
  have one : (source n).validDecl site = true := by rfl'
  simp only [Spec.checkModule, show (source n).program = program n from rfl, typed,
    show (source n).initOrder = [] from rfl, List.nodup_nil, decide_true, List.all_nil,
    Bool.and_true, Bool.true_and]
  simp [program, one, validWide]

private theorem notBoxed (n : Nat) (big : 65536 ≤ n) : Spec.boxedABI (wide n) = false := by
  simp [Spec.boxedABI, wide, Nat.not_lt.mpr big]

set_option maxRecDepth 3900 in
set_option maxHeartbeats 800000 in
private theorem siteCheck (n : Nat) :
    (Spec.RC.checkDeclClosures false true .bits32 (source n) [`site] `site).isOk = true := by
  let run := Spec.RC.runCodeCheck (mode := ⟨true,true,false,false,false,false⟩) true
    .bits32 (source n) [`site] .object (Spec.RC.parameters site.params.toList)
    call (Spec.RC.paramFacts site.params.toList)
  have ok : run.isOk = true := by
    simp only [run, Spec.RC.runCodeCheck, call, Spec.RC.checkCode, Spec.RC.checkStep]
    rfl'
  have body : (Spec.RC.runClosures true false false .bits32 (source n) [`site] .object
      (Spec.RC.parameters site.params.toList) call (Spec.RC.paramFacts site.params.toList)).isOk =
      true := by
    unfold Spec.RC.runClosures
    cases h : run with
    | ok _ => unfold run at h; rw [h]; rfl
    | error _ => simp [h, Except.isOk, Except.toBool] at ok
  conv => lhs; arg 1; whnf
  cases h : Spec.RC.runClosures true false false .bits32 (source n) [`site] .object
      (Spec.RC.parameters site.params.toList) call (Spec.RC.paramFacts site.params.toList) with
  | ok _ => erw [h]; rfl
  | error _ => simp [h, Except.isOk, Except.toBool] at body

set_option maxRecDepth 3500 in
set_option maxHeartbeats 600000 in
private theorem certified (n : Nat) (big : 65536 ≤ n) :
    (Spec.RC.certifyClosures false .bits32 (source n) `site).isOk = true := by
  have cap : Spec.RC.capable (source n) = [`site] := by
    have abi := notBoxed n big
    simp only [Spec.RC.capable, show (source n).program = program n from rfl, program,
      List.toList_toArray, List.filter_cons, abi, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl'
  have reach : Spec.RC.closureNames (source n) false [`site] = (true, [`site]) := by
    unfold Spec.RC.closureNames
    rw [cap]
    rfl'
  have cover : true = true → Spec.RC.Covered (source n) [`site] := by
    simp [Spec.RC.Covered, cap]
  unfold Spec.RC.certifyClosures
  rw [reach]
  dsimp only
  have split : Spec.RC.splitLending false (source n) [`site] = ([`site], []) := by rfl'
  rw [split]
  dsimp only
  have req : Spec.RC.require (true = true → Spec.RC.Covered (source n) [`site])
      "closure target" = .ok ⟨cover⟩ := by unfold Spec.RC.require; rw [dite_eq_left cover]
  rw [req]
  cases h : Spec.RC.checkDeclClosures false true .bits32 (source n) [`site] `site with
  | ok _ => rw [Spec.RC.checkAllClosures, h]; rfl'
  | error _ =>
      have c := siteCheck n
      simp [h, Except.isOk, Except.toBool] at c

private theorem supportedWide (n : Nat) : supportedDecl (program n) (wide n) = true := by
  let step := fun (ls : LocalKinds) (p : LCNF.Param .impure) => do
    if !abiTypeKnown p.type then none
    let k ← declarationParamKind? (program n) (wide n) p
    some (insertLocal ls p.fvarId k)
  have fold (xs : List Nat) (ls : LocalKinds) :
      ∃ ls', (xs.map arg).foldlM step ls = some ls' := by
    induction xs generalizing ls with
    | nil => exact ⟨_, rfl⟩
    | cons x xs ih =>
        rw [List.map_cons, List.foldlM_cons]
        exact ih (insertLocal ls (arg x).fvarId .object)
  obtain ⟨ls, hl⟩ := fold (List.range n) []
  have pars : addSupportedDeclarationParams? (program n) (wide n) = some ls := by
    unfold addSupportedDeclarationParams?
    rw [show (wide n).params = ((List.range n).map arg).toArray from rfl, List.foldlM_toArray]
    exact hl
  simp only [supportedDecl, hygienic, pars, Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨⟨(TableLimit.binderChecks _ (names n)).2, by rfl⟩, by rfl⟩, ?_⟩
  simp only [wide, unary, supportedCode, supportedCodeWithJoins]
  rfl'

private theorem supportedSite (n : Nat) : supportedDecl (program n) site = true := by
  simp only [supportedDecl, siteHygienic, Bool.true_and, Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  have pars : addSupportedDeclarationParams? (program n) site = some [(⟨`u⟩, .object)] := by rfl'
  rw [pars]
  simp only [site, unary, call, supportedCode, supportedCodeWithJoins]
  rfl'

private theorem supported (n : Nat) : WasmSupported (program n) := by
  unfold WasmSupported supportedProgram
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [Array.all_eq_true', program] using And.intro (supportedSite n) (supportedWide n)
  · simp only [closureFlowSafeProgram, Array.all_eq_true', program, List.mem_toArray,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      site, wide, unary, call, closureFlowSafeCode]
    exact ⟨by rfl', trivial⟩
  · simp only [reuseCapacitySafeProgram, Array.all_eq_true', program, List.mem_toArray,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      site, wide, unary, call, reuseCapacitySafeCode, reuseCapacityLetFacts?]
    exact ⟨trivial, trivial⟩

/-- Only the unary declaration is capable of being a source closure target. -/
theorem admission {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi)) (n : Nat)
    (big : 65536 ≤ n) :
    Accepted (source n) `site ∧ (binaryBackend lookup).Supported (source n).program entries := by
  have acc : Accepted (source n) `site := by
    refine ⟨?_, ?_⟩
    · have h : Spec.checkTier1Closures .bits32 (source n) `site = .ok () := by
        unfold Spec.checkTier1Closures
        cases Spec.checkTier1Ownership .bits32 (source n) `site with
        | ok _ => rfl
        | error _ =>
            simp only [checked n (by omega), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases h : Spec.RC.certifyClosures false .bits32 (source n) `site with
            | ok _ => rfl
            | error _ =>
                have c := certified n big
                simp [h, Except.isOk, Except.toBool] at c
      simp only [Spec.checkTier1Wide, h]
    · apply Unrefined.unrefined_of_program
      intro d hd p hp
      simp only [source, Spec.Module.ofProgram, program, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp only [site, unary, List.mem_toArray, List.mem_singleton] at hp
        subst p
        rfl
      · simp only [wide, List.mem_toArray, List.mem_map] at hp
        obtain ⟨i, _, rfl⟩ := hp
        rfl
  refine ⟨acc, ⟨validated_of_supported (supported n), by decide +kernel, ?_⟩, ?_⟩
  · intro e he
    simp only [entries, List.mem_toArray, List.mem_singleton] at he
    subst e
    exact ⟨site, by simp [source, Spec.Module.ofProgram, program], rfl, _, rfl⟩
  · intro d hd a hv
    simp only [source, Spec.Module.ofProgram, program, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> cases hv

private def context (n : Nat) (cache : Array Name) : Fir.Wasm.Context :=
  { program := program n, localKinds := [(⟨`u⟩,.object), (⟨`f⟩,.object), (⟨`r⟩,.object)],
    cachedDeclarations := cache }

private def dispatch (n : Nat) (cache : Array Name) :=
  compileClosureDispatch (context n cache) ⟨`r⟩ ⟨`f⟩ .object [.localGet ⟨`u⟩] #[.object]

private def fn (n : Nat) (cache : Array Name) : Function :=
  { name := `site, params := #[(⟨`u⟩, .object)], results := #[.object],
    locals := #[(⟨`f⟩,.object), (⟨`r⟩,.object)],
    body := [.call (.runtime (.partialApply `site 1 0 #[] .object)), .localSet ⟨`f⟩] ++
      (dispatch n cache ++ [.localSet ⟨`r⟩] ++ [.localGet ⟨`r⟩, .ret]) }

private theorem declared (n : Nat) (cache : Array Name) :
    lowerDeclWithClosureCandidates (program n) cache none site = .ok (some (fn n cache)) := by
  have c : compileCode (context n cache) call = .ok (fn n cache).body := by
    unfold call
    refine compileCode_let
      (valueCode := [.call (.runtime (.partialApply `site 1 0 #[] .object))])
      (restCode := dispatch n cache ++ [.localSet ⟨`r⟩] ++ [.localGet ⟨`r⟩, .ret]) ?_ ?_
    · rfl'
    refine compileCode_let (valueCode := dispatch n cache)
      (restCode := [.localGet ⟨`r⟩, .ret]) ?_ (compileCode_return (kind := .object) rfl)
    rfl'
  have hp : addDeclarationParams (program n) site = .ok [(⟨`u⟩,.object)] := by rfl'
  have hc : collectLocals [] call = .ok [(⟨`r⟩,.object), (⟨`f⟩,.object)] := by
    simp only [call, collectLocals, collectLocalKindInsertions]
    rfl'
  have hr : refineNamedCallLocalKinds (program n) [(⟨`r⟩,.object), (⟨`f⟩,.object)] call =
      .ok [(⟨`r⟩,.object), (⟨`f⟩,.object)] := by
    simp only [call, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates]
    rfl'
  have ht : effectiveDeclarationResultKind? site = some .object := rfl
  unfold lowerDeclWithClosureCandidates
  rw [show site.value = .code call from rfl, hp]
  unfold context at c
  simp only [hc, hr, ht, Bind.bind, Except.bind, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, c]
  rfl'

private theorem generated {n : Nat} {raw : Fir.Wasm.Module}
    (low : Fir.Wasm.lower (program n) = .ok raw)
    {op : RuntimeOp} (occurs : ∀ cache, ∃ i ∈ (fn n cache).body, HasRuntimeOpInstr op i) :
    op ∈ raw.runtimeOperations := by
  obtain ⟨decls, _, rows, _, _, _, eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
  let cache := cachedDeclarationNames (program n)
  have both : (program n).decls = [site, wide n].toArray := rfl
  dsimp only [Option.map, Option.getD] at rows eq
  have head : fn n cache ∈ decls := by
    rw [both, List.filterMapM_toArray, List.filterMapM_cons, declared] at rows
    cases t : [wide n].filterMapM (lowerDeclWithClosureCandidates (program n) cache none) with
    | error _ =>
        unfold cache at t
        simp only [t, Bind.bind, Except.bind, Functor.map, Except.map] at rows
        cases rows
    | ok fs =>
        unfold cache at t
        simp only [t, Bind.bind, Except.bind, Functor.map, Except.map, pure, Except.pure,
          Except.ok.injEq] at rows
        subst decls
        exact List.mem_toArray.mpr (List.mem_cons_self ..)
  rw [eq]
  simp only [loweredModule]
  apply mem_addDeclaredCacheOps_of_mem
  rw [← Array.mem_toList_iff]
  apply ((collectRuntimeOps_nodup_and_mem _).2 op).mpr
  obtain ⟨i, hi, has⟩ := occurs cache
  exact ⟨fn n cache, Array.mem_toList_iff.mpr (Array.mem_append.mpr (.inl head)), i, hi, has⟩

private theorem inChain {op : RuntimeOp} {row : List Instruction × List Instruction}
    {rows : List (List Instruction × List Instruction)} {final : List Instruction}
    (mem : row ∈ rows) (inside : Instruction.call (.runtime op) ∈ row.1 ∨
      Instruction.call (.runtime op) ∈ row.2) :
    ∃ i ∈ compileClosureCandidateChainFrom final rows, HasRuntimeOpInstr op i := by
  induction rows with
  | nil => cases mem
  | cons r rs ih =>
      change ∃ i ∈ r.1 ++ [.ifElse r.2 (compileClosureCandidateChainFrom final rs)],
        HasRuntimeOpInstr op i
      rcases List.mem_cons.mp mem with rfl | tail
      · rcases inside with h | h
        · exact ⟨_, List.mem_append_left _ h, by simp [HasRuntimeOpInstr]⟩
        · refine ⟨_, List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
          rw [HasRuntimeOpInstr]
          exact .inl ⟨_, h, by simp [HasRuntimeOpInstr]⟩
      · refine ⟨_, List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
        rw [HasRuntimeOpInstr]
        obtain ⟨i, hi, has⟩ := ih tail
        exact .inr ⟨i, hi, has⟩

private theorem paramKinds (n : Nat) :
    declarationParameterKinds? (program n) (wide n) = some (Array.replicate n .object) := by
  have kinds (xs : List Nat) :
      (xs.map arg).mapM (declarationParamKind? (program n) (wide n)) =
        some (List.replicate xs.length .object) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.map_cons, List.mapM_cons, ih, List.length_cons, List.replicate_succ]
        rfl'
  unfold declarationParameterKinds?
  rw [show (wide n).params = ((List.range n).map arg).toArray from rfl, List.mapM_toArray,
    kinds, List.length_range]
  rfl

private def captures (n fixed : Nat) :=
  compileFixedClosureFields ⟨`f⟩ (wide n) n fixed (Array.replicate n .object)

private def action (n fixed : Nat) : Instruction :=
  if fixed + 1 < n then
    .call (.runtime (.partialApply `wide n (fixed+1) (Array.replicate (fixed+1) .object) .object))
  else
    .call (.declaration `wide)

private def row (n fixed : Nat) : List Instruction × List Instruction :=
  ([.localGet ⟨`f⟩, .call (.runtime (.closureMatches `wide n fixed))],
   (captures n fixed ++ [.localGet ⟨`u⟩]) ++ [action n fixed, .localSet ⟨`r⟩])

private theorem candidate {n fixed : Nat} (lt : fixed < n) :
    row n fixed ∈ compileClosureCandidatesForTarget (program n) ⟨`r⟩ ⟨`f⟩ .object
      [.localGet ⟨`u⟩] #[.object] (wide n) := by
  have pos : ¬1 > n := by omega
  simp only [compileClosureCandidatesForTarget, paramKinds, Array.size_replicate,
    show #[AbiKind.object].isEmpty = false from rfl, show #[AbiKind.object].size = 1 from rfl,
    pos, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_filterMap.mpr ⟨fixed, List.mem_range.mpr (by omega), ?_⟩
  have cap : fixed + 1 ≤ n := lt
  have slice : fixed + 1 - fixed = 1 := by omega
  simp only [compileClosureCandidateAt, Array.size_replicate,
    show #[AbiKind.object].size = 1 from rfl, Nat.not_le.mpr lt, Nat.not_lt.mpr cap,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Array.extract_replicate,
    Nat.min_eq_left cap, slice]
  by_cases partialRow : fixed + 1 < n
  · simp only [partialRow, ↓reduceIte, row, action]
    rfl'
  · simp only [partialRow, ↓reduceIte, row, action]
    rfl'

variable {n fixed : Nat} {raw : Fir.Wasm.Module}

private theorem fromRow (low : Fir.Wasm.lower (program n) = .ok raw) (lt : fixed < n)
    {op : RuntimeOp} (inside : Instruction.call (.runtime op) ∈ (row n fixed).1 ∨
      Instruction.call (.runtime op) ∈ (row n fixed).2) : op ∈ raw.runtimeOperations := by
  apply generated low
  intro cache
  suffices ∃ i ∈ dispatch n cache, HasRuntimeOpInstr op i by
    obtain ⟨i, hi, has⟩ := this
    exact ⟨i, by simp [fn, hi], has⟩
  unfold dispatch compileClosureDispatch
  dsimp only
  suffices ∀ (rows : List (List Instruction × List Instruction)) (final : List Instruction),
      row n fixed ∈ rows →
      ∃ i ∈ compileClosureCandidateChainFrom final rows ++ [.localGet ⟨`r⟩],
        HasRuntimeOpInstr op i by
    refine this _ _ (List.mem_flatMap.mpr ⟨wide n, ?_, candidate lt⟩)
    simp [Fir.Wasm.Context.closureTargets, context, program]
  intro rows final mem
  obtain ⟨i, hi, has⟩ := inChain (final := final) mem inside
  exact ⟨i, List.mem_append_left _ hi, has⟩

/-- All potential fixed counts are tested, including unreachable ones. -/
theorem matchers (low : Fir.Wasm.lower (program n) = .ok raw) (lt : fixed < n) :
    RuntimeOp.closureMatches `wide n fixed ∈ raw.runtimeOperations := by
  exact fromRow low lt (.inl (by simp [row]))

theorem allocations (low : Fir.Wasm.lower (program n) = .ok raw) (lt : fixed + 1 < n) :
    RuntimeOp.partialApply `wide n (fixed+1) (Array.replicate (fixed+1) .object) .object ∈
      raw.runtimeOperations := by
  exact fromRow low (Nat.lt_of_succ_lt lt) (.inr (by simp [row, action, lt]))

theorem projections (low : Fir.Wasm.lower (program n) = .ok raw) (lt : fixed < n)
    {i : Nat} (hi : i < fixed) :
    RuntimeOp.closureProj `wide n fixed i .tobject ∈ raw.runtimeOperations := by
  apply fromRow low lt
  right
  apply List.mem_append_left
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp [compileFixedClosureField, Nat.lt_trans hi lt,
    closureProjectionKind, AbiKind.isObjectLike]
  rfl

/-- Distinct partial rows force distinct descriptors, even when only
one closure can be created by the source program. -/
theorem descriptorCount (low : Fir.Wasm.lower (program n) = .ok raw) :
    n ≤ raw.closureDescriptors.size := by
  have eq : raw.closureDescriptors = collectClosureDescriptors raw.runtimeOperations := by
    obtain ⟨_,_,_,_,_,_,eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
    rw [eq]; rfl
  have subset : List.range n ⊆ raw.closureDescriptors.toList.map Array.size := by
    intro i hi
    have mem : Array.replicate i AbiKind.object ∈ raw.closureDescriptors := by
      rw [eq]
      cases i with
      | zero =>
          refine (CoreCoverage.descriptorSpec _).2 (.partialApply `site 1 0 #[] .object)
            (generated low ?_) _ rfl
          intro cache
          refine ⟨.call (.runtime (.partialApply `site 1 0 #[] .object)), by simp [fn], ?_⟩
          simp [HasRuntimeOpInstr]
      | succ k => exact (CoreCoverage.descriptorSpec _).2 _ (allocations low (List.mem_range.mp hi)) _ rfl
    exact List.mem_map.mpr ⟨_, Array.mem_toList_iff.mpr mem, Array.size_replicate⟩
  simpa using List.nodup_range.length_le_of_subset subset

/-- The first number of object captures whose allocation does not fit in wasm32. -/
def firstOverflow : Nat := (UInt32.size - Concrete.headerBytes) / Concrete.captureSlotBytes

theorem allocation_limit :
    CoreCoverage.CapturesFit (firstOverflow - 1) ∧ ¬CoreCoverage.CapturesFit firstOverflow := by
  change _ < _ ∧ ¬_ < _
  decide +kernel

/-- Even though the only source closure has arity one, the final partial row
for an unrelated target needs space for all but one of its parameters. -/
theorem necessary (low : Fir.Wasm.lower (program n) = .ok raw) (core : CoreLinkableModule raw) :
    n ≤ firstOverflow := by
  apply Nat.le_of_not_gt
  intro tooMany
  have two : 2 ≤ n := by
    have : 1 ≤ firstOverflow := by decide
    omega
  have fit := (CoreCoverage.fits_of_core
    (core.1 _ (allocations (fixed := n - 2) low (by omega)))).2
  rw [Array.size_replicate] at fit
  exact allocation_limit.2 (fit.mono (by omega))

theorem obstruction {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi))
    (above : firstOverflow < n) :
    Accepted (source n) `site ∧ (binaryBackend lookup).Supported (program n) entries ∧
    ∃ raw, Fir.Wasm.lower (program n) = .ok raw ∧
      RuntimeOp.closureMatches `wide n 0 ∈ raw.runtimeOperations ∧
      RuntimeOp.partialApply `wide n firstOverflow (Array.replicate firstOverflow .object) .object ∈
        raw.runtimeOperations ∧ ¬CoreLinkableModule raw := by
  have bound : 65536 ≤ firstOverflow := by decide
  obtain ⟨acc, sup⟩ := admission lookup n (by omega)
  obtain ⟨raw, low⟩ := lower_ok_of_validated sup.1.1
  refine ⟨acc, sup, raw, low, matchers low (by omega), ?_, fun h => ?_⟩
  · have eq : firstOverflow - 1 + 1 = firstOverflow := by omega
    simpa only [eq] using allocations (fixed := firstOverflow - 1) low (by omega)
  · exact Nat.not_lt_of_le (necessary low h) above

/-- The actual allocation builder rejects the first oversized capture vector
even when its descriptor was found and its ID fits. -/
theorem allocation_failure (indices : Std.HashMap (Array AbiKind) Nat) (ord id : Nat)
    (fields : Array AbiKind) (count : fields.size = firstOverflow)
    (found : indices[fields]? = some id) (small : id < UInt32.size) :
    ResidentClosureAllocation.partialApplicationFunction indices ord fields .object =
      .error (.metadataOverflow .closureBytes UInt32.size) := by
  have bound : firstOverflow < UInt32.size := by decide
  have size : (Concrete.ClosureLayout.ofCaptures fields).allocationBytes = UInt32.size := by
    simp only [Concrete.ClosureLayout.ofCaptures, count]
    rfl
  simp only [ResidentClosureAllocation.partialApplicationFunction, rcaPapFnForKey,
    show AbiKind.object.isObjectLike = true from rfl, ↓reduceIte, Std.HashMap.get?_eq_getElem?,
    found, rcaCheckedWord, small, size, count, bound,
    Nat.lt_irrefl]
  rfl'

theorem projection_failure (globals : rrClosureAppGlobals) (own recycle : Bool) :
    rrClosureProjFn globals own firstOverflow .tobject recycle =
      .error (.projectionOffsetOverflow UInt32.size) := by
  rfl'

/-- The failed arity check occurs with a real dispatch hit and at most
two dispatch entries. The descriptor vector itself has at least n entries. -/
theorem arity_failure (accepted : Accepted (source n) `site)
    (low : Fir.Wasm.lower (program n) = .ok raw) (over : UInt32.size ≤ n) (own : Bool) :
    raw.closureDispatch.size ≤ 2 ∧ n ≤ raw.closureDescriptors.size ∧
    rrClosureMatchFn raw.closureDispatch own (.closureMatches `wide n 0) =
      .error (.closureMetadataOverflow .closureArity n) := by
  have small : raw.closureDispatch.size ≤ 2 :=
    CoreCoverage.dispatchSize accepted (validated_of_supported (supported n)) low
  refine ⟨small, descriptorCount low, ?_⟩
  have pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < UInt32.size) over
  have mem : `wide ∈ raw.closureDispatch := by
    have eq : raw.closureDispatch = collectClosureDispatch raw.runtimeOperations := by
      obtain ⟨_,_,_,_,_,_,eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
      rw [eq]; rfl
    rw [eq]
    exact (CoreCoverage.dispatchSpec _).2 _ (matchers low pos) _ rfl
  have found := Array.findIdx?_eq_some_of_exists (xs := raw.closureDispatch) (p := (· == `wide))
    ⟨`wide, mem, by simp⟩
  have idx := (Array.findIdx?_eq_some_iff_getElem.mp found).1
  have size : raw.closureDispatch.findIdx (· == `wide) < UInt32.size :=
    Nat.lt_trans (Nat.lt_of_lt_of_le idx small) (by decide)
  simp only [rrClosureMatchFn, ResidentRuntime.closureMatchName?,
    ResidentRuntime.closureMatchCoordinate?, found, Option.map, rrCheckedClosureWord,
    size, Nat.not_lt.mpr over, ↓reduceIte]
  rfl'

end Fir.Compiler.LinkCoverageGeneral.ClosureLimit

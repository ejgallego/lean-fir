import Fir.Compiler.LinkCoverage.TableLimit

/-!
# Distinct descriptors at a single target

Each auxiliary body captures 32 objects at the same target. Some arguments
are declared as objects and some as arbitrary boxed values. The effective
capture kinds record the choice at each position.
-/

namespace Fir.Compiler.LinkCoverageGeneral.DescriptorLimit
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

open TableLimit

private def slot (i : Nat) : LCNF.Param .impure := {
  fvarId := ⟨.num `slot i⟩
  binderName := `slot
  type := LCNF.ImpureType.object
  borrow := false }

private def target :=
  { unary `target (.unreach LCNF.ImpureType.object) with params := ((List.range 33).map slot).toArray }

private def arg (i k : Nat) : LCNF.Arg .impure :=
  if i.testBit k then .fvar ⟨`t⟩ else .fvar ⟨`u⟩

private def args (i : Nat) := ((List.range 32).map (arg i)).toArray

private def call (i : Nat) : LCNF.Code .impure :=
  .let { fvarId := ⟨`t⟩, binderName := `t, type := LCNF.ImpureType.tobject,
         value := .pap `target #[] }
    (.let { fvarId := ⟨`r⟩, binderName := `r, type := LCNF.ImpureType.object,
            value := .pap `target (args i) } (.return ⟨`r⟩))

private def aux (i : Nat) := unary (.num `d i) (call i)

def program (n : Nat) : ImpureProgram :=
  {decls := (entry :: target :: (List.range n).map aux).toArray}

def source (n : Nat) := Spec.Module.ofProgram (program n)
def seed : RuntimeOp := .partialApply `target 33 0 #[] .tobject

def kind (i k : Nat) : AbiKind := if i.testBit k then .tobject else .object
def shape (i : Nat) := ((List.range 32).map (kind i)).toArray
def op (i : Nat) : RuntimeOp := .partialApply `target 33 32 (shape i) .object

private def rest (n : Nat) := target :: (List.range n).map aux

private theorem unique (n : Nat) : (program n).NamesUnique := by
  simp only [Program.NamesUnique, program, List.toList_toArray, List.pairwise_cons,
    List.pairwise_map, List.mem_cons, List.mem_map, forall_eq_or_imp]
  refine ⟨?_, ?_, List.nodup_range.imp (by intro a b h; simp [aux, unary, h])⟩
  · simp [entry, unary, aux, target]
  · simp [unary, aux, target]

private theorem findTarget (n : Nat) : (program n).findDecl? `target = some target := by
  unfold Program.findDecl?
  simp only [← Array.find?_toList, program, List.find?_cons]
  rfl

private theorem findAux {n i : Nat} (hi : i < n) :
    (program n).findDecl? (.num `d i) = some (aux i) := by
  have found (xs : List Nat) (mem : i ∈ xs) :
      (xs.map aux).find? (fun d => d.name == .num `d i) = some (aux i) := by
    induction xs with
    | nil => cases mem
    | cons j xs ih =>
        by_cases h : j = i
        · subst j
          simp [show (aux i).name = .num `d i from rfl]
        have ne : (aux j).name ≠ .num `d i := by simp [aux, unary, h]
        rw [List.map_cons, List.find?_cons, beq_eq_false_iff_ne.mpr ne]
        exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
  unfold Program.findDecl?
  rw [← Array.find?_toList, program, List.toList_toArray, List.find?_cons, List.find?_cons]
  exact found _ (List.mem_range.mpr hi)

theorem shape_injective {i j : Nat} (hi : i < UInt32.size) (hj : j < UInt32.size)
    (eq : shape i = shape j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases lt : k < 32
  · have eqk := congrArg (fun a => a[k]?) eq
    simp [shape, lt] at eqk
    cases a : i.testBit k <;> cases b : j.testBit k <;> simp_all [kind]
  · have pow : UInt32.size ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt lt)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi pow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj pow)]

private theorem hygienic (i : Nat) : ImpureHygiene.declHygienic (aux i) = true := by
  have scope : ImpureHygiene.argsScoped [⟨`t⟩, ⟨`u⟩] (args i) = true := by
    apply Array.all_eq_true'.mpr
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hx)
    unfold arg
    split <;> decide +kernel
  simp [ImpureHygiene.declHygienic, aux, unary, call, ImpureHygiene.paramIds,
    ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go,
    ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped, scope] <;> decide +kernel

private theorem targetHygienic : ImpureHygiene.declHygienic target = true := by
  have scopeObj (xs : List FVarId) :
      ImpureHygiene.exprScoped xs LCNF.ImpureType.object = true := by
    exact ImpureHygiene.exprScoped_const _ _ _
  have uniqueParams : ImpureHygiene.BinderNamesUnique (ImpureHygiene.paramIds target.params) := by
    simp only [ImpureHygiene.BinderNamesUnique, ImpureHygiene.paramIds, target, List.toList_toArray,
      List.pairwise_map]
    exact List.nodup_range.imp (by intro a b h; simp [slot, h])
  have ok := (binderChecks _ uniqueParams).1
  simp only [ImpureHygiene.declHygienic, target, unary, ImpureHygiene.codeBinders, List.append_nil,
    ImpureHygiene.codeScoped, scopeObj, Bool.and_true, Bool.and_eq_true, Array.all_eq_true',
    List.mem_toArray] at ok ⊢
  refine ⟨ok, ?_⟩
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact scopeObj _

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem readyTarget (n : Nat) : Ready (rest n) target := by
  refine ⟨?_, ?_, ?_, _, rfl, ?_, ?_⟩
  · rfl'
  · change (source n).validDecl target = true
    simp only [Spec.Module.validDecl, source, Spec.Module.ofProgram,
      show target.name = `target from rfl, findTarget n]
    rfl'
  · change supportedDecl (program n) target = true
    simp only [supportedDecl, targetHygienic, Bool.true_and]
    rfl'
  · simp
  · simp [reuseCapacitySafeCode]

private def g (n : Nat) : Spec.Check.Context :=
  { arch := .bits32, limits := .leanC, program := program n, result := .object,
    vars := [(⟨`t⟩, .object), (⟨`u⟩, .object)] }

set_option maxRecDepth 3000 in
private theorem argCheck (n i : Nat) :
    (g n).args (target.params.extract 0 (args i).size) (args i) = .ok () := by
  unfold Spec.Check.Context.args
  simp only [args, List.size_toArray, List.length_map, List.length_range, Array.size_extract,
    show target.params.size = 33 from rfl]
  have actual (k : Nat) : (g n).arg (arg i k) = .ok .object := by
    unfold arg
    split <;> rfl'
  simp only [List.forIn_toArray, List.forIn_map, actual]
  rfl'

private theorem typedAux (n i : Nat) :
    (Spec.Check.declaration .bits32 .leanC (program n) (aux i)).isOk = true := by
  have letCall : Spec.Check.letDecl (g n) .object (.pap `target (args i)) = .ok () := by
    have find : (g n).program.findDecl? `target = some target := findTarget n
    simp only [Spec.Check.letDecl, find, argCheck]
    rfl'
  have first : Spec.Check.letDecl {
      arch := .bits32, limits := .leanC, program := program n,
      result := .object, vars := [(⟨`u⟩,.object)] } .tobject (.pap `target #[]) = .ok () := by
    simp only [Spec.Check.letDecl, findTarget n]
    rfl'
  change (Spec.Check.code {
    arch := .bits32, limits := .leanC, program := program n,
    result := .object, vars := [(⟨`u⟩,.object)] } (call i)).isOk = true
  simp only [call, Spec.Check.code, show Spec.Check.classify LCNF.ImpureType.tobject =
    .ok .tobject from rfl, show Spec.Check.classify LCNF.ImpureType.object = .ok .object from rfl,
    Bind.bind, Except.bind, first, Spec.Check.produced]
  erw [letCall]
  rfl'

private def triple (i k : Nat) := ((slot k, arg i k), AbiKind.object)

private theorem pairs (i : Nat) :
    (((target.params.extract 0 (args i).size).zip (args i)).zip
      ((Array.replicate 33 AbiKind.object).extract 0 (args i).size)) =
    ((List.range 32).map (triple i)).toArray := by
  ext j hj hj' <;> simp [target, args, triple]

private def locals : LocalKinds := [(⟨`t⟩,.tobject), (⟨`u⟩,.object)]

private theorem argKinds (i : Nat) :
    (args i).mapM (supportedArgKind? locals) = some (shape i) := by
  have each (k : Nat) : supportedArgKind? locals (arg i k) = some (kind i k) := by
    unfold arg kind
    split <;> rfl'
  have go (xs : List Nat) :
      (xs.map (arg i)).mapM (supportedArgKind? locals) = some (xs.map (kind i)) := by
    induction xs with
    | nil => rfl
    | cons k ks ih =>
        rw [List.map_cons, List.mapM_cons, each, ih]
        rfl
  unfold args shape
  rw [List.mapM_toArray, go]
  rfl

private theorem partialArgs (i : Nat) :
    supportedPartialArgumentKinds? locals (target.params.extract 0 (args i).size)
      (args i) ((Array.replicate 33 AbiKind.object).extract 0 (args i).size) = some (shape i) := by
  let check := fun p : (LCNF.Param .impure × LCNF.Arg .impure) × AbiKind => do
    let actual ← supportedArgKind? locals p.1.2
    let actual := match abiValueKind? p.1.1.type with
      | none => AbiKind.erased
      | some _ => actual
    if actual.leanCompatible p.2 then some actual else none
  have each (k : Nat) : check (triple i k) = some (kind i k) := by
    unfold triple arg kind
    split <;> rfl'
  have go (xs : List Nat) : (xs.map (triple i)).mapM check = some (xs.map (kind i)) := by
    induction xs with
    | nil => rfl
    | cons k ks ih =>
        rw [List.map_cons, List.mapM_cons, each, ih]
        rfl
  have len : (args i).size = 32 := by simp [args]
  have ok : ((target.params.extract 0 (args i).size).size != (args i).size ||
      (args i).size != ((Array.replicate 33 AbiKind.object).extract 0 (args i).size).size) = false := by
    rw [len]
    rfl
  unfold supportedPartialArgumentKinds?
  simp only [ok, Bool.false_eq_true, ↓reduceIte, pairs, List.mapM_toArray]
  change (List.toArray <$> ((List.range 32).map (triple i)).mapM check) = _
  rw [go]
  rfl

private theorem supportedAux (n i : Nat) : supportedDecl (program n) (aux i) = true := by
  have params : declarationParameterKinds? (program n) target = some (Array.replicate 33 .object) := by
    rfl'
  have second : supportedPartialApply (program n) locals .object `target (args i) = true := by
    simp only [supportedPartialApply, findTarget n, argKinds, params]
    rw [show (shape i).size = (args i).size by simp [shape, args], partialArgs]
    rfl'
  have first : supportedPartialApply (program n) [(⟨`u⟩,.object)] .tobject `target #[] = true := by
    simp only [supportedPartialApply, findTarget n]
    rfl'
  have pars : addSupportedDeclarationParams? (program n) (aux i) = some [(⟨`u⟩, .object)] := by rfl'
  simp only [supportedDecl, hygienic, pars, Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨⟨by rfl, by rfl⟩, by rfl⟩, ?_⟩
  simp only [aux, unary, call, supportedCode, supportedCodeWithJoins,
    supportedLetDeclKind?, show abiValueKind? LCNF.ImpureType.object = some .object from rfl,
    show abiValueKind? LCNF.ImpureType.tobject = some .tobject from rfl,
    Bind.bind, Option.bind, first, ↓reduceIte]
  erw [second]
  rfl'

theorem admission {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi)) (n : Nat) :
    Accepted (source n) `main ∧ (binaryBackend lookup).Supported (program n) #[`main] := by
  apply TableLimit.admission lookup (ds := rest n) (unique n)
  intro d hd
  rcases List.mem_cons.mp hd with rfl | other
  · exact readyTarget n
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp other
  refine ⟨typedAux n i, ?_, supportedAux n i, call i, rfl, ?_, ?_⟩
  · change (source n).validDecl (aux i) = true
    simp only [Spec.Module.validDecl, source, Spec.Module.ofProgram,
      show (aux i).name = .num `d i from rfl, findAux (List.mem_range.mp hi)]
    rfl'
  · simp [call, closureFlowSafeCode, closureApplicationSafe]
  · simp [call, reuseCapacitySafeCode, reuseCapacityLetFacts?]

private def context (n : Nat) (cache : Array Name) : Fir.Wasm.Context :=
  { program := program n, localKinds := [(⟨`u⟩,.object), (⟨`t⟩,.tobject), (⟨`r⟩,.object)],
    cachedDeclarations := cache }

private def getArg (i k : Nat) : Instruction :=
  if i.testBit k then .localGet ⟨`t⟩ else .localGet ⟨`u⟩

private theorem partialCode (n i : Nat) (cache : Array Name) :
    compilePartialArguments (context n cache) target (args i) =
      .ok ((List.range 32).map (getArg i), shape i) := by
  let step := fun (st : List Instruction × Array AbiKind)
      (p : (LCNF.Param .impure × LCNF.Arg .impure) × AbiKind) => do
    let (a,t) ← compilePartialArgument (context n cache) p.1.1 p.2 p.1.2
    return (st.1 ++ a, st.2.push t)
  have each (k : Nat) (st : List Instruction × Array AbiKind) :
      step st (triple i k) = .ok (st.1 ++ [getArg i k], st.2.push (kind i k)) := by
    unfold triple arg getArg kind
    split <;> rfl'
  have go (xs : List Nat) (code : List Instruction) (ks : Array AbiKind) :
      (xs.map (triple i)).foldlM step (code,ks) =
        .ok (code ++ xs.map (getArg i), ks ++ (xs.map (kind i)).toArray) := by
    induction xs generalizing code ks with
    | nil => simp; rfl
    | cons k ks' ih =>
        rw [List.map_cons, List.foldlM_cons, each]
        simp only [Bind.bind, Except.bind]
        rw [ih]
        rw [List.map_cons, List.map_cons, List.append_assoc, List.singleton_append,
          List.toArray_cons, Array.append_singleton_assoc]
  have ok : ¬(args i).size > target.params.size := by
    simp [args, show target.params.size = 33 from rfl]
  have params : checkedDeclarationParameterKinds (program n) target =
      .ok (Array.replicate 33 .object) := by rfl'
  unfold compilePartialArguments
  simp only [ok, ↓reduceIte, show (context n cache).program = program n from rfl, params,
    Bind.bind, Except.bind, pairs, List.foldlM_toArray]
  simpa [shape, step, Bind.bind, Except.bind] using go (List.range 32) [] #[]

private def instructions (i : Nat) : List Instruction :=
  [.call (.runtime seed)] ++ [.localSet ⟨`t⟩] ++
    (((List.range 32).map (getArg i) ++ [.call (.runtime (op i))]) ++ [.localSet ⟨`r⟩] ++
      [.localGet ⟨`r⟩, .ret])

private def fn (i : Nat) : Function :=
  { name := .num `d i, params := #[(⟨`u⟩, .object)], results := #[.object],
    locals := #[(⟨`t⟩,.tobject), (⟨`r⟩,.object)], body := instructions i }

private theorem declaredAux (n i : Nat) (cache : Array Name) :
    lowerDeclWithClosureCandidates (program n) cache none (aux i) = .ok (some (fn i)) := by
  have c : compileCode (context n cache) (call i) = .ok (fn i).body := by
    have find : (context n cache).program.findDecl? `target = some target := findTarget n
    let argsCode := (List.range 32).map (getArg i)
    unfold call
    refine compileCode_let (valueCode := [.call (.runtime seed)])
      (restCode := (argsCode ++ [.call (.runtime (op i))]) ++ [.localSet ⟨`r⟩] ++
        [.localGet ⟨`r⟩, .ret]) ?_ ?_
    · simp only [compileLetValue, find]
      rfl'
    refine compileCode_let (valueCode := argsCode ++ [.call (.runtime (op i))])
      (restCode := [.localGet ⟨`r⟩, .ret]) ?_ ?_
    · simp only [compileLetValue, find, partialCode]
      rfl'
    apply compileCode_return (kind := .object)
    rfl'
  have hp : addDeclarationParams (program n) (aux i) = .ok [(⟨`u⟩,.object)] := by rfl'
  have hc : collectLocals [] (call i) = .ok [(⟨`r⟩,.object), (⟨`t⟩,.tobject)] := by
    simp only [call, collectLocals, collectLocalKindInsertions]
    rfl'
  have hr : refineNamedCallLocalKinds (program n) [(⟨`r⟩,.object), (⟨`t⟩,.tobject)] (call i) =
      .ok [(⟨`r⟩,.object), (⟨`t⟩,.tobject)] := by
    simp only [call, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates]
    rfl'
  have ht : effectiveDeclarationResultKind? (aux i) = some .object := rfl
  unfold lowerDeclWithClosureCandidates
  rw [show (aux i).value = .code (call i) from rfl, hp]
  unfold context at c
  simp only [hc, hr, ht, Bind.bind, Except.bind, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, c]
  rfl'

private def targetFn : Function :=
  { name := `target, params := ((List.range 33).map fun i => ((slot i).fvarId, .object)).toArray,
    results := #[.object], locals := #[], body := [.unreachable] }

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
private theorem declaredTarget (n : Nat) (cache : Array Name) :
    lowerDeclWithClosureCandidates (program n) cache none target = .ok (some targetFn) := by
  have hc : collectLocals [] (.unreach LCNF.ImpureType.object) = .ok [] := by
    simp only [collectLocals, collectLocalKindInsertions]
    rfl'
  have hr : refineNamedCallLocalKinds (program n) [] (.unreach LCNF.ImpureType.object) =
      .ok [] := by
    simp only [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates]
    rfl'
  have ht : effectiveDeclarationResultKind? target = some .object := rfl
  have hp : addDeclarationParams (program n) target = .ok targetFn.params.toList.reverse := by rfl'
  unfold lowerDeclWithClosureCandidates
  rw [show target.value = .code (.unreach LCNF.ImpureType.object) from rfl, hp]
  simp only [hc, hr, ht, Bind.bind, Except.bind, List.reverse_reverse, List.reverse_nil,
    List.append_nil, compileCode_unreach]
  rfl'

private theorem declared (n : Nat) (cache : Array Name) :
    (rest n).filterMapM (lowerDeclWithClosureCandidates (program n) cache none) =
      .ok (targetFn :: (List.range n).map fn) := by
  have mapped (xs : List Nat) :
      (xs.map aux).filterMapM (lowerDeclWithClosureCandidates (program n) cache none) =
        .ok (xs.map fn) := by
    induction xs with
    | nil => simp; rfl
    | cons x xs ih =>
        rw [List.map_cons, List.filterMapM_cons, declaredAux, ih]
        rfl
  rw [rest, List.filterMapM_cons, declaredTarget, mapped]
  rfl

private theorem argumentCount (i : Nat) (xs : List Nat) (tail : List Instruction) :
    Instruction.applyCountCode (xs.map (getArg i) ++ tail) = Instruction.applyCountCode tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have zero : Instruction.applyCount (getArg i x) = 0 := by
        unfold getArg
        split <;> simp [Instruction.applyCount]
      rw [List.map_cons, List.cons_append, Instruction.applyCountCode, zero, Nat.zero_max, ih]

variable {n : Nat} {raw : Fir.Wasm.Module}

private theorem ops (low : Fir.Wasm.lower (program n) = .ok raw) :
    raw.runtimeOperations = collectRuntimeOps (mainFn :: targetFn :: (List.range n).map fn).toArray := by
  apply TableLimit.operations (ds := rest n) low _ (declared n)
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · simp [targetFn, Instruction.applyCountCode, Instruction.applyCount]
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    simp [fn, instructions, List.append_assoc, Instruction.applyCountCode, Instruction.applyCount,
      argumentCount]
  · apply TableLimit.noCache_of_noCalls_nonempty
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · intro acc; simp [collectCachedCallsCode]
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
      intro acc; simp [call, collectCachedCallsCode]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · rfl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
      rfl

private def collect (capacity n : Nat) :=
  ((List.range n).map fn).foldl (fun st f =>
    f.body.foldl collectRuntimeOpsFrom.collectInstruction st)
    (#[], Std.HashSet.emptyWithCapacity capacity)

private theorem getArgFold (i : Nat) (xs : List Nat) (st : Array RuntimeOp × Std.HashSet RuntimeOp) :
    (xs.map (getArg i)).foldl collectRuntimeOpsFrom.collectInstruction st = st := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
      rw [List.map_cons, List.foldl_cons]
      have id : collectRuntimeOpsFrom.collectInstruction st (getArg i k) = st := by
        unfold getArg
        split <;> simp [collectRuntimeOpsFrom.collectInstruction]
      rw [id, ih]

private theorem distinct {i j : Nat} (hi : i < UInt32.size) (hj : j < UInt32.size) :
    op i = op j ↔ i = j := by
  simp only [op, RuntimeOp.partialApply.injEq, true_and, and_true]
  exact ⟨shape_injective hi hj, congrArg _⟩

private theorem collected (capacity n : Nat) (bound : n + 1 ≤ UInt32.size) :
    (collect capacity (n+1)).1 = (seed :: (List.range (n+1)).map op).toArray ∧
    seed ∈ (collect capacity (n+1)).2 ∧
    ∀ i, i < UInt32.size → (op i ∈ (collect capacity (n+1)).2 ↔ i < n+1) := by
  induction n with
  | zero =>
      have ne : ∀ i, seed ≠ op i := by simp [seed, op]
      have diff : ((Std.HashSet.emptyWithCapacity capacity).insert seed).contains (op 0) = false :=
        Std.HashSet.contains_eq_false_iff_not_mem.mpr (by simp [ne])
      simp only [collect, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
        List.map_nil, List.foldl_cons, List.foldl_nil, fn, instructions, List.foldl_append,
        getArgFold, collectRuntimeOpsFrom.collectInstruction, Std.HashSet.contains_emptyWithCapacity,
        diff, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, by simp, ?_⟩
      intro i hi
      simp [ne, distinct (by decide : 0 < UInt32.size) hi]
      omega
  | succ n ih =>
      obtain ⟨ops, seedMem, seen⟩ := ih (by omega)
      have found : (collect capacity (n+1)).2.contains seed = true := by simpa using seedMem
      have fresh : (collect capacity (n+1)).2.contains (op (n+1)) = false :=
        Std.HashSet.contains_eq_false_iff_not_mem.mpr (by simp [seen _ bound])
      have step : collect capacity (n+1+1) =
          ((collect capacity (n+1)).1.push (op (n+1)),
           (collect capacity (n+1)).2.insert (op (n+1))) := by
        unfold collect at *
        rw [List.range_succ, List.map_append, List.foldl_append]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, fn, instructions,
          List.foldl_append, getArgFold, collectRuntimeOpsFrom.collectInstruction,
          found, fresh, Bool.false_eq_true, ↓reduceIte]
      rw [step]
      refine ⟨?_, by simp [seedMem], ?_⟩
      · rw [List.range_succ (n := n+1), List.map_append]
        simp [ops]
      · intro i hi
        simp [seen i hi, distinct (i := n+1) bound hi]
        omega

theorem operations (low : Fir.Wasm.lower (program (n+1)) = .ok raw) (bound : n + 1 ≤ UInt32.size) :
    raw.runtimeOperations = (seed :: (List.range (n+1)).map op).toArray := by
  rw [ops low]
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, mainFn, targetFn, collectRuntimeOpsFrom.collectInstruction]
  exact (collected _ n bound).1

private theorem targetTable (n : Nat) :
    collectClosureDispatch (seed :: (List.range n).map op).toArray = #[`target] := by
  induction n with
  | zero =>
      simp [collectClosureDispatch, List.range_zero, seed, RuntimeOp.closureTarget?]
  | succ n ih =>
      simp only [collectClosureDispatch, List.foldl_toArray, List.foldl_cons] at *
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      simp [op, RuntimeOp.closureTarget?]

private theorem descriptorTable (n : Nat) (bound : n ≤ UInt32.size) :
    collectClosureDescriptors (seed :: (List.range n).map op).toArray =
      (#[] :: (List.range n).map shape).toArray := by
  induction n with
  | zero =>
      simp [collectClosureDescriptors, List.range_zero, seed,
        RuntimeOp.closureDescriptor?]
  | succ n ih =>
      have nonempty : shape n ≠ #[] := by
        intro e
        have := congrArg Array.size e
        simp [shape] at this
      have fresh : (#[] :: (List.range n).map shape).toArray.contains (shape n) = false := by
        simp only [← Bool.not_eq_true, Array.contains_iff_mem, List.mem_toArray, List.mem_cons,
          List.mem_map, List.mem_range]
        rintro (eq | ⟨i, hi, e⟩)
        · exact nonempty eq
        · exact (Nat.ne_of_lt hi) (shape_injective (by omega) bound e)
      simp only [collectClosureDescriptors, List.foldl_toArray, List.foldl_cons] at *
      rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
        show (op n).closureDescriptor? = some (shape n) from rfl, fresh, Bool.false_eq_true, ↓reduceIte]
      simp

theorem dispatch (low : Fir.Wasm.lower (program (n+1)) = .ok raw) (bound : n + 1 ≤ UInt32.size) :
    raw.closureDispatch = #[`target] := by
  have eq : raw.closureDispatch = collectClosureDispatch raw.runtimeOperations := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
    rfl
  rw [eq, operations low bound, targetTable]

theorem descriptors (low : Fir.Wasm.lower (program (n+1)) = .ok raw) (bound : n + 1 ≤ UInt32.size) :
    raw.closureDescriptors = (#[] :: (List.range (n+1)).map shape).toArray := by
  have eq : raw.closureDescriptors = collectClosureDescriptors raw.runtimeOperations := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
    rfl
  rw [eq, operations low bound, descriptorTable _ bound]

theorem individually (low : Fir.Wasm.lower (program (n+1)) = .ok raw)
    (bound : n + 1 ≤ UInt32.size) :
    ∀ x ∈ raw.runtimeOperations, CoreLinkableRuntimeOp x := by
  rw [operations low bound]
  intro x hx
  rcases List.mem_cons.mp (List.mem_toArray.mp hx) with rfl | restMem
  · simp only [seed, CoreLinkableRuntimeOp]
    decide +kernel
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp restMem
  have size : (shape i).size = 32 := by simp [shape]
  simp only [op, CoreLinkableRuntimeOp, Concrete.ClosureLayout.ofCaptures, size]
  decide +kernel

theorem core_iff (low : Fir.Wasm.lower (program (n+1)) = .ok raw) (bound : n + 1 ≤ UInt32.size) :
    CoreLinkableModule raw ↔ n + 2 < UInt32.size := by
  have count : raw.closureDescriptors.size = n + 2 := by simp [descriptors low bound]
  constructor
  · intro h
    exact count ▸ h.2.2.1
  · intro lt
    refine ⟨individually low bound, ?_, count ▸ lt, ?_⟩
    · rw [dispatch low bound]; decide
    intro fields hf
    rw [descriptors low bound] at hf
    rcases List.mem_cons.mp (List.mem_toArray.mp hf) with rfl | mem
    · decide
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    rw [show (shape i).size = 32 from by simp [shape]]
    decide

theorem index (low : Fir.Wasm.lower (program (n+1)) = .ok raw) (bound : n + 1 ≤ UInt32.size)
    {i : Nat} (hi : i < n+1) :
    (indices raw.closureDescriptors).get? (shape i) = some (i+1) := by
  have uniq : raw.closureDescriptors.toList.Nodup := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
    exact (CoreCoverage.descriptorSpec _).1
  have pos : i + 1 < raw.closureDescriptors.size := by simpa [descriptors low bound] using hi
  have eq : raw.closureDescriptors[i+1] = shape i := by simp [descriptors low bound]
  rw [← eq, index_get uniq pos]

/-- At the last 32-bit pattern, ID zero already belongs to the empty
descriptor. The real builder rejects the resulting ID before checking size. -/
theorem index_failure (low : Fir.Wasm.lower (program (n+1)) = .ok raw)
    (last : n+1 = UInt32.size) (ordinal : Nat) :
    op n ∈ raw.runtimeOperations ∧
    ResidentClosureAllocation.partialApplicationFunction (indices raw.closureDescriptors)
      ordinal (shape n) .object =
        .error (.metadataOverflow "closure descriptor id" UInt32.size) := by
  constructor
  · rw [operations low (Nat.le_of_eq last)]
    exact List.mem_toArray.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem (by simp)))
  · have found := index low (Nat.le_of_eq last) (Nat.lt_succ_self n)
    rw [last] at found
    simp only [ResidentClosureAllocation.partialApplicationFunction, rcaPapFnForKey,
      show AbiKind.object.isObjectLike = true from rfl, ↓reduceIte, found, rcaCheckedWord,
      Nat.lt_irrefl]
    rfl'

theorem obstruction {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi))
    (bound : n + 1 ≤ UInt32.size) (over : UInt32.size ≤ n + 2) :
    Accepted (source (n+1)) `main ∧ (binaryBackend lookup).Supported (program (n+1)) #[`main] ∧
    ∃ raw, Fir.Wasm.lower (program (n+1)) = .ok raw ∧
      (∀ x ∈ raw.runtimeOperations, CoreLinkableRuntimeOp x) ∧
      raw.closureDispatch = #[`target] ∧ raw.closureDescriptors.size = n + 2 ∧
      (∀ fields ∈ raw.closureDescriptors, fields.size ≤ 32) ∧ ¬CoreLinkableModule raw := by
  obtain ⟨acc, sup⟩ := admission lookup (n+1)
  obtain ⟨raw, low⟩ := lower_ok_of_supported sup.1.1
  refine ⟨acc, sup, raw, low, individually low bound, dispatch low bound, ?_, ?_, ?_⟩
  · simp [descriptors low bound]
  · simp [descriptors low bound, shape]
  · exact fun h => Nat.not_lt_of_le over ((core_iff low bound).mp h)

end Fir.Compiler.LinkCoverageGeneral.DescriptorLimit

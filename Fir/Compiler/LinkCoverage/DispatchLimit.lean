import Fir.Compiler.LinkCoverage.TableLimit

/-!
# An independent lower bound on the closure dispatch table

The entry is the identity. Each other declaration creates its own unary
closure without captures. Every emitted operation fits on its own and all
descriptors are empty. Distinct target names still need distinct table slots.
-/

namespace Fir.Compiler.LinkCoverageGeneral.DispatchLimit
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

open TableLimit

def target (i : Nat) : Name := .num `d i

private def call (i : Nat) : LCNF.Code .impure :=
  .let { fvarId := ⟨`f⟩, binderName := `f, type := LCNF.ImpureType.object,
         value := .pap (target i) #[] } (.return ⟨`f⟩)

private def aux (i : Nat) := unary (target i) (call i)

def program (n : Nat) : ImpureProgram :=
  {decls := (entry :: (List.range n).map aux).toArray}

def source (n : Nat) := Spec.Module.ofProgram (program n)
def op (i : Nat) : RuntimeOp := .partialApply (target i) 1 0 #[] .object

private theorem unique (n : Nat) : (program n).NamesUnique := by
  simp only [Program.NamesUnique, program, List.toList_toArray, List.pairwise_cons,
    List.pairwise_map]
  refine ⟨?_, List.nodup_range.imp (by intro a b h; simp [aux, unary, target, h])⟩
  intro d hd
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
  simp [entry, unary, aux, target]

private theorem findAux {n i : Nat} (hi : i < n) :
    (program n).findDecl? (target i) = some (aux i) := by
  have found (xs : List Nat) (mem : i ∈ xs) :
      (xs.map aux).find? (fun d => d.name == target i) = some (aux i) := by
    induction xs with
    | nil => cases mem
    | cons j xs ih =>
        by_cases h : j = i
        · subst j
          simp [show (aux i).name = target i from rfl]
        have ne : (aux j).name ≠ target i := by simp [aux, unary, target, h]
        rw [List.map_cons, List.find?_cons, beq_eq_false_iff_ne.mpr ne]
        exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
  unfold Program.findDecl?
  rw [← Array.find?_toList, program, List.toList_toArray, List.find?_cons]
  exact found _ (List.mem_range.mpr hi)

private theorem hygienic (i : Nat) : ImpureHygiene.declHygienic (aux i) = true := by
  simp [ImpureHygiene.declHygienic, aux, unary, call, ImpureHygiene.paramIds,
    ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go,
    ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped] <;> decide +kernel

private theorem typedAux {n i : Nat} (hi : i < n) :
    (Spec.Check.declaration .bits32 .leanC (program n) (aux i)).isOk = true := by
  change (Spec.Check.code {
    arch := .bits32, limits := .leanC, program := program n,
    result := .object, vars := [(⟨`u⟩, .object)] } (call i)).isOk = true
  simp only [call, Spec.Check.code, Spec.Check.letDecl, findAux hi]
  rfl'

private theorem supportedAux {n i : Nat} (hi : i < n) :
    supportedDecl (program n) (aux i) = true := by
  have pars : addSupportedDeclarationParams? (program n) (aux i) = some [(⟨`u⟩, .object)] := by rfl'
  simp only [supportedDecl, hygienic, pars, Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨⟨by rfl, by rfl⟩, by rfl⟩, ?_⟩
  simp only [aux, unary, call, supportedCode, supportedCodeWithJoins,
    supportedLetDeclKind?, supportedPartialApply, findAux hi]
  rfl'

theorem admission {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi)) (n : Nat) :
    Accepted (source n) `main ∧ (binaryBackend lookup).Supported (source n).program #[`main] := by
  apply TableLimit.admission lookup (ds := (List.range n).map aux) (unique n)
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
  have lt := List.mem_range.mp hi
  refine ⟨typedAux lt, ?_, supportedAux lt, call i, rfl, ?_, ?_⟩
  · change (source n).validDecl (aux i) = true
    simp only [Spec.Module.validDecl, source, Spec.Module.ofProgram,
      show (aux i).name = target i from rfl, findAux lt]
    rfl'
  · simp [call, closureFlowSafeCode, closureApplicationSafe]
  · simp [call, reuseCapacitySafeCode, reuseCapacityLetFacts?]

private def fn (i : Nat) : Function :=
  { name := target i, params := #[(⟨`u⟩, .object)], results := #[.object],
    locals := #[(⟨`f⟩,.object)],
    body := [.call (.runtime (op i)), .localSet ⟨`f⟩, .localGet ⟨`f⟩, .ret] }

private theorem declaredAux {n i : Nat} (cache : Array Name) (hi : i < n) :
    lowerDeclWithClosureCandidates (program n) cache none (aux i) = .ok (some (fn i)) := by
  have c : compileCode (Fir.Wasm.Context.mk (program n) [(⟨`u⟩,.object), (⟨`f⟩,.object)] [] cache none)
      (call i) = .ok (fn i).body := by
    unfold call
    refine compileCode_let (valueCode := [.call (.runtime (op i))])
      (restCode := [.localGet ⟨`f⟩, .ret]) ?_ (compileCode_return (kind := .object) rfl)
    simp only [compileLetValue, findAux hi]
    rfl'
  have hp : addDeclarationParams (program n) (aux i) = .ok [(⟨`u⟩,.object)] := by rfl'
  have hc : collectLocals [] (call i) = .ok [(⟨`f⟩,.object)] := by
    simp only [call, collectLocals, collectLocalKindInsertions]
    rfl'
  have hr : refineNamedCallLocalKinds (program n) [(⟨`f⟩,.object)] (call i) =
      .ok [(⟨`f⟩,.object)] := by
    simp only [call, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates]
    rfl'
  have ht : effectiveDeclarationResultKind? (aux i) = some .object := rfl
  unfold lowerDeclWithClosureCandidates
  rw [show (aux i).value = .code (call i) from rfl, hp]
  simp only [hc, hr, ht, Bind.bind, Except.bind, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, c]
  rfl'

private theorem declared (n : Nat) (cache : Array Name) :
    ((List.range n).map aux).filterMapM (lowerDeclWithClosureCandidates (program n) cache none) =
      .ok ((List.range n).map fn) := by
  have rest (xs : List Nat) (within : ∀ i ∈ xs, i < n) :
      (xs.map aux).filterMapM (lowerDeclWithClosureCandidates (program n) cache none) =
        .ok (xs.map fn) := by
    induction xs with
    | nil => simp; rfl
    | cons x xs ih =>
        rw [List.map_cons, List.filterMapM_cons, declaredAux _ (within x (by simp)),
          ih (fun i hi => within i (List.mem_cons_of_mem _ hi))]
        rfl
  exact rest _ (fun _ hi => List.mem_range.mp hi)

private def collect (capacity n : Nat) :=
  ((List.range n).map fn).foldl (fun st f =>
    f.body.foldl collectRuntimeOpsFrom.collectInstruction st)
    (#[], Std.HashSet.emptyWithCapacity capacity)

private theorem collected (capacity n : Nat) :
    (collect capacity n).1 = ((List.range n).map op).toArray ∧
    ∀ i, op i ∈ (collect capacity n).2 ↔ i < n := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
      have fresh : (collect capacity n).2.contains (op n) = false :=
        Std.HashSet.contains_eq_false_iff_not_mem.mpr (by simp [ih.2])
      have step : collect capacity (n+1) =
          ((collect capacity n).1.push (op n), (collect capacity n).2.insert (op n)) := by
        unfold collect at *
        rw [List.range_succ, List.map_append, List.foldl_append]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, fn,
          collectRuntimeOpsFrom.collectInstruction, fresh, Bool.false_eq_true, ↓reduceIte]
      rw [step]
      refine ⟨?_, ?_⟩
      · simp [ih.1, List.range_succ]
      · intro i
        have eq : op n = op i ↔ n = i := by simp [op, target]
        simp [ih.2, eq]
        omega

variable {n : Nat} {raw : Fir.Wasm.Module}

theorem operations (low : Fir.Wasm.lower (program n) = .ok raw) :
    raw.runtimeOperations = ((List.range n).map op).toArray := by
  have compiled := TableLimit.operations (ds := (List.range n).map aux)
    low _ (declared n) (by
      intro f hf
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      simp [fn, Instruction.applyCountCode, Instruction.applyCount])
    (TableLimit.noCache_of_noCalls_nonempty
      (fun d hd => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
        intro acc; simp [aux, unary, call, collectCachedCallsCode])
      (fun d hd => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
        rfl))
  rw [compiled]
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, mainFn,
    collectRuntimeOpsFrom.collectInstruction]
  exact (collected _ n).1

private theorem targetTable (n : Nat) :
    collectClosureDispatch ((List.range n).map op).toArray =
      ((List.range n).map target).toArray := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [collectClosureDispatch, List.foldl_toArray] at *
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      simp [show (op n).closureTarget? = some (target n) from rfl, target]

private theorem descriptorTable (n : Nat) :
    collectClosureDescriptors ((List.range (n+1)).map op).toArray = #[#[]] := by
  induction n with
  | zero =>
      simp [collectClosureDescriptors, List.range_succ, op,
        RuntimeOp.closureDescriptor?]
  | succ n ih =>
      simp only [collectClosureDescriptors, List.foldl_toArray] at *
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      simp [op, RuntimeOp.closureDescriptor?]

theorem dispatch (low : Fir.Wasm.lower (program n) = .ok raw) :
    raw.closureDispatch = ((List.range n).map target).toArray := by
  have eq : raw.closureDispatch = collectClosureDispatch raw.runtimeOperations := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
    rfl
  rw [eq, operations low, targetTable]

theorem descriptors (low : Fir.Wasm.lower (program n) = .ok raw) :
    raw.closureDescriptors = if n = 0 then #[] else #[#[]] := by
  have eq : raw.closureDescriptors = collectClosureDescriptors raw.runtimeOperations := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
    rfl
  rw [eq, operations low]
  cases n with
  | zero => rfl
  | succ k => exact descriptorTable k

theorem individually (low : Fir.Wasm.lower (program n) = .ok raw) :
    ∀ x ∈ raw.runtimeOperations, CoreLinkableRuntimeOp x := by
  rw [operations low]
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hx)
  change AbiKind.object.isObjectLike = true ∧ 1 < UInt32.size ∧ 0 < UInt32.size ∧
    Concrete.headerBytes < UInt32.size
  decide +kernel

/-- All other checks hold even when dispatch cardinality fails. -/
theorem core_iff (low : Fir.Wasm.lower (program n) = .ok raw) :
    CoreLinkableModule raw ↔ n < UInt32.size := by
  have len : raw.closureDispatch.size = n := by simp [dispatch low]
  constructor
  · intro h
    exact len ▸ h.2.1
  · intro lt
    refine ⟨individually low, len ▸ lt, ?_, ?_⟩
    · rw [descriptors low]
      split <;> decide
    · rw [descriptors low]
      split <;> simp

theorem index (low : Fir.Wasm.lower (program n) = .ok raw) {i : Nat} (hi : i < n) :
    (indices raw.closureDispatch).get? (target i) = some i := by
  have uniq : raw.closureDispatch.toList.Nodup := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
    exact (CoreCoverage.dispatchSpec _).1
  have pos : i < raw.closureDispatch.size := by simpa [dispatch low] using hi
  have eq : raw.closureDispatch[i] = target i := by simp [dispatch low]
  rw [← eq, index_get uniq pos]

/-- At the strict table boundary the last ID still fits. The following
target is the first with an unrepresentable ID. -/
theorem last_index (low : Fir.Wasm.lower (program n) = .ok raw) (over : UInt32.size ≤ n) :
    ∃ id, (indices raw.closureDispatch).get? (target (UInt32.size-1)) = some id ∧
      (rcaCheckedWord "closure target id" id).isOk = true := by
  have pos : 0 < UInt32.size := by decide
  exact ⟨_, index low (by omega), by rfl'⟩

theorem index_failure (low : Fir.Wasm.lower (program n) = .ok raw) (over : UInt32.size < n) :
    op UInt32.size ∈ raw.runtimeOperations ∧
    ∃ id, (indices raw.closureDispatch).get? (target UInt32.size) = some id ∧
      rcaCheckedWord "closure target id" id = .error (.metadataOverflow "closure target id" UInt32.size) := by
  refine ⟨?_, UInt32.size, index low over, by rfl'⟩
  rw [operations low]
  exact List.mem_toArray.mpr (List.mem_map_of_mem (List.mem_range.mpr over))

theorem obstruction {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi))
    (over : UInt32.size ≤ n) :
    Accepted (source n) `main ∧ (binaryBackend lookup).Supported (program n) #[`main] ∧
    ∃ raw, Fir.Wasm.lower (program n) = .ok raw ∧
      (∀ x ∈ raw.runtimeOperations, CoreLinkableRuntimeOp x) ∧
      raw.closureDescriptors = #[#[]] ∧ raw.closureDispatch.size = n ∧
      ¬CoreLinkableModule raw := by
  obtain ⟨acc, sup⟩ := admission lookup n
  obtain ⟨raw, low⟩ := lower_ok_of_supported sup.1.1
  refine ⟨acc, sup, raw, low, individually low, ?_, ?_, ?_⟩
  · have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < UInt32.size) over)
    simp [descriptors low, ne]
  · simp [dispatch low]
  · exact fun h => Nat.not_lt_of_le over ((core_iff low).mp h)

end Fir.Compiler.LinkCoverageGeneral.DispatchLimit

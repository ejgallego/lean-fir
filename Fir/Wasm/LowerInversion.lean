module

public import Fir.Wasm.Lower
import Fir.Wasm.RuntimeOpLaws

/-!
# Inversion lemmas for successful code compilation

These lemmas expose the recursive pieces of a successful compiler result so
proof clients can trace emitted instructions back to source constructs.
-/

@[expose] public section

namespace Fir.Wasm

open Lean.Compiler

/-- A successful let compilation exposes the separately compiled value and
continuation sequences used to build its emitted instruction list. -/
theorem compileCode_let_inv
    {context : Context} {decl : LCNF.LetDecl .impure}
    {continuation : LCNF.Code .impure} {code : List Instruction}
    (ok : compileCode context (.let decl continuation) = .ok code) :
    ∃ value rest,
      compileLetValue context decl = .ok value ∧
      compileCode context continuation = .ok rest ∧
      code = value ++ [.localSet decl.fvarId] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases valueResult : compileLetValue context decl with
  | error error =>
      simp [liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont,
        ExceptT.mk, valueResult] at core
      cases core
  | ok value =>
      cases restResult : compileCodeCore context continuation with
      | none =>
          simp [liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont,
            ExceptT.mk, valueResult, restResult] at core
      | some result =>
          cases result with
          | error error =>
              simp [liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont,
                ExceptT.mk, valueResult, restResult] at core
              cases core
          | ok rest =>
              simp [liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont,
                ExceptT.mk, valueResult, restResult] at core
              simp only [pure, ExceptT.pure] at core
              simp only [ExceptT.mk] at core
              change (some (.ok (value ++ .localSet decl.fvarId :: rest)) :
                Option (Except CompileError (List Instruction))) = some (.ok code) at core
              have codeEq : value ++ .localSet decl.fvarId :: rest = code :=
                Except.ok.inj (Option.some.inj core)
              refine ⟨value, rest, rfl,
                finishCompileResult_eq_ok_iff.mpr restResult, ?_⟩
              simpa [List.append_assoc] using codeEq.symm

/-- The persistent increment compiles to exactly the continuation, including
when that continuation fails to compile. -/
theorem compileCode_inc_persistent_eq {context : Context} {objectId : Lean.FVarId}
    {amount : Nat} {check : Bool} {k : LCNF.Code .impure} :
    compileCode context (.inc objectId amount check true k) =
      compileCode context k := by
  unfold compileCode
  rw [compileCodeCore.eq_def]
  simp only
  cases compileCodeCore context k with
  | none => rfl
  | some result => cases result <;> rfl

/-- The persistent decrement compiles to exactly the continuation, including
when that continuation fails to compile. -/
theorem compileCode_dec_persistent_eq {context : Context} {objectId : Lean.FVarId}
    {amount : Nat} {check : Bool} {fields : Option Nat} {k : LCNF.Code .impure} :
    compileCode context (.dec objectId amount check true fields k) =
      compileCode context k := by
  unfold compileCode
  rw [compileCodeCore.eq_def]
  simp only
  cases compileCodeCore context k with
  | none => rfl
  | some result => cases result <;> rfl

/-! ### The module of a successful lowering -/

/-- The import row of one declaration. -/
def externalDeclarationRow (decl : LCNF.Decl .impure) : Except CompileError (Option Import) :=
  match decl.value with
  | .extern _ => do
      match externalImport decl with
      | .ok import_ => return some import_
      | .error error => throw (.abi error)
  | .code _ => pure none

theorem addDeclaredCacheOps_empty (declared : Array Function) (operations : Array RuntimeOp) :
    addDeclaredCacheOps #[] declared operations = operations := rfl

theorem mem_addDeclaredCacheOps_of_mem {cachedDeclarations : Array Lean.Name}
    {declared : Array Function} {operations : Array RuntimeOp} {op : RuntimeOp}
    (mem : op ∈ operations) :
    op ∈ addDeclaredCacheOps cachedDeclarations declared operations := by
  unfold addDeclaredCacheOps
  apply Array.foldl_induction (motive := fun _ ops => op ∈ ops)
  · exact mem
  · intro i ops hMem
    split
    · split
      · split
        · unfold addUnique
          split
          · exact hMem
          · exact Array.mem_push_of_mem _ hMem
        · exact hMem
      · exact hMem
    · exact hMem

theorem addDeclaredCacheOps_nodup {cachedDeclarations : Array Lean.Name}
    {declared : Array Function} {operations : Array RuntimeOp}
    (hNd : operations.toList.Nodup) :
    (addDeclaredCacheOps cachedDeclarations declared operations).toList.Nodup := by
  unfold addDeclaredCacheOps
  rw [← Array.foldl_toList]
  generalize cachedDeclarations.toList = xs
  induction xs generalizing operations with
  | nil => exact hNd
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · split
      · split
        · unfold addUnique
          split
          · exact hNd
          · rename_i hNot
            rw [Array.toList_push, List.nodup_append]
            refine ⟨hNd, by simp, fun a ha b hb hEq => ?_⟩
            rw [List.mem_singleton.mp hb] at hEq
            rw [hEq] at ha
            exact hNot (Array.contains_eq_true_of_mem (Array.mem_toList_iff.mp ha))
        · exact hNd
      · exact hNd
    · exact hNd

theorem mem_addDeclaredCacheOps_iff
    {cachedDeclarations : Array Lean.Name}
    {declared : Array Function} {operations : Array RuntimeOp} {op : RuntimeOp} :
    op ∈ addDeclaredCacheOps cachedDeclarations declared operations ↔
      op ∈ operations ∨
        ∃ name ∈ cachedDeclarations, ∃ fn kind,
          declared.find? (·.name == name) = some fn ∧
          fn.results.toList = [kind] ∧
          kind ≠ .erased ∧
          op = .cacheSet name kind := by
  unfold addDeclaredCacheOps
  rw [← Array.foldl_toList]
  have hMemArr : ∀ name, name ∈ cachedDeclarations ↔ name ∈ cachedDeclarations.toList :=
    fun _ => Array.mem_toList_iff.symm
  simp only [hMemArr]
  generalize cachedDeclarations.toList = xs
  induction xs generalizing operations with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih]
    constructor
    · intro h
      rcases h with hStep | ⟨name, hMem, fn, kind, hFind, hRes, hNe, hEq⟩
      · cases hF : declared.find? (·.name == x) with
        | none => simp [hF] at hStep; exact .inl hStep
        | some fn =>
          simp only [hF] at hStep
          cases hR : fn.results.toList with
          | nil => simp [hR] at hStep; exact .inl hStep
          | cons kind tl =>
            cases tl with
            | nil =>
              simp only [hR] at hStep
              by_cases hE : (kind != .erased) = true
              · simp only [hE, ↓reduceIte, addUnique] at hStep
                split at hStep
                · exact .inl hStep
                · rcases Array.mem_push.mp hStep with hOld | hNew
                  · exact .inl hOld
                  · exact .inr ⟨x, List.mem_cons_self .., fn, kind, hF, hR,
                      by simpa [bne_iff_ne] using hE, hNew⟩
              · simp only [hE] at hStep; exact .inl hStep
            | cons _ _ => simp [hR] at hStep; exact .inl hStep
      · exact .inr ⟨name, List.mem_cons_of_mem _ hMem, fn, kind, hFind, hRes, hNe, hEq⟩
    · intro h
      rcases h with hAcc | ⟨name, hMem, fn, kind, hFind, hRes, hNe, hEq⟩
      · left
        cases hF : declared.find? (·.name == x) with
        | none => exact hAcc
        | some fn =>
          dsimp only
          cases hR : fn.results.toList with
          | nil => exact hAcc
          | cons k tl =>
            cases tl with
            | nil =>
              dsimp only
              split
              · dsimp only [addUnique]
                split
                · exact hAcc
                · exact Array.mem_push_of_mem _ hAcc
              · exact hAcc
            | cons _ _ => exact hAcc
      · rcases List.mem_cons.mp hMem with rfl | hRest
        · left
          have hBne : (kind != .erased) = true := bne_iff_ne.mpr hNe
          simp only [hFind, hRes, hBne, ↓reduceIte, addUnique]
          cases hC : operations.contains (.cacheSet name kind) with
          | true => simp [hEq, Array.mem_of_contains_eq_true hC]
          | false => simp [hEq]
        · exact .inr ⟨name, hRest, fn, kind, hFind, hRes, hNe, hEq⟩

/-- The module built from the lowered declarations, the apply functions and the
external imports. -/
def loweredModule (program : Fir.LeanIR.ImpureProgram)
    (declared applied : Array Function) (externals : Array Import) : Module :=
  let operations := addDeclaredCacheOps (cachedDeclarationNames program) declared
    (collectRuntimeOps (declared ++ applied))
  { imports := operations.mapIdx runtimeImport ++ externals
    functions := declared ++ applied
    exports := declared.map (·.name)
    initializers := cachedDeclarationNames program
    runtimeOperations := operations
    closureDispatch := collectClosureDispatch operations
    closureDescriptors := collectClosureDescriptors operations }

/-- What a successful lowering consists of. Proofs should use this instead of
unfolding the lowering. -/
theorem lowerWithClosureTargetFilter_ok_iff {program : Fir.LeanIR.ImpureProgram}
    {targets? : Option (Array Lean.Name)} {module : Module} :
    lowerWithClosureTargetFilter program targets? = .ok module ↔
      ∃ declared externals,
        let candidates? := targets?.map fun names =>
          program.decls.filter fun target => names.contains target.name
        let applied := applyFunctions program (candidates?.getD program.decls) declared
        program.decls.filterMapM (lowerDeclWithClosureCandidates program
          (cachedDeclarationNames program) candidates?) = .ok declared ∧
        program.decls.filterMapM externalDeclarationRow = .ok externals ∧
        (∀ decl ∈ program.decls, applyArity? decl.name = none) ∧
        (∀ op ∈ addDeclaredCacheOps (cachedDeclarationNames program) declared
            (collectRuntimeOps (declared ++ applied)), op.abiWellFormed = true) ∧
        module = loweredModule program declared applied externals := by
  unfold lowerWithClosureTargetFilter
  dsimp only
  generalize targets?.map _ = candidates?
  cases rows : program.decls.filterMapM (lowerDeclWithClosureCandidates program
      (cachedDeclarationNames program) candidates?) with
  | error e => simp [Bind.bind, Except.bind]
  | ok declared =>
    simp only [Bind.bind, Except.bind]
    by_cases fresh : program.decls.all (fun decl => (applyArity? decl.name).isNone) = true
    · by_cases formed : (addDeclaredCacheOps (cachedDeclarationNames program) declared
          (collectRuntimeOps (declared ++
            applyFunctions program (candidates?.getD program.decls) declared))).all
          RuntimeOp.abiWellFormed = true
      · simp only [fresh, formed, ↓reduceIte]
        have fresh' := Array.all_eq_true_iff_forall_mem.mp fresh
        have formed' := Array.all_eq_true_iff_forall_mem.mp formed
        split
        · next e table =>
          have table' : program.decls.filterMapM externalDeclarationRow = .error e := by
            rw [← table]; congr 1
          simp [table']
        · next externals table =>
          have table' : program.decls.filterMapM externalDeclarationRow = .ok externals := by
            rw [← table]; congr 1
          rw [table']
          constructor
          · intro same
            exact ⟨declared, externals, rfl, rfl, fun f mem => by simpa using fresh' f mem, formed',
              (Except.ok.inj same).symm⟩
          · rintro ⟨_, _, one, two, _, _, rfl⟩
            cases one; cases two; rfl
      · simp only [fresh, formed, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun (bad : Except.error _ = Except.ok _) => (nomatch bad), ?_⟩
        rintro ⟨_, _, same, _, _, ok, _⟩
        cases same
        exact absurd (Array.all_eq_true_iff_forall_mem.mpr ok) formed
    · simp only [fresh, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun (bad : Except.error _ = Except.ok _) => (nomatch bad), ?_⟩
      rintro ⟨_, _, same, _, ok, _⟩
      cases same
      exact absurd (Array.all_eq_true_iff_forall_mem.mpr fun f mem => by simp [ok f mem]) fresh

theorem mem_applyFunctions {program : Fir.LeanIR.ImpureProgram}
    {targets : Array (LCNF.Decl .impure)} {functions : Array Function} {f : Function}
    (mem : f ∈ applyFunctions program targets functions) :
    ∃ n, f = applyFunction program targets (n + 1) := by
  simp only [applyFunctions, Array.mem_map] at mem
  obtain ⟨n, _, rfl⟩ := mem
  exact ⟨n, rfl⟩

/-- The name of an apply function is no name of a declaration. -/
theorem applyFunctions_fresh {program : Fir.LeanIR.ImpureProgram}
    {targets : Array (LCNF.Decl .impure)} {functions : Array Function}
    (noApply : ∀ decl ∈ program.decls, applyArity? decl.name = none) :
    ∀ f ∈ applyFunctions program targets functions, program.findDecl? f.name = none := by
  intro f mem
  obtain ⟨n, rfl⟩ := mem_applyFunctions mem
  refine Array.find?_eq_none.mpr fun d inside => ?_
  simp only [beq_iff_eq]
  intro same
  have none_ := noApply d inside
  rw [same] at none_
  simp [applyFunction] at none_

/-- Code that calls no apply function needs none. -/
theorem applyFunctions_eq_empty {program : Fir.LeanIR.ImpureProgram}
    {targets : Array (LCNF.Decl .impure)} {functions : Array Function}
    (none : ∀ f ∈ functions, Instruction.applyCountCode f.body = 0) :
    applyFunctions program targets functions = #[] := by
  have zero : functions.foldl (init := 0)
      (fun n f => max n (Instruction.applyCountCode f.body)) = 0 := by
    apply Array.foldl_induction (motive := fun _ n => n = 0) rfl
    intro i n h
    subst h
    simp [none _ (Array.getElem_mem i.isLt)]
  simp [applyFunctions, zero]

end Fir.Wasm

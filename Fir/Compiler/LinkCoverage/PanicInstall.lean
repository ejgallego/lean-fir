import Fir.Compiler.LinkCoverage.Probes

/-! Installing the panic report functions. -/

namespace Fir.Compiler.LinkCoverage

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage

open Internal

attribute [local instance] instReflBEqFVarId_fir instLawfulBEqFVarId_fir instReflBEqSignature instLawfulBEqSignature
  instDecidableEqFVarId_fir instLawfulHashableFVarId_fir instLawfulHashableAbiKind
  instLawfulHashableArrayAbiKind instLawfulHashableCallTarget instLawfulBEqImportKey
  instLawfulHashableImportKey instLawfulBEqValueType instDecidableEqAbiKind
  instLawfulBEqMemoryDecl

/-! ## Part 2B: General `ResidentPanicReport.installFunctions` & Post-Install Routing Coverage -/

theorem binaryName_ne_memory_str (n : Name) :
    (binaryName n).toString ≠ "memory" := by
  intro hEq
  have hEsc : binaryPlain n = true → n.toString ≠ "memory" := by
    intro hP hM
    unfold binaryPlain at hP
    rw [hM] at hP
    simp at hP
  unfold binaryName at hEq
  by_cases hP : binaryPlain n = true
  · rw [ite_eq_left hP] at hEq
    exact hEsc hP hEq
  · rw [ite_eq_right hP] at hEq
    have hDot : '.' ∈ (symEscapedName n).toString.toList := by
      unfold symEscapedName Name.toString Name.toStringWithToken Name.toStringWithSep
      split <;>
        (simp only [String.toList_append, List.mem_append];
         exact Or.inl (Or.inr (show '.' ∈ ".".toList by decide)))
    rw [hEq] at hDot
    exact absurd hDot (by decide)

theorem simple_name_toString_ne_memory (s : String) (hNe : s ≠ "memory") :
    (Name.mkSimple s).toString ≠ "memory" := by
  intro hMemEq
  have hStr : (Name.mkSimple s).toString = s ∨ (Name.mkSimple s).toString = nameEscape s := by
    unfold Name.mkSimple Name.toString Name.toStringWithToken
    simp only [Name.toStringWithSep, nameMaybeEscape]
    split
    · unfold Name.escapePart
      split
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · exact Or.inr rfl
      · exact Or.inr rfl
    · exact Or.inl rfl
  rcases hStr with hS | hS
  · exact hNe (hS.symm.trans hMemEq)
  · rw [hS] at hMemEq
    have hL := congrArg String.toList hMemEq
    simp [nameEscape, Lean.idBeginEscape, Lean.idEndEscape] at hL

theorem resetName_toString_ne_memory :
    ResidentPanicReport.resetName.toString ≠ "memory" :=
  simple_name_toString_ne_memory "fir_panic_report_reset" (by decide)

theorem prepare_preserves_memory_data_globals (m : Fir.Wasm.Module) :
    (BinaryNames.prepare m).memory = m.memory ∧
    (BinaryNames.prepare m).dataSegments = m.dataSegments ∧
    (BinaryNames.prepare m).globals = m.globals := by
  unfold BinaryNames.prepare
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem lowerWithTailCalls_memory_data_globals
    {program : ImpureProgram} {lowered : Fir.Wasm.Module}
    (hTail : lowerWithTailCalls program = .ok lowered) :
    lowered.memory = none ∧ lowered.dataSegments = #[] ∧ lowered.globals = #[] := by
  unfold lowerWithTailCalls at hTail
  cases hLow : Fir.Wasm.lower program with
  | error e => simp [hLow, Except.mapError, Bind.bind, Except.bind] at hTail
  | ok raw =>
      simp only [hLow, Except.mapError, Bind.bind, Except.bind] at hTail
      obtain ⟨_, _, _, _, _, _, hRawMod⟩ := Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
      have hRawFields : raw.memory = none ∧ raw.dataSegments = #[] ∧ raw.globals = #[] := by
        rw [hRawMod]; exact ⟨rfl, rfl, rfl⟩
      unfold TailCall.eliminateDirectSelfCalls at hTail
      simp only [↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hTail
      cases hV1 : Fir.Wasm.validateModule raw with
      | error e => simp [hV1] at hTail
      | ok _ =>
          rw [hV1] at hTail
          dsimp only at hTail
          cases hV2 : Fir.Wasm.validateModule { raw with functions := (raw.functions.foldl (fun x function =>
              match x with
              | (output, count) =>
                match TailCall.rewriteFunction function with
                | (rewritten, rewrittenCount) => (output.push rewritten, count + rewrittenCount))
              (#[], 0)).1 } with
          | error e => rw [hV2] at hTail; cases hTail
          | ok _ =>
              rw [hV2] at hTail
              simp only [Except.ok.injEq] at hTail
              subst hTail
              exact hRawFields

private theorem foldl_insertDeclarationCall_mono
    (fns : List Function) (acc : Std.HashMap Name Signature) (n : Name) (s : Signature)
    (hGet : acc[n]? = some s) :
    (fns.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) acc)[n]? = some s := by
  induction fns generalizing acc with
  | nil => exact hGet
  | cons fn rest ih =>
      simp only [List.foldl_cons]
      apply ih
      unfold valInsertDeclCall
      by_cases hC : acc.contains fn.name = true
      · rw [ite_eq_left hC]; exact hGet
      · rw [ite_eq_right hC]
        have hNe : fn.name ≠ n := by
          intro hEq; subst hEq
          have hIn : acc.contains fn.name = true := by
            rw [Std.HashMap.contains_eq_isSome_getElem?]; simp [hGet]
          exact hC hIn
        rw [Std.HashMap.getElem?_insert]
        have hBeq : (fn.name == n) = false := beq_false_of_ne hNe
        rw [hBeq]; exact hGet

private theorem hashMap_ext_getElem?_foldl_imports
    (imps : List Fir.Wasm.Import) (a b : Std.HashMap Name Signature)
    (hEq : ∀ (k : Name), a[k]? = b[k]?) :
    ∀ (k : Name), (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some name => valInsertDeclCall calls name imp.signature
        | none => calls) a)[k]? =
      (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some name => valInsertDeclCall calls name imp.signature
        | none => calls) b)[k]? := by
  induction imps generalizing a b with
  | nil => exact hEq
  | cons imp rest ih =>
      simp only [List.foldl_cons]
      apply ih
      intro k
      cases hD : imp.declaration? with
      | none => simp only []; exact hEq k
      | some nm =>
          simp only []
          unfold valInsertDeclCall
          have hC : a.contains nm = b.contains nm := by
            simp only [Std.HashMap.contains_eq_isSome_getElem?, hEq nm]
          rw [hC]
          split
          · exact hEq k
          · simp only [Std.HashMap.getElem?_insert, hEq k]

private theorem hashMap_ext_getElem?_foldl_fns
    (fns : List Function) (a b : Std.HashMap Name Signature)
    (hEq : ∀ (k : Name), a[k]? = b[k]?) :
    ∀ (k : Name), (fns.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) a)[k]? =
      (fns.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) b)[k]? := by
  induction fns generalizing a b with
  | nil => exact hEq
  | cons fn rest ih =>
      simp only [List.foldl_cons]
      apply ih
      intro k
      unfold valInsertDeclCall
      have hC : a.contains fn.name = b.contains fn.name := by
        simp only [Std.HashMap.contains_eq_isSome_getElem?, hEq fn.name]
      rw [hC]
      split
      · exact hEq k
      · simp only [Std.HashMap.getElem?_insert, hEq k]

private theorem checkIndex_callSignature?_append_functions
    (m m2 : Fir.Wasm.Module) (extra : Array Function)
    (hImp : m2.imports = m.imports)
    (hFns : m2.functions = m.functions ++ extra)
    (t : CallTarget) (s : Signature)
    (hSig : m.checkIndex.callSignature? t = some s) :
    m2.checkIndex.callSignature? t = some s := by
  cases t with
  | runtime op =>
      simp only [CheckIndex.callSignature?, Module.checkIndex, hImp, ← Array.foldl_toList] at hSig ⊢
      have hSetExt : ∀ (imps : List Fir.Wasm.Import) (a b : Std.HashSet RuntimeOp),
          (∀ q, a.contains q = b.contains q) →
          ∀ q, (imps.foldl (fun calls imp =>
              match imp.operation? with | some op => calls.insert op | none => calls) a).contains q =
            (imps.foldl (fun calls imp =>
              match imp.operation? with | some op => calls.insert op | none => calls) b).contains q := by
        intro imps
        induction imps with
        | nil => intro a b h q; exact h q
        | cons imp rest ih =>
            intro a b h q
            simp only [List.foldl_cons]
            apply ih
            intro r
            cases imp.operation? with
            | none => exact h r
            | some ro => simp only [Std.HashSet.contains_insert, h r]
      have hEq := hSetExt m.imports.toList
        (Std.HashSet.emptyWithCapacity m2.runtimeOperations.size)
        (Std.HashSet.emptyWithCapacity m.runtimeOperations.size)
        (fun q => by simp) op
      change (if (List.foldl (fun calls import_ => match import_.operation? with | some operation => calls.insert operation | none => calls)
          (Std.HashSet.emptyWithCapacity m2.runtimeOperations.size) m.imports.toList).contains op = true
        then some op.signature else none) = some s
      rw [hEq]
      exact hSig
  | declaration n =>
      simp only [CheckIndex.callSignature?, Module.checkIndex, hImp, hFns,
        ← Array.foldl_toList, Array.toList_append, List.foldl_append,
        Std.HashMap.get?_eq_getElem?] at hSig ⊢
      apply foldl_insertDeclarationCall_mono extra.toList _ n s
      have hEquiv := hashMap_ext_getElem?_foldl_fns m.functions.toList _ _
        (hashMap_ext_getElem?_foldl_imports m.imports.toList
          (Std.HashMap.emptyWithCapacity (m.imports.size + (m.functions ++ extra).size))
          (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size))
          (fun k => by simp))
      exact (hEquiv n).trans hSig

private theorem callSignature?_append_functions
    (m m2 : Fir.Wasm.Module) (extra : Array Function)
    (hImp : m2.imports = m.imports)
    (hFns : m2.functions = m.functions ++ extra)
    (t : CallTarget) (s : Signature)
    (hSig : m.callSignature? t = some s) :
    m2.callSignature? t = some s := by
  cases t with
  | runtime op =>
      simp only [Module.callSignature?, hImp] at hSig ⊢
      exact hSig
  | declaration n =>
      simp only [Module.callSignature?, hImp, hFns] at hSig ⊢
      cases hFind : m.imports.find? (·.declaration? == some n) with
      | some imp => simp only [hFind] at hSig ⊢; exact hSig
      | none =>
          simp only [hFind] at hSig ⊢
          cases hF1 : m.functions.find? (·.name == n) with
          | none => simp [hF1] at hSig
          | some fn =>
              simp only [hF1, Option.map_some, Option.some.injEq] at hSig
              have hApp : (m.functions ++ extra).find? (·.name == n) = some fn := by
                rw [Array.find?_append, hF1]; rfl
              simp [hApp, hSig]

private theorem cacheGlobalKinds_append_functions
    (m m2 : Fir.Wasm.Module) (extra : Array Function)
    (hImp : m2.imports = m.imports)
    (hFns : m2.functions = m.functions ++ extra)
    (hInit : m2.initializers = m.initializers)
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    m2.cacheGlobalKinds = m.cacheGlobalKinds := by
  have ⟨_, hLV, _⟩ := ecValidateModuleParts hValid
  unfold Module.lazyCacheInitializersValid at hLV
  simp only [Bool.and_eq_true] at hLV
  have hAllInit := Array.all_eq_true'.mp hLV.2
  unfold Module.cacheGlobalKinds
  rw [hInit, ← Array.foldl_toList, ← Array.foldl_toList]
  have go : ∀ (xs : List Name) (acc : Array AbiKind),
      (∀ name ∈ xs, (match m.callSignature? (.declaration name) with
        | some sig => sig.params.isEmpty && sig.results.size == 1
        | none => false) = true) →
      xs.foldl (fun kinds name =>
        match m2.callSignature? (.declaration name) with
        | some sig => match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds
        | none => kinds) acc =
      xs.foldl (fun kinds name =>
        match m.callSignature? (.declaration name) with
        | some sig => match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds
        | none => kinds) acc := by
    intro xs acc hxs
    induction xs generalizing acc with
    | nil => rfl
    | cons x rest ih =>
        have hx := hxs x List.mem_cons_self
        cases hS : m.callSignature? (.declaration x) with
        | none => simp [hS] at hx
        | some sig =>
            have hS2 := callSignature?_append_functions m m2 extra hImp hFns (.declaration x) sig hS
            simp only [List.foldl_cons, hS, hS2]
            exact ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
  exact go m.initializers.toList #[] (fun x hx => hAllInit x (Array.mem_toList_iff.mp hx))

private theorem collectInstruction_ext_seen :
    ∀ (instr : Instruction) (ops : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
      (∀ op, s1.contains op = s2.contains op) →
      (collectRuntimeOpsFrom.collectInstruction (ops, s1) instr).1 =
        (collectRuntimeOpsFrom.collectInstruction (ops, s2) instr).1 ∧
      ∀ op, (collectRuntimeOpsFrom.collectInstruction (ops, s1) instr).2.contains op =
        (collectRuntimeOpsFrom.collectInstruction (ops, s2) instr).2.contains op := by
  intro instr ops s1 s2 hEq
  cases hi : instr with
  | call t =>
      cases t with
      | declaration _ =>
          unfold collectRuntimeOpsFrom.collectInstruction
          exact ⟨rfl, hEq⟩
      | runtime op =>
          unfold collectRuntimeOpsFrom.collectInstruction
          dsimp only
          rw [hEq op]
          split
          · exact ⟨rfl, hEq⟩
          · exact ⟨rfl, fun q => by simp [Std.HashSet.contains_insert, hEq q]⟩
  | block label body =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (a b : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block label body)) →
          (∀ op, a.contains op = b.contains op) →
          (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1 =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).1 ∧
          ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).2.contains op =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).2.contains op := by
        intro xs
        induction xs with
        | nil => intro o a b _ h; exact ⟨rfl, h⟩
        | cons x rest ih =>
            intro o a b hSz h
            have h1 := collectInstruction_ext_seen x o a b h
            simp only [List.foldl_cons]
            have hPair1 : collectRuntimeOpsFrom.collectInstruction (o, a) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, a) x).2) := rfl
            have hPair2 : collectRuntimeOpsFrom.collectInstruction (o, b) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, b) x).2) := by
              rw [h1.1]
            rw [hPair1, hPair2]
            exact ih _ _ _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy)) h1.2
      exact go body ops s1 s2 (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega) hEq
  | loop label body =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (a b : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop label body)) →
          (∀ op, a.contains op = b.contains op) →
          (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1 =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).1 ∧
          ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).2.contains op =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).2.contains op := by
        intro xs
        induction xs with
        | nil => intro o a b _ h; exact ⟨rfl, h⟩
        | cons x rest ih =>
            intro o a b hSz h
            have h1 := collectInstruction_ext_seen x o a b h
            simp only [List.foldl_cons]
            have hPair1 : collectRuntimeOpsFrom.collectInstruction (o, a) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, a) x).2) := rfl
            have hPair2 : collectRuntimeOpsFrom.collectInstruction (o, b) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, b) x).2) := by
              rw [h1.1]
            rw [hPair1, hPair2]
            exact ih _ _ _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy)) h1.2
      exact go body ops s1 s2 (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega) hEq
  | ifElse t e =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (a b : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          (∀ op, a.contains op = b.contains op) →
          (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1 =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).1 ∧
          ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).2.contains op =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).2.contains op := by
        intro xs
        induction xs with
        | nil => intro o a b _ h; exact ⟨rfl, h⟩
        | cons x rest ih =>
            intro o a b hSz h
            have h1 := collectInstruction_ext_seen x o a b h
            simp only [List.foldl_cons]
            have hPair1 : collectRuntimeOpsFrom.collectInstruction (o, a) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, a) x).2) := rfl
            have hPair2 : collectRuntimeOpsFrom.collectInstruction (o, b) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, b) x).2) := by
              rw [h1.1]
            rw [hPair1, hPair2]
            exact ih _ _ _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy)) h1.2
      have hT := go t ops s1 s2 (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega) hEq
      have hPair1 : t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s1) =
          ((t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s1)).1,
           (t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s1)).2) := rfl
      have hPair2 : t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s2) =
          ((t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s1)).1,
           (t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s2)).2) := by
        rw [hT.1]
      rw [hPair1, hPair2]
      exact go e _ _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega) hT.2
  | _ =>
      unfold collectRuntimeOpsFrom.collectInstruction
      exact ⟨rfl, hEq⟩
termination_by instr => sizeOf instr
decreasing_by
  all_goals
    subst hi
    exact hSz x List.mem_cons_self

theorem collectRuntimeOps_append_no_ops (fns extra : Array Function)
    (hExtra : ∀ f ∈ extra, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i) :
    collectRuntimeOps (fns ++ extra) = collectRuntimeOps fns := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [Array.foldl_append, ← Array.foldl_toList]
  have go : ∀ (fs : List Function) (acc : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fs, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i) →
      fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) acc = acc := by
    intro fs acc hfs
    induction fs generalizing acc with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.foldl_cons,
          collectRuntimeOpsFromInstrs_no_ops f.body acc (hfs f List.mem_cons_self)]
        exact ih acc (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
  rw [go extra.toList _ (fun f hf => hExtra f (Array.mem_toList_iff.mp hf))]
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hFns : ∀ (fs : List Function) (o : Array RuntimeOp) (a b : Std.HashSet RuntimeOp),
      (∀ op, a.contains op = b.contains op) →
      (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, a)).1 =
        (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, b)).1 := by
    intro fs
    induction fs with
    | nil => intro o a b _; rfl
    | cons f rest ih =>
        intro o a b h
        have hBody : ∀ (xs : List Instruction) (o : Array RuntimeOp) (a b : Std.HashSet RuntimeOp),
            (∀ op, a.contains op = b.contains op) →
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1 =
              (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).1 ∧
            ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).2.contains op =
              (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).2.contains op := by
          intro xs
          induction xs with
          | nil => intro o a b h; exact ⟨rfl, h⟩
          | cons x tail ihx =>
              intro o a b h
              have h1 := collectInstruction_ext_seen x o a b h
              simp only [List.foldl_cons]
              have hP1 : collectRuntimeOpsFrom.collectInstruction (o, a) x =
                  ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                   (collectRuntimeOpsFrom.collectInstruction (o, a) x).2) := rfl
              have hP2 : collectRuntimeOpsFrom.collectInstruction (o, b) x =
                  ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                   (collectRuntimeOpsFrom.collectInstruction (o, b) x).2) := by rw [h1.1]
              rw [hP1, hP2]
              exact ihx _ _ _ h1.2
        have hF := hBody f.body o a b h
        simp only [List.foldl_cons]
        have hP1 : f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, a) =
            ((f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1,
             (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).2) := rfl
        have hP2 : f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, b) =
            ((f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1,
             (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).2) := by rw [hF.1]
        rw [hP1, hP2]
        exact ih _ _ _ hF.2
  simp only [← Array.foldl_toList, List.foldl_nil]
  exact hFns fns.toList #[]
    (Std.HashSet.emptyWithCapacity (#[].size + (fns ++ extra).size))
    (Std.HashSet.emptyWithCapacity (#[].size + fns.size))
    (fun op => by simp)

private theorem exists_dup_split_of_not_nodup {α : Type} :
    ∀ (xs : List α), ¬ xs.Nodup → ∃ pre x post, xs = pre ++ x :: post ∧ x ∈ post
  | [], h => absurd List.nodup_nil h
  | x :: rest, h => by
      by_cases hMem : x ∈ rest
      · exact ⟨[], x, rest, rfl, hMem⟩
      · have hNotRest : ¬ rest.Nodup := fun hR => h (List.nodup_cons.mpr ⟨hMem, hR⟩)
        obtain ⟨pre, y, post, hEq, hIn⟩ := exists_dup_split_of_not_nodup rest hNotRest
        exact ⟨x :: pre, y, post, by rw [hEq]; rfl, hIn⟩

private theorem nodup_of_firstDuplicateIndexed?_none {α : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (values : Array α)
    (h : valFirstDup? values = none) : values.toList.Nodup := by
  apply Classical.byContradiction
  intro hNotNd
  obtain ⟨pre, x, post, hSplit, hInPost⟩ := exists_dup_split_of_not_nodup values.toList hNotNd
  have hMem : x ∈ values := Array.mem_toList_iff.mp (by rw [hSplit]; simp)
  rw [valDupScan, Array.find?_eq_none] at h
  have hNotDup := h x hMem
  have hIsDup : (values.foldl valDupPassStep
      (Std.HashSet.emptyWithCapacity values.size, Std.HashSet.emptyWithCapacity values.size)).2.contains
      x = true := by
    rw [← Array.foldl_toList, hSplit, List.foldl_append, List.foldl_cons]
    let st := pre.foldl valDupPassStep
      (Std.HashSet.emptyWithCapacity values.size, Std.HashSet.emptyWithCapacity values.size)
    change (List.foldl valDupPassStep (valDupPassStep st x) post).2.contains x = true
    have hSeen : (valDupPassStep st x).1.contains x = true ∨
        (valDupPassStep st x).2.contains x = true := by
      simp only [valDupPassStep]
      by_cases hC : st.1.contains x = true
      · rw [ite_eq_left hC]; right; simp [Std.HashSet.contains_insert]
      · rw [ite_eq_right hC]; left; simp [Std.HashSet.contains_insert]
    have hStep : ∀ (s d : Std.HashSet α) (a : α),
        valDupPassStep (s, d) a =
          if s.contains a then (s, d.insert a) else (s.insert a, d) := fun _ _ _ => rfl
    have hPres : ∀ (xs : List α) (s d : Std.HashSet α) (q : α),
        d.contains q = true → (xs.foldl valDupPassStep (s, d)).2.contains q = true := by
      intro xs s d q hq
      induction xs generalizing s d with
      | nil => exact hq
      | cons a rest ih =>
          rw [List.foldl_cons, hStep]
          by_cases hA : s.contains a = true
          · rw [ite_eq_left hA]; apply ih; simp [Std.HashSet.contains_insert, hq]
          · rw [ite_eq_right hA]; exact ih _ _ hq
    have hFromSeen : ∀ (xs : List α) (s d : Std.HashSet α) (q : α),
        q ∈ xs → s.contains q = true → (xs.foldl valDupPassStep (s, d)).2.contains q = true := by
      intro xs s d q hq hs
      induction xs generalizing s d with
      | nil => cases hq
      | cons a rest ih =>
          rw [List.foldl_cons, hStep]
          rcases List.mem_cons.mp hq with rfl | hRest
          · rw [ite_eq_left hs]
            apply hPres
            simp [Std.HashSet.contains_insert]
          · by_cases hA : s.contains a = true
            · rw [ite_eq_left hA]; exact ih _ _ hRest hs
            · rw [ite_eq_right hA]; apply ih _ _ hRest; simp [Std.HashSet.contains_insert, hs]
    rcases hSeen with hS | hD
    · exact hFromSeen _ _ _ _ hInPost hS
    · exact hPres _ _ _ _ hD
  exact hNotDup hIsDup

theorem validateModuleShape_facts {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    (m.functions.map (·.name)).toList.Nodup ∧
    m.closureDispatch.toList.Nodup ∧
    m.closureDescriptors.toList.Nodup ∧
    (∀ op ∈ m.runtimeOperations,
      (∀ n, op.closureTarget? = some n → n ∈ m.closureDispatch) ∧
      (∀ d, op.closureDescriptor? = some d → d ∈ m.closureDescriptors)) ∧
    runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) = true ∧
    (∀ op ∈ m.runtimeOperations, op.abiWellFormed = true) ∧
    (∀ op ∈ m.runtimeOperations, op.isClosure = false) ∧
    validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 = .ok () ∧
    (m.imports.map (·.key)).toList.Nodup ∧
    (m.imports.map fun i => (i.moduleName, i.itemName)).toList.Nodup ∧
    ((m.imports.filterMap (·.declaration?)) ++ m.functions.map (·.name)).toList.Nodup ∧
    m.exports.toList.Nodup ∧
    (∀ e ∈ m.exports, e ∈ m.functions.map (·.name)) ∧
    m.initializers.toList.Nodup ∧
    (∀ init ∈ m.initializers,
      ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
        sig.params.isEmpty = true ∧ sig.results.size = 1) ∧
    m.lazyCacheInitializersValid = true ∧
    (∀ g ∈ m.globals, g.kind.valueType = g.init.valueType) ∧
    (∀ fn ∈ m.functions, Fir.Wasm.validateFunction m fn = .ok ()) := by
  have ⟨hShape, hLV, hFns⟩ := ecValidateModuleParts hValid
  unfold validateModuleShape valModuleShapeWithIndex at hShape
  dsimp only at hShape
  cases hD1 : valFirstDup? (m.functions.map (·.name)) with
  | some _ => simp [hD1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hShape
  | none =>
  simp only [hD1, Bind.bind, Except.bind] at hShape
  cases hD2 : valFirstDup? m.closureDispatch with
  | some _ => simp [hD2, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD2] at hShape
  cases hD3 : valFirstDup? m.closureDescriptors with
  | some _ => simp [hD3, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD3] at hShape
  have hForInArrayInv : ∀ {α : Type} {xs : Array α} {f : α → PUnit → Except SymbolicError (ForInStep PUnit)},
      forIn xs PUnit.unit f = .ok () →
      (∀ x ∈ xs, ∀ u, f x u ≠ .ok (.done ())) →
      ∀ x ∈ xs, f x () = .ok (.yield ()) := by
    intro α xs f hOk hNoDone
    rw [← Array.forIn_toList] at hOk
    have go : ∀ (ys : List α), (∀ x ∈ ys, f x () ≠ .ok (.done ())) →
        forIn ys PUnit.unit f = .ok () → ∀ x ∈ ys, f x () = .ok (.yield ()) := by
      intro ys hND hys
      induction ys with
      | nil => intro _ hx; cases hx
      | cons y rest ih =>
          rw [List.forIn_cons] at hys
          cases hy : f y () with
          | error e => simp [hy, Bind.bind, Except.bind] at hys
          | ok step =>
              cases step with
              | done u => cases u; exact absurd hy (hND y List.mem_cons_self)
              | yield u =>
                  cases u
                  simp only [hy, Bind.bind, Except.bind] at hys
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hR
                  · exact hy
                  · exact ih (fun z hz => hND z (List.mem_cons_of_mem _ hz)) hys x hR
    intro x hx
    exact go xs.toList (fun z hz => hNoDone z (Array.mem_toList_iff.mp hz) ()) hOk x (Array.mem_toList_iff.mpr hx)
  have hForInListInv : ∀ {α : Type} {xs : List α} {f : α → PUnit → Except SymbolicError (ForInStep PUnit)},
      forIn xs PUnit.unit f = .ok () →
      (∀ x ∈ xs, ∀ u, f x u ≠ .ok (.done ())) →
      ∀ x ∈ xs, f x () = .ok (.yield ()) := by
    intro α xs f hOk hND
    induction xs with
    | nil => intro _ hx; cases hx
    | cons y rest ih =>
        rw [List.forIn_cons] at hOk
        cases hy : f y () with
        | error e => simp [hy, Bind.bind, Except.bind] at hOk
        | ok step =>
            cases step with
            | done u => cases u; exact absurd hy (hND y List.mem_cons_self ())
            | yield u =>
                cases u
                simp only [hy, Bind.bind, Except.bind] at hOk
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hR
                · exact hy
                · exact ih hOk (fun z hz => hND z (List.mem_cons_of_mem _ hz)) x hR
  have hBindOk : ∀ {α : Type} {x : Except SymbolicError α} {f : α → Except SymbolicError Unit},
      (x >>= f) = .ok () → ∃ a, x = .ok a ∧ f a = .ok () := by
    intro α x f h
    cases x with
    | error e => cases h
    | ok a => exact ⟨a, rfl, h⟩
  have ⟨u1, hOpsL, hShape⟩ := hBindOk hShape
  cases u1
  cases hCov : runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) with
  | false => simp [hCov, throw, throwThe, MonadExceptOf.throw] at hShape
  | true =>
  simp only [hCov, ↓reduceIte] at hShape
  have ⟨u2, hValOps, hShape⟩ := hBindOk hShape
  cases u2
  have ⟨u3, hImpP, hShape⟩ := hBindOk hShape
  cases u3
  cases hD4 : valFirstDup? (m.imports.map (·.key)) with
  | some _ => simp [hD4, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD4] at hShape
  cases hD5 : valFirstDup? (m.imports.map fun i => (i.moduleName, i.itemName)) with
  | some _ => simp [hD5, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD5] at hShape
  cases hD6 : valFirstDup? ((m.imports.filterMap (·.declaration?)) ++ m.functions.map (·.name)) with
  | some _ => simp [hD6, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD6] at hShape
  cases hD7 : valFirstDup? m.exports with
  | some _ => simp [hD7, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD7] at hShape
  have ⟨u4, hExpL, hShape⟩ := hBindOk hShape
  cases u4
  have hOpsWF : ∀ (ops : List RuntimeOp) (idx : Nat), validateOperations ops idx = .ok () →
      (∀ op ∈ ops, op.abiWellFormed = true) ∧ (∀ op ∈ ops, op.isClosure = false) := by
    intro ops
    induction ops with
    | nil => intro _ _; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | cons op rest ih =>
        intro idx hV
        unfold validateOperations at hV
        cases h1 : op.abiWellFormed with
        | false => simp [h1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hV
        | true =>
            cases h2 : op.isClosure with
            | true => simp [h1, h2, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hV
            | false =>
                simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hV
                have ⟨hA, hB⟩ := ih (idx + 1) hV
                refine ⟨fun o ho => ?_, fun o ho => ?_⟩
                · rcases List.mem_cons.mp ho with rfl | hR
                  · exact h1
                  · exact hA o hR
                · rcases List.mem_cons.mp ho with rfl | hR
                  · exact h2
                  · exact hB o hR
  have hOpsClosure : ∀ op ∈ m.runtimeOperations,
      (∀ n, op.closureTarget? = some n → n ∈ m.closureDispatch) ∧
      (∀ d, op.closureDescriptor? = some d → d ∈ m.closureDescriptors) := by
    intro op hop
    have hOne := hForInArrayInv hOpsL (by
      intro x _ _ h
      cases hCT : x.closureTarget? <;> cases hCD : x.closureDescriptor? <;>
        simp only [hCT, hCD] at h
      · simp [pure, Except.pure] at h
      · split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
      · split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
      · split at h
        · split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h) op hop
    constructor
    · intro n hn
      rw [hn] at hOne
      cases hC : (valHashSetOfArray m.closureDispatch).contains n with
      | true => exact (ecHashSetContainsIff m.closureDispatch n).mp hC
      | false => simp [hC, throw, throwThe, MonadExceptOf.throw] at hOne
    · intro d hd
      cases hCT : op.closureTarget? with
      | none =>
          rw [hCT, hd] at hOne
          cases hC : (valHashSetOfArray m.closureDescriptors).contains d with
          | true => exact (ecHashSetContainsIff m.closureDescriptors d).mp hC
          | false => simp [hC, throw, throwThe, MonadExceptOf.throw] at hOne
      | some n =>
          rw [hCT] at hOne
          cases hC1 : (valHashSetOfArray m.closureDispatch).contains n with
          | false => simp [hC1, throw, throwThe, MonadExceptOf.throw] at hOne
          | true =>
              simp only [hC1, ↓reduceIte, hd] at hOne
              cases hC2 : (valHashSetOfArray m.closureDescriptors).contains d with
              | true => exact (ecHashSetContainsIff m.closureDescriptors d).mp hC2
              | false => simp [hC2, throw, throwThe, MonadExceptOf.throw] at hOne
  have hExpIn : ∀ e ∈ m.exports, e ∈ m.functions.map (·.name) :=
    ecExportsInFunctions (ecValidateModuleParts hValid).1
  have hTailExtract : ∀ (r : Except SymbolicError Unit),
      r = .ok () →
      r = (do
        if (valFirstDup? m.initializers).isSome then
          throw (SymbolicError.invalidInitializer m.initializers[0]!)
        for initializer in m.initializers do
          let some signature := m.checkIndex.callSignature? (.declaration initializer) |
            throw (SymbolicError.invalidInitializer initializer)
          unless signature.params.isEmpty && signature.results.size == 1 do
            throw (SymbolicError.invalidInitializer initializer)
        for (global, index) in m.globals.toList.zipIdx do
          unless global.kind.valueType == global.init.valueType do
            throw (SymbolicError.invalidGlobalInitializer index)) →
      m.initializers.toList.Nodup ∧
      (∀ init ∈ m.initializers,
        ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
          sig.params.isEmpty = true ∧ sig.results.size = 1) ∧
      (∀ g ∈ m.globals, g.kind.valueType = g.init.valueType) := by
    intro r hOk hr
    rw [hr] at hOk
    simp only [Bind.bind, Except.bind] at hOk
    cases hD8 : valFirstDup? m.initializers with
    | some _ => simp [hD8, throw, throwThe, MonadExceptOf.throw] at hOk
    | none =>
        simp only [hD8, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hOk
        have ⟨u5, hInitL, hOk⟩ := hBindOk hOk
        cases u5
        refine ⟨nodup_of_firstDuplicateIndexed?_none m.initializers hD8, ?_, ?_⟩
        · intro init hinit
          have hOne := hForInArrayInv hInitL (by
            intro x _ _ h
            cases hS : m.checkIndex.callSignature? (.declaration x) with
            | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h
            | some _ =>
                simp only [hS] at h
                split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h) init hinit
          cases hSig : m.checkIndex.callSignature? (.declaration init) with
          | none => simp [hSig, throw, throwThe, MonadExceptOf.throw] at hOne
          | some sig =>
              rw [hSig] at hOne
              cases hC : (sig.params.isEmpty && sig.results.size == 1) with
              | false => simp [hC, throw, throwThe, MonadExceptOf.throw] at hOne
              | true =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hC
                  exact ⟨sig, rfl, hC.1, hC.2⟩
        · intro g hg
          obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp hg
          have hLen : idx < m.globals.toList.length := by simpa using hIdx
          have hZipLen : idx < (m.globals.toList.zipIdx).length := by simp [hIdx]
          have hMemZip : (g, idx) ∈ m.globals.toList.zipIdx := by
            have hZipAt : (m.globals.toList.zipIdx)[idx]'hZipLen = (g, idx) := by
              simp [List.getElem_zipIdx, hAt]
            rw [← hZipAt]
            exact List.getElem_mem hZipLen
          have ⟨u6, hGlobL, _⟩ := hBindOk hOk
          have hOne := hForInListInv hGlobL (by
            intro x _ _ h
            split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h) (g, idx) hMemZip
          cases hV : (g.kind.valueType == g.init.valueType) with
          | true => exact LawfulBEq.eq_of_beq hV
          | false => simp [hV, throw, throwThe, MonadExceptOf.throw] at hOne
  have hTailAll : m.initializers.toList.Nodup ∧
      (∀ init ∈ m.initializers,
        ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
          sig.params.isEmpty = true ∧ sig.results.size = 1) ∧
      (∀ g ∈ m.globals, g.kind.valueType = g.init.valueType) := by
    cases hM : m.memory with
    | none =>
        rw [hM] at hShape
        cases hDS : m.dataSegments.isEmpty with
        | false => simp [hDS, throw, throwThe, MonadExceptOf.throw] at hShape
        | true =>
            simp only [hDS, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hShape
            exact hTailExtract _ hShape rfl
    | some mem =>
        rw [hM] at hShape
        by_cases hMin : mem.pagesMin.toNat ≤ 65536
        · simp only [hMin, ↓reduceIte] at hShape
          have hFinish : ∀ (r : Except SymbolicError Unit), r = .ok () →
              r = (do
                for (segment, index) in m.dataSegments.toList.zipIdx do
                  unless segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 do
                    throw (SymbolicError.dataSegmentOutOfBounds index)
                if (valFirstDup? m.initializers).isSome then
                  throw (SymbolicError.invalidInitializer m.initializers[0]!)
                for initializer in m.initializers do
                  let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                    throw (SymbolicError.invalidInitializer initializer)
                  unless signature.params.isEmpty && signature.results.size == 1 do
                    throw (SymbolicError.invalidInitializer initializer)
                for (global, index) in m.globals.toList.zipIdx do
                  unless global.kind.valueType == global.init.valueType do
                    throw (SymbolicError.invalidGlobalInitializer index)) →
              m.initializers.toList.Nodup ∧
              (∀ init ∈ m.initializers,
                ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
                  sig.params.isEmpty = true ∧ sig.results.size = 1) ∧
              (∀ g ∈ m.globals, g.kind.valueType = g.init.valueType) := by
            intro r hOk hr
            rw [hr] at hOk
            have ⟨uD, _, hOk⟩ := hBindOk hOk
            cases uD
            exact hTailExtract _ hOk rfl
          cases hPM : mem.pagesMax with
          | none =>
              rw [hPM] at hShape
              cases hEN : mem.exportName with
              | none => rw [hEN] at hShape; exact hFinish _ hShape rfl
              | some en =>
                  rw [hEN] at hShape
                  cases hA : m.exports.any (·.toString == en) with
                  | true => simp [hA, throw, throwThe, MonadExceptOf.throw] at hShape
                  | false => simp only [hA, Bool.false_eq_true, ↓reduceIte] at hShape; exact hFinish _ hShape rfl
          | some pMax =>
              rw [hPM] at hShape
              by_cases hLim : (decide (mem.pagesMin.toNat ≤ pMax.toNat) && decide (pMax.toNat ≤ 65536)) = true
              · simp only [hLim, ↓reduceIte] at hShape
                cases hEN : mem.exportName with
                | none => rw [hEN] at hShape; exact hFinish _ hShape rfl
                | some en =>
                    rw [hEN] at hShape
                    cases hA : m.exports.any (·.toString == en) with
                    | true => simp [hA, throw, throwThe, MonadExceptOf.throw] at hShape
                    | false => simp only [hA, Bool.false_eq_true, ↓reduceIte] at hShape; exact hFinish _ hShape rfl
              · simp [hLim, throw, throwThe, MonadExceptOf.throw] at hShape
        · simp [hMin, throw, throwThe, MonadExceptOf.throw] at hShape
  have ⟨hWF, hNoClo⟩ := hOpsWF m.runtimeOperations.toList 0 hValOps
  exact ⟨nodup_of_firstDuplicateIndexed?_none _ hD1,
    nodup_of_firstDuplicateIndexed?_none _ hD2,
    nodup_of_firstDuplicateIndexed?_none _ hD3,
    hOpsClosure, rfl,
    fun op hop => hWF op (Array.mem_toList_iff.mpr hop),
    fun op hop => hNoClo op (Array.mem_toList_iff.mpr hop),
    hImpP,
    nodup_of_firstDuplicateIndexed?_none _ hD4,
    nodup_of_firstDuplicateIndexed?_none _ hD5,
    nodup_of_firstDuplicateIndexed?_none _ hD6,
    nodup_of_firstDuplicateIndexed?_none _ hD7,
    hExpIn,
    hTailAll.1, hTailAll.2.1, hLV, hTailAll.2.2, hFns⟩

/-- **Part 2B (`ResidentPanicReport.installFunctions` General Coverage):**
For ANY symbolically validated module `m` with no pre-installed memory, no data
segments, no `panicCore` external import, no collisions with the 3 panic-report
declarations (`fir_panic_report_append`, `fir_panic_report_append_bounds`,
`fir_panic_report_reset`), and no export named `"memory"`:
`ResidentPanicReport.installFunctions { capacity := floorReportBytes } m`
succeeds with `floorReportDescriptor`, producing a symbolically validated module
`installed` that preserves `imports`, `runtimeOperations`, `initializers`,
`globals`, `dataSegments`, `AllInitializersHaveCacheGuard`, appends
`appendFunction` and `resetFunction`, exports `resetName`, and installs
`ResidentRuntime.residentMemory`. -/
theorem installFunctions_ok_of_valid_no_panic
    {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hMemNone : m.memory = none)
    (hDataEmpty : m.dataSegments = #[])
    (hNoPanic : ∀ imp ∈ m.imports, ResidentPanicReport.isPanicImport imp = false)
    (hNoResImp : ∀ imp ∈ m.imports,
      imp.declaration? ≠ some ResidentPanicReport.appendName ∧
      imp.declaration? ≠ some ResidentPanicReport.appendBoundsName ∧
      imp.declaration? ≠ some ResidentPanicReport.resetName)
    (hNoResFn : ∀ fn ∈ m.functions,
      fn.name ≠ ResidentPanicReport.appendName ∧
      fn.name ≠ ResidentPanicReport.appendBoundsName ∧
      fn.name ≠ ResidentPanicReport.resetName)
    (hNoMemExp : ∀ e ∈ m.exports, e.toString ≠ "memory") :
    let installed : Fir.Wasm.Module := {
      m with
      functions := m.functions ++
        #[ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor]
      exports := m.exports.push ResidentPanicReport.resetName
      memory := some ResidentRuntime.residentMemory }
    ResidentPanicReport.installFunctions { capacity := floorReportBytes } m =
      .ok (installed, floorReportDescriptor) ∧
    Fir.Wasm.validateModule installed = .ok () ∧
    (AllInitializersHaveCacheGuard m → AllInitializersHaveCacheGuard installed) := by
  dsimp only
  let installed : Fir.Wasm.Module := {
    m with
    functions := m.functions ++
      #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor]
    exports := m.exports.push ResidentPanicReport.resetName
    memory := some ResidentRuntime.residentMemory }
  obtain ⟨hFnNd, hCdNd, hDescNd, hOpsClosure, hCov, hOpsWF, hOpsNoClo,
    hImpPre, hImpKeyNd, hImpNameNd, hDeclNd, hExpNd, hExpIn,
    hInitNd, hInitSig, hLazyOk, hGlobOk, hFnsOk⟩ := validateModuleShape_facts hValid
  have hAppendNotInFns : ResidentPanicReport.appendName ∉ m.functions.map (·.name) := by
    intro h; obtain ⟨f, hf, hEq⟩ := Array.mem_map.mp h; exact (hNoResFn f hf).1 hEq
  have hResetNotInFns : ResidentPanicReport.resetName ∉ m.functions.map (·.name) := by
    intro h; obtain ⟨f, hf, hEq⟩ := Array.mem_map.mp h; exact (hNoResFn f hf).2.2 hEq
  have hAppendNotInImps : ResidentPanicReport.appendName ∉ m.imports.filterMap (·.declaration?) := by
    intro h; obtain ⟨imp, himp, hEq⟩ := Array.mem_filterMap.mp h; exact (hNoResImp imp himp).1 hEq
  have hResetNotInImps : ResidentPanicReport.resetName ∉ m.imports.filterMap (·.declaration?) := by
    intro h; obtain ⟨imp, himp, hEq⟩ := Array.mem_filterMap.mp h; exact (hNoResImp imp himp).2.2 hEq
  have hAppNeReset : ResidentPanicReport.appendName ≠ ResidentPanicReport.resetName := by decide
  have hValI : Fir.Wasm.validateModule installed = .ok () := by
    apply validateModule_ok_of_parts
    · show ((m.functions ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor]).map (·.name)).toList.Nodup
      simp only [Array.map_append, Array.toList_append, List.nodup_append]
      refine ⟨hFnNd, ?_, ?_⟩
      · simp [ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction, hAppNeReset]
      · intro a ha b hb hEq
        subst hEq
        simp only [Array.toList_map, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, ResidentPanicReport.appendFunction,
          ResidentPanicReport.resetFunction] at hb
        rcases hb with rfl | rfl
        · exact hAppendNotInFns (Array.mem_toList_iff.mp ha)
        · exact hResetNotInFns (Array.mem_toList_iff.mp ha)
    · exact hCdNd
    · exact hDescNd
    · exact hOpsClosure
    · show runtimeOperationsValid installed installed.checkIndex.callSignature? installed.runtimeOperations
        (collectRuntimeOps (m.functions ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor])) = true
      rw [collectRuntimeOps_append_no_ops]
      · rw [runtimeOperationsValid_iff] at hCov ⊢
        refine ⟨hCov.1, fun op hop => ?_⟩
        rcases hCov.2 op hop with hCol | hDC
        · exact Or.inl hCol
        · right
          cases op with
          | cacheSet n k =>
              simp only [isDeclaredInitializerCacheSet, Bool.and_eq_true] at hDC ⊢
              refine ⟨hDC.1, ?_⟩
              cases hS : m.checkIndex.callSignature? (.declaration n) with
              | none => simp [hS] at hDC
              | some sig =>
                  rw [hS] at hDC
                  rw [checkIndex_callSignature?_append_functions m installed _ rfl rfl (.declaration n) sig hS]
                  exact hDC.2
          | _ => simp [isDeclaredInitializerCacheSet] at hDC
      · intro f hf
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact appendFunction_no_runtime_ops
        · exact resetFunction_no_runtime_ops
    · exact hOpsWF
    · exact hOpsNoClo
    · exact hImpPre
    · exact hImpKeyNd
    · exact hImpNameNd
    · show ((m.imports.filterMap (·.declaration?)) ++
        (m.functions ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor]).map (·.name)).toList.Nodup
      simp only [Array.map_append, Array.toList_append, ← List.append_assoc]
      rw [List.nodup_append]
      refine ⟨by simpa only [Array.toList_append] using hDeclNd, ?_, ?_⟩
      · simp [ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction, hAppNeReset]
      · intro a ha b hb hEq
        subst hEq
        simp only [Array.toList_map, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, ResidentPanicReport.appendFunction,
          ResidentPanicReport.resetFunction] at hb
        simp only [List.mem_append] at ha
        rcases hb with rfl | rfl
        · rcases ha with h1 | h2
          · exact hAppendNotInImps (Array.mem_toList_iff.mp h1)
          · exact hAppendNotInFns (Array.mem_toList_iff.mp h2)
        · rcases ha with h1 | h2
          · exact hResetNotInImps (Array.mem_toList_iff.mp h1)
          · exact hResetNotInFns (Array.mem_toList_iff.mp h2)
    · show (m.exports.push ResidentPanicReport.resetName).toList.Nodup
      rw [Array.toList_push, List.nodup_append]
      refine ⟨hExpNd, by simp, ?_⟩
      intro a ha b hb hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb; subst hEq
      exact hResetNotInFns (hExpIn _ (Array.mem_toList_iff.mp ha))
    · intro e he
      simp only [installed, Array.mem_push] at he
      simp only [installed, Array.map_append, Array.mem_append]
      rcases he with hOld | rfl
      · exact Or.inl (hExpIn e hOld)
      · right
        simp [ResidentPanicReport.resetFunction]
    · show ResidentRuntime.residentMemory.pagesMin.toNat ≤ 65536 ∧ _
      refine ⟨by decide, fun _ h => by simp [ResidentRuntime.residentMemory] at h, ?_,
        fun _ h => by simp [installed, hDataEmpty] at h⟩
      intro expName hEN e he
      simp only [ResidentRuntime.residentMemory, Option.some.injEq] at hEN
      subst hEN
      simp only [installed, Array.mem_push] at he
      rcases he with hOld | rfl
      · exact hNoMemExp e hOld
      · exact resetName_toString_ne_memory
    · exact hInitNd
    · intro init hinit
      obtain ⟨sig, hSig, hP, hR⟩ := hInitSig init hinit
      exact ⟨sig, checkIndex_callSignature?_append_functions m installed _ rfl rfl _ _ hSig, hP, hR⟩
    · show installed.lazyCacheInitializersValid = true
      unfold Module.lazyCacheInitializersValid at hLazyOk ⊢
      simp only [Bool.and_eq_true] at hLazyOk ⊢
      refine ⟨hLazyOk.1, ?_⟩
      rw [Array.all_eq_true']
      have hOldAll := Array.all_eq_true'.mp hLazyOk.2
      intro init hinit
      have hOld := hOldAll init hinit
      cases hS : m.callSignature? (.declaration init) with
      | none => simp [hS] at hOld
      | some sig =>
          rw [hS] at hOld
          rw [callSignature?_append_functions m installed _ rfl rfl (.declaration init) sig hS]
          exact hOld
    · exact hGlobOk
    · intro f hf
      simp only [installed, Array.mem_append, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with hOld | rfl | rfl
      · have hCG := cacheGlobalKinds_append_functions m installed _ rfl rfl rfl hValid
        exact validateFunction_mono (m1 := m) (m2 := installed) (fun _ => rfl)
          (fun i k hk => by
            simp only [validationContext, Module.checkIndex, CheckContext.globalKinds,
              Module.globalKinds] at hk ⊢
            change (installed.cacheGlobalKinds ++ installed.globals.map (·.kind))[i]? = some k
            rw [hCG]; exact hk)
          (fun t s hs => checkIndex_callSignature?_append_functions m installed _ rfl rfl t s hs)
          (hFnsOk f hOld)
      · exact validateFunction_appendFunction (m := installed) rfl
      · exact validateFunction_resetFunction (m := installed) rfl
  have hInst : ResidentPanicReport.installFunctions { capacity := floorReportBytes } m =
      .ok (installed, floorReportDescriptor) := by
    unfold ResidentPanicReport.installFunctions rprValidateInput rprValidateOutput
    rw [hValid, hDataEmpty, place_floorReportBytes_empty]
    have hMemAll : m.memory.all (· == ResidentRuntime.residentMemory) = true := by
      rw [hMemNone]; rfl
    have hNoPanicStep : rprInstallPanic m = .ok m := by
      unfold rprInstallPanic
      have hEmp : m.imports.filter ResidentPanicReport.isPanicImport = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        cases hSz : (m.imports.filter ResidentPanicReport.isPanicImport).size with
        | zero => rfl
        | succ n =>
            have hMem : (m.imports.filter ResidentPanicReport.isPanicImport)[0]'(by omega) ∈
                m.imports.filter ResidentPanicReport.isPanicImport := Array.getElem_mem (by omega)
            obtain ⟨hIn, hTrue⟩ := Array.mem_filter.mp hMem
            rw [hNoPanic _ hIn] at hTrue
            cases hTrue
      simp [hEmp, pure, Except.pure]
    rw [hMemAll]
    dsimp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
    simp only [↓reduceIte]
    rw [forIn_list_except_ok (h := by
      intro nm hnm
      have hNoI : m.imports.any (·.declaration? == some nm) = false := by
        cases hA : m.imports.any (·.declaration? == some nm) with
        | false => rfl
        | true =>
            obtain ⟨i, _, hi, hEq⟩ := Array.any_iff_exists.mp hA
            have hDecl := beq_iff_eq.mp hEq.2
            have hMemI := Array.getElem_mem hEq.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
            rcases hnm with rfl | rfl | rfl
            · exact absurd hDecl (hNoResImp _ hMemI).1
            · exact absurd hDecl (hNoResImp _ hMemI).2.1
            · exact absurd hDecl (hNoResImp _ hMemI).2.2
      have hNoF : m.functions.any (·.name == nm) = false := by
        cases hA : m.functions.any (·.name == nm) with
        | false => rfl
        | true =>
            obtain ⟨i, _, hi, hEq⟩ := Array.any_iff_exists.mp hA
            have hName := beq_iff_eq.mp hEq.2
            have hMemF := Array.getElem_mem hEq.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
            rcases hnm with rfl | rfl | rfl
            · exact absurd hName (hNoResFn _ hMemF).1
            · exact absurd hName (hNoResFn _ hMemF).2.1
            · exact absurd hName (hNoResFn _ hMemF).2.2
      simp [hNoI, hNoF])]
    dsimp only
    rw [hNoPanicStep]
    change (Except.map (fun _ => installed)
      ((Fir.Wasm.validateModule installed).mapError ResidentPanicReport.Error.invalidOutput) >>=
      fun v => Except.ok (v, floorReportDescriptor)) = .ok (installed, floorReportDescriptor)
    rw [hValI]
    rfl
  refine ⟨hInst, hValI, ?_⟩
  intro hGuard name hInit fn hFn hFnName
  simp only [Array.mem_append, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hFn
  rcases hFn with hOld | rfl | rfl
  · exact hGuard name hInit fn hOld hFnName
  · exfalso
    have hIn : name ∈ m.functions.map (·.name) ∨ name ∈ m.imports.filterMap (·.declaration?) := by
      obtain ⟨sig, hSig, _, _⟩ := hInitSig name hInit
      by_cases h1 : name ∈ m.imports.filterMap (·.declaration?)
      · exact Or.inr h1
      · left
        have hNoImp : m.imports.find? (·.declaration? == some name) = none := by
          rw [Array.find?_eq_none]
          intro imp himp hEq
          exact h1 (Array.mem_filterMap.mpr ⟨imp, himp, beq_iff_eq.mp hEq⟩)
        have hOldAll : ∀ x ∈ m.initializers, (m.callSignature? (.declaration x)).isSome = true := by
          unfold Module.lazyCacheInitializersValid at hLazyOk
          simp only [Bool.and_eq_true] at hLazyOk
          intro x hx
          have h := Array.all_eq_true'.mp hLazyOk.2 x hx
          cases hC : m.callSignature? (.declaration x) with
          | none => simp [hC] at h
          | some _ => rfl
        have hSome := hOldAll name hInit
        simp only [Module.callSignature?, hNoImp] at hSome
        cases hF : m.functions.find? (·.name == name) with
        | none => simp [hF] at hSome
        | some f0 =>
            have hMemF0 := Array.mem_of_find?_eq_some hF
            have hEqF0 : f0.name = name := beq_iff_eq.mp (Array.find?_some (p := fun (x : Function) => x.name == name) hF)
            exact Array.mem_map.mpr ⟨f0, hMemF0, hEqF0⟩
    rw [← hFnName] at hIn
    rcases hIn with hF | hI
    · exact hAppendNotInFns hF
    · exact hAppendNotInImps hI
  · exfalso
    have hIn : name ∈ m.functions.map (·.name) ∨ name ∈ m.imports.filterMap (·.declaration?) := by
      by_cases h1 : name ∈ m.imports.filterMap (·.declaration?)
      · exact Or.inr h1
      · left
        have hNoImp : m.imports.find? (·.declaration? == some name) = none := by
          rw [Array.find?_eq_none]
          intro imp himp hEq
          exact h1 (Array.mem_filterMap.mpr ⟨imp, himp, beq_iff_eq.mp hEq⟩)
        have hOldAll : ∀ x ∈ m.initializers, (m.callSignature? (.declaration x)).isSome = true := by
          unfold Module.lazyCacheInitializersValid at hLazyOk
          simp only [Bool.and_eq_true] at hLazyOk
          intro x hx
          have h := Array.all_eq_true'.mp hLazyOk.2 x hx
          cases hC : m.callSignature? (.declaration x) with
          | none => simp [hC] at h
          | some _ => rfl
        have hSome := hOldAll name hInit
        simp only [Module.callSignature?, hNoImp] at hSome
        cases hF : m.functions.find? (·.name == name) with
        | none => simp [hF] at hSome
        | some f0 =>
            have hMemF0 := Array.mem_of_find?_eq_some hF
            have hEqF0 : f0.name = name := beq_iff_eq.mp (Array.find?_some (p := fun (x : Function) => x.name == name) hF)
            exact Array.mem_map.mpr ⟨f0, hMemF0, hEqF0⟩
    rw [← hFnName] at hIn
    rcases hIn with hF | hI
    · exact hResetNotInFns hF
    · exact hResetNotInImps hI

theorem prepare_fn_names_and_exports_binary (m : Fir.Wasm.Module)
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    (∀ fn ∈ (BinaryNames.prepare m).functions, ∃ fn0 ∈ m.functions, fn.name = binaryName fn0.name) ∧
    (∀ e ∈ (BinaryNames.prepare m).exports, ∃ n, e = binaryName n) ∧
    (∀ imp ∈ (BinaryNames.prepare m).imports, ∀ n, imp.declaration? = some n →
      imp ∈ m.imports) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hExpIn, _, _, _, _, _⟩ := validateModuleShape_facts hValid
  have hReg : ∀ (fns : List Function) (acc : Std.HashMap Name Name) (fn : Function),
      fn ∈ fns →
      (∀ k v, acc[k]? = some v → v = binaryName k) →
      let tbl := fns.foldl bnRegister acc
      (tbl[fn.name]?.getD fn.name) = binaryName fn.name := by
    intro fns acc fn hfn hAcc
    have hPres : ∀ (xs : List Function) (t : Std.HashMap Name Name) (k : Name),
        (∀ x v, t[x]? = some v → v = binaryName x) →
        (t[k]?.getD k = binaryName k → ((xs.foldl bnRegister t)[k]?.getD k) = binaryName k) := by
      intro xs t k ht hk
      induction xs generalizing t with
      | nil => exact hk
      | cons g rest ih =>
          simp only [List.foldl_cons]
          apply ih
          · intro x v hv
            unfold bnRegister at hv
            split at hv
            · exact ht x v hv
            · rw [Std.HashMap.getElem?_insert] at hv
              split at hv
              · next heq =>
                  have := beq_iff_eq.mp heq
                  subst this; exact (Option.some.inj hv).symm
              · exact ht x v hv
          · unfold bnRegister
            by_cases hP : binaryPlain g.name = true
            · rw [ite_eq_left hP]; exact hk
            · rw [ite_eq_right hP, Std.HashMap.getElem?_insert]
              split
              · next heq =>
                  have := beq_iff_eq.mp heq
                  subst this; rfl
              · exact hk
    induction fns generalizing acc with
    | nil => cases hfn
    | cons g rest ih =>
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hfn with rfl | hR
        · apply hPres rest (bnRegister acc fn) fn.name
          · intro x v hv
            unfold bnRegister at hv
            split at hv
            · exact hAcc x v hv
            · rw [Std.HashMap.getElem?_insert] at hv
              split at hv
              · next heq => have := beq_iff_eq.mp heq; subst this; exact (Option.some.inj hv).symm
              · exact hAcc x v hv
          · unfold bnRegister binaryName
            by_cases hP : binaryPlain fn.name = true
            · rw [ite_eq_left hP, ite_eq_left hP]
              cases hGet : acc[fn.name]? with
              | none => rfl
              | some v =>
                  have hv := hAcc fn.name v hGet
                  rw [hv]; unfold binaryName; rw [ite_eq_left hP]; rfl
            · rw [ite_eq_right hP, ite_eq_right hP, Std.HashMap.getElem?_insert_self]
              rfl
        · apply ih (bnRegister acc g) hR
          intro x v hv
          unfold bnRegister at hv
          split at hv
          · exact hAcc x v hv
          · rw [Std.HashMap.getElem?_insert] at hv
            split at hv
            · next heq => have := beq_iff_eq.mp heq; subst this; exact (Option.some.inj hv).symm
            · exact hAcc x v hv
  have hPlainOfEmpty : (bnTable m).isEmpty = true → ∀ fn ∈ m.functions, binaryPlain fn.name = true := by
    intro hEmp fn hfn
    have hTbl : ∀ (fns : List Function) (acc : Std.HashMap Name Name),
        (fns.foldl bnRegister acc).isEmpty = true →
        acc.isEmpty = true ∧ ∀ g ∈ fns, binaryPlain g.name = true := by
      intro fns
      induction fns with
      | nil => intro acc h; exact ⟨h, fun _ hMem => by cases hMem⟩
      | cons g rest ih =>
          intro acc h
          simp only [List.foldl_cons] at h
          have ⟨h1, h2⟩ := ih (bnRegister acc g) h
          unfold bnRegister at h1
          by_cases hP : binaryPlain g.name = true
          · rw [ite_eq_left hP] at h1
            refine ⟨h1, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hR
            · exact hP
            · exact h2 x hR
          · rw [ite_eq_right hP] at h1
            simp [Std.HashMap.isEmpty_insert] at h1
    unfold bnTable at hEmp
    rw [← Array.foldl_toList] at hEmp
    exact (hTbl m.functions.toList {} hEmp).2 fn (Array.mem_toList_iff.mpr hfn)
  unfold BinaryNames.prepare
  by_cases hE : ((bnTable m).isEmpty && m.functions.all bnFunctionLocalsPlain) = true
  · rw [ite_eq_left hE]
    have hPl := hPlainOfEmpty (Bool.and_eq_true _ _ |>.mp hE).1
    refine ⟨?_, ?_, fun _ himp _ _ => himp⟩
    · intro fn hfn
      exact ⟨fn, hfn, by unfold binaryName; rw [ite_eq_left (hPl fn hfn)]⟩
    · intro e he
      obtain ⟨fn, hfn, hName⟩ := Array.mem_map.mp (hExpIn e he)
      subst hName
      exact ⟨fn.name, by unfold binaryName; rw [ite_eq_left (hPl fn hfn)]⟩
  · rw [ite_eq_right hE]
    refine ⟨?_, ?_, ?_⟩
    · intro fn hfn
      obtain ⟨fn0, hfn0, rfl⟩ := Array.mem_map.mp hfn
      refine ⟨fn0, hfn0, ?_⟩
      unfold bnTable
      rw [← Array.foldl_toList]
      exact hReg m.functions.toList {} fn0 (Array.mem_toList_iff.mpr hfn0) (fun _ _ h => by simp at h)
    · intro e he
      obtain ⟨e0, he0, rfl⟩ := Array.mem_map.mp he
      obtain ⟨fn0, hfn0, hName⟩ := Array.mem_map.mp (hExpIn e0 he0)
      subst hName
      refine ⟨fn0.name, ?_⟩
      unfold bnTable
      rw [← Array.foldl_toList]
      exact hReg m.functions.toList {} fn0 (Array.mem_toList_iff.mpr hfn0) (fun _ _ h => by simp at h)
    · intro imp himp n hn
      obtain ⟨imp0, himp0, rfl⟩ := Array.mem_map.mp himp
      cases hK : imp0.key with
      | runtime op =>
          simp [hK, Import.declaration?] at hn
      | external ext =>
          simpa [hK] using himp0

private theorem residentFamilies_none_panic_report :
    (ResidentLinker.residentFamilies.all fun (names, _) =>
      names.toList.all fun n =>
        n != ResidentPanicReport.appendName &&
        n != ResidentPanicReport.appendBoundsName &&
        n != ResidentPanicReport.resetName) = true := by
  decide

private theorem residentExtern_ne_panic_report_names {d : Spec.Decl}
    (hRes : Fir.Compiler.Contract.residentExtern d = true) :
    d.name ≠ ResidentPanicReport.appendName ∧
    d.name ≠ ResidentPanicReport.appendBoundsName ∧
    d.name ≠ ResidentPanicReport.resetName := by
  unfold Fir.Compiler.Contract.residentExtern at hRes
  cases hImp : Fir.Wasm.externalImport d with
  | error _ => simp [hImp] at hRes
  | ok imp =>
      simp only [hImp] at hRes
      have hMem : ∃ family ∈ ResidentLinker.residentFamilies, d.name ∈ family.1.toList := by
        unfold ResidentLinker.implements at hRes
        cases hRS : ResidentLinker.residentSignature? d.name with
        | none => rw [hRS] at hRes; cases hRes
        | some s =>
            unfold ResidentLinker.residentSignature? at hRS
            cases hMath : ExternalRuntime.mathDeclarations.contains d.name with
            | true => rw [hMath] at hRS; cases hRS
            | false =>
                rw [hMath] at hRS
                simp only [Bool.false_eq_true, ↓reduceIte] at hRS
                have go : ∀ (xs : List (Array Name × (Name → Option Signature))),
                    (xs.findSome? fun (names, signature?) =>
                      if names.contains d.name then signature? d.name else none) = some s →
                    ∃ x ∈ xs, (if x.1.contains d.name then x.2 d.name else none) = some s := by
                  intro xs
                  induction xs with
                  | nil => intro h; cases h
                  | cons x rest ih =>
                      intro h
                      simp only [List.findSome?_cons] at h
                      cases hx : (if x.1.contains d.name then x.2 d.name else none) with
                      | some s' => rw [hx] at h; cases h; exact ⟨x, List.mem_cons_self, hx⟩
                      | none =>
                          rw [hx] at h
                          obtain ⟨y, hy, hys⟩ := ih h
                          exact ⟨y, List.mem_cons_of_mem _ hy, hys⟩
                obtain ⟨fam, hFamMem, hFamSig⟩ := go ResidentLinker.residentFamilies hRS
                cases hc : fam.1.contains d.name with
                | false => rw [hc] at hFamSig; cases hFamSig
                | true => exact ⟨fam, hFamMem, Array.mem_toList_iff.mpr (Array.mem_of_contains_eq_true hc)⟩
      obtain ⟨fam, hFamMem, hInFam⟩ := hMem
      have hAllFam := List.all_eq_true.mp residentFamilies_none_panic_report fam hFamMem
      have hOne := List.all_eq_true.mp hAllFam d.name hInFam
      simp only [Bool.and_eq_true, bne_iff_ne] at hOne
      exact ⟨hOne.1.1, hOne.1.2, hOne.2⟩

/-- **Part 2B (`installFunctions` + `CachedExport.route` for every `Accepted ∧ binaryBackend.Supported` program):**
Composes `EncodeCoverage.prepared_then_routed_ok_of_accepted`,
`installFunctions_ok_of_valid_no_panic`, and `RoutedCoverage.route_ok_of_valid_and_guard`:
for EVERY `Accepted`, `binaryBackend.Supported` module (without a `panicCore`
external import, and with `NoErasedCachedCalls`, `DirectErasedJumpsProgram`,
`NoApplyNameCollision`), the first two stages of `ResidentPanicReport.link`
(`installFunctions` and `CachedExport.route`) ALWAYS succeed and preserve
symbolic validation and export readiness! -/
theorem installFunctions_and_route_ok_of_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hNoPanicDecl : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Spec.isPanicCore d.name attr = false)
    (_hNoErased : NoErasedCachedCalls m.program)
    (_hDirect : DirectErasedJumpsProgram m.program)
    (_hNoApply : NoApplyNameCollision m.program) :
    ∃ raw lowered installed routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      let prepared := BinaryNames.prepare lowered
      ResidentPanicReport.installFunctions { capacity := floorReportBytes } prepared =
        .ok (installed, floorReportDescriptor) ∧
      Fir.Wasm.validateModule installed = .ok () ∧
      AllInitializersHaveCacheGuard installed ∧
      CachedExport.route installed
        ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
          ResidentPanicReport.resetName) = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () ∧
      (∀ e ∈ entries,
        binaryName e ∈ routed.exports ∧
        ∃ fn ∈ routed.functions, fn.name = binaryName e) := by
  obtain ⟨raw, lowered, preRouted, hLow, hTail, hValP, hGuardP, hPreRoute, _, hPreExp, _⟩ :=
    EncodeCoverage.prepared_then_routed_ok_of_validated hAcc hSup hResExt
  have hValLow : Fir.Wasm.validateModule lowered = .ok () := by
    have hNames := Coverage.accepted_program_names_unique hAcc
    obtain ⟨_, l', _, _, hT', hVL'⟩ :=
      GeneralCoverage.lowerWithTailCalls_ok_of_validated hSup.1 hNames
    have : l' = lowered := Except.ok.inj (hT'.symm.trans hTail)
    subst this; exact hVL'
  have ⟨hLowMem, hLowData, _⟩ := lowerWithTailCalls_memory_data_globals hTail
  have ⟨hPrepMem, hPrepData, _⟩ := prepare_preserves_memory_data_globals lowered
  have ⟨hPrepFnsBin, hPrepExpsBin, hPrepImpsBack⟩ := prepare_fn_names_and_exports_binary lowered hValLow
  have ⟨raw', hLow', hTailImp, _, _, _, _⟩ := Coverage.lowerWithTailCalls_preserves_module_tables hTail
  have hRawEq : raw' = raw := Except.ok.inj (hLow'.symm.trans hLow)
  subst raw'
  obtain ⟨_, extRows, _, hExtRowsOk, _, _, hRawMod⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
  have hImpSource : ∀ imp0 ∈ lowered.imports, ∀ n, imp0.declaration? = some n →
      ∃ d ∈ m.program.decls, ∃ attr, d.value = .extern attr ∧ d.name = n ∧
        ∀ types, imp0.externalTypes? = some types → types.isPanicCore = Spec.isPanicCore d.name attr := by
    intro imp0 himp0 n hn
    rw [hTailImp, hRawMod] at himp0
    simp only [Fir.Wasm.loweredModule, Array.mem_append] at himp0
    rcases himp0 with hRt | hExt
    · obtain ⟨_, _, rfl⟩ := Array.mem_mapIdx.mp hRt
      simp [Fir.Wasm.runtimeImport, Import.declaration?] at hn
    · have ⟨hRev, _⟩ := ecArrayFilterMapMInv hExtRowsOk
      obtain ⟨d, hdMem, hRowOk⟩ := hRev imp0 hExt
      unfold Fir.Wasm.externalDeclarationRow at hRowOk
      cases hVal : d.value with
      | code _ => simp [hVal, pure, Except.pure] at hRowOk
      | extern attr =>
          simp only [hVal, pure, Except.pure] at hRowOk
          cases hEI : Fir.Wasm.externalImport d with
          | error _ => simp [hEI] at hRowOk
          | ok eimp =>
              simp only [hEI, Except.ok.injEq, Option.some.injEq] at hRowOk
              subst hRowOk
              unfold Fir.Wasm.externalImport at hEI
              simp only [Bind.bind, Except.bind, pure, Except.pure] at hEI
              cases hSig : ({ params := d.params.map (·.type), result := d.type } : Fir.Wasm.ExternalTypes).signature with
              | error _ => simp [hSig] at hEI
              | ok sig =>
                  simp only [hSig, Except.ok.injEq] at hEI
                  subst hEI
                  simp only [Import.declaration?, Option.some.injEq] at hn
                  refine ⟨d, hdMem, attr, hVal, hn, fun types hT => ?_⟩
                  simp only [hVal, Option.some.injEq] at hT
                  subst hT; rfl
  have hInstAll := installFunctions_ok_of_valid_no_panic
    (m := BinaryNames.prepare lowered)
    hValP (hPrepMem.trans hLowMem) (hPrepData.trans hLowData)
    (fun imp himp => by
      cases hD : imp.declaration? with
      | none => simp [ResidentPanicReport.isPanicImport, hD]
      | some n =>
          have hInLow := hPrepImpsBack imp himp n hD
          obtain ⟨d, hd, attr, hVal, hNm, hIsP⟩ := hImpSource imp hInLow n hD
          have hNP := hNoPanicDecl d hd attr hVal
          have hNe : imp.declaration? ≠ some ResidentPanicReport.panicFunction.name := by
            intro hEq
            have hN : n = `panicCore := Option.some.inj (hD.symm.trans hEq)
            have : Spec.isPanicCore d.name attr = true := by
              simp [Spec.isPanicCore, hNm, hN]
            rw [hNP] at this; cases this
          exact ResidentPanicReport.isPanicImport_of_nonPanic hNe fun types hT => by
            rw [hIsP types hT, hNP])
    (fun imp himp => by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have hInLow := hPrepImpsBack imp himp _ h
        obtain ⟨d, hd, attr, hVal, hNm, _⟩ := hImpSource imp hInLow _ h
        exact (residentExtern_ne_panic_report_names (hResExt d hd attr hVal)).1 hNm
      · have hInLow := hPrepImpsBack imp himp _ h
        obtain ⟨d, hd, attr, hVal, hNm, _⟩ := hImpSource imp hInLow _ h
        exact (residentExtern_ne_panic_report_names (hResExt d hd attr hVal)).2.1 hNm
      · have hInLow := hPrepImpsBack imp himp _ h
        obtain ⟨d, hd, attr, hVal, hNm, _⟩ := hImpSource imp hInLow _ h
        exact (residentExtern_ne_panic_report_names (hResExt d hd attr hVal)).2.2 hNm)
    (fun fn hfn => by
      obtain ⟨fn0, _, hEq⟩ := hPrepFnsBin fn hfn
      rw [hEq]
      refine ⟨fun h => simple_fir_name_ne_binaryName fn0.name "panic_report_append" h,
              fun h => simple_fir_name_ne_binaryName fn0.name "panic_report_append_bounds" h,
              fun h => simple_fir_name_ne_binaryName fn0.name "panic_report_reset" h⟩)
    (fun e he => by
      obtain ⟨n, rfl⟩ := hPrepExpsBin e he
      exact binaryName_ne_memory_str n)
  let installed : Fir.Wasm.Module := {
    BinaryNames.prepare lowered with
    functions := (BinaryNames.prepare lowered).functions ++
      #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor]
    exports := (BinaryNames.prepare lowered).exports.push ResidentPanicReport.resetName
    memory := some ResidentRuntime.residentMemory }
  have hInst : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare lowered) = .ok (installed, floorReportDescriptor) := hInstAll.1
  have hValI : Fir.Wasm.validateModule installed = .ok () := hInstAll.2.1
  have hGuardI : AllInitializersHaveCacheGuard installed := hInstAll.2.2 hGuardP
  obtain ⟨routed, hRoute, hValR⟩ :=
    RoutedCoverage.route_ok_of_valid_and_guard
      (entries := (entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName)
      hValI hGuardI
  have hPreMeta := RoutedCoverage.route_preserves_metadata hPreRoute
  have hRouteMeta := RoutedCoverage.route_preserves_metadata hRoute
  refine ⟨raw, lowered, installed, routed, hLow, hTail, hInst, hValI, hGuardI, hRoute, hValR, ?_⟩
  intro e he
  obtain ⟨hBEPreExp, fPre, hFPre, hFPreName⟩ := hPreExp e he
  have hBEPrepExp : binaryName e ∈ (BinaryNames.prepare lowered).exports := by
    rw [hPreMeta.2.1] at hBEPreExp; exact hBEPreExp
  have hBEInstExp : binaryName e ∈ installed.exports := by
    simp [installed, Array.mem_push, hBEPrepExp]
  have hBERoutedExp : binaryName e ∈ routed.exports := by
    rw [hRouteMeta.2.1]; exact hBEInstExp
  have hBEInstFn : ∃ fn ∈ installed.functions, fn.name = binaryName e := by
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hExpInI, _, _, _, _, _⟩ := validateModuleShape_facts hValI
    obtain ⟨fn, hfn, hNm⟩ := Array.mem_map.mp (hExpInI (binaryName e) hBEInstExp)
    exact ⟨fn, hfn, hNm⟩
  obtain ⟨fnI, hFnI, hFnIName⟩ := hBEInstFn
  obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp hFnI
  obtain ⟨hIdx', hRName, _, _⟩ := hRouteMeta.2.2.2.2.2 idx hIdx
  exact ⟨hBERoutedExp, routed.functions[idx]'hIdx', Array.getElem_mem hIdx', by rw [hRName, hAt, hFnIName]⟩

end Fir.Compiler.LinkCoverage

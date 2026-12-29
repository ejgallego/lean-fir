import FirTalos.Binary.RuntimeLayout
import FirTalos.Binary.AllocOpsPlaced

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Wasm (CallTarget Function Instruction RuntimeOp AbiKind validateModule)
open FirTalos.Binary FirTalos.Binary.HelperStays
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.TailCallRefinement
open private installPanic from Fir.Wasm.Emit.ResidentPanicReport
open private availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private rewrite operation from Fir.Wasm.Emit.BinaryNames
open private table table_reference from Fir.Wasm.Emit.BinaryNames

/-- Imports handled by the core operation family or by a designated external
primitive family. This describes source layout independently of the concrete
helper placement and refinement proofs supplied for each family. -/
def ExternalImports (Ext : Name → Prop) (m : Fir.Wasm.Module) : Prop :=
  ∀ i ∈ m.imports,
    (∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op)) ∨
    (∃ decl, i.key = .external decl ∧ Ext decl)

private theorem allocating_operation (rename : Name → Name) {op : RuntimeOp}
    (allocating : AllocatingOps op) : AllocatingOps (operation rename op) := by
  rcases allocating with direct | pap
  · rcases direct with ctor | literal | box
    · rcases ctor with ⟨info, fields, result, rfl⟩
      exact .inl (.inl ⟨info, fields, result, rfl⟩)
    · rcases literal with ⟨value, result, rfl⟩
      exact .inl (.inr (.inl ⟨value, result, rfl⟩))
    · rcases box with ⟨kind, result, rfl⟩
      exact .inl (.inr (.inr ⟨kind, result, rfl⟩))
  · rcases pap with ⟨fn, arity, fixed, fields, result, rfl⟩
    exact .inr ⟨rename fn, arity, fixed, fields, result, rfl⟩

/-- Binary name preparation preserves the mixed import classifier. Runtime
keys are renamed within their operation family. External declaration keys are
left untouched. -/
theorem prepare_externalImports {Ext : Name → Prop} {m : Fir.Wasm.Module}
    (imports : ExternalImports Ext m) : ExternalImports Ext (BinaryNames.prepare m) := by
  have rename_eq : (fun n => ((table m)[n]?).getD n) =
      BinaryNames.reference m := by
    funext n
    exact table_reference m n
  unfold ExternalImports BinaryNames.prepare
  dsimp only
  split
  · exact imports
  · intro i mem
    simp only [rewrite] at mem
    obtain ⟨j, memJ, rfl⟩ := Array.mem_map.mp mem
    rcases imports j memJ with ⟨op, key, operations⟩ | ⟨decl, key, external⟩
    · refine .inl ⟨operation (BinaryNames.reference m) op, ?_, ?_⟩
      · simp only [key, rename_eq]
      · rcases operations with nonallocating | allocating
        · have fixed : operation (BinaryNames.reference m) op = op :=
          FirTalos.Binary.NonAllocatingCoreContract.nonAllocating_operation_fixed _ nonallocating
          rw [fixed]
          exact .inl nonallocating
        · exact .inr (allocating_operation _ allocating)
    · refine .inr ⟨decl, ?_, external⟩
      simp only [key]

/-- Every imported call target in a mixed module falls to a nonempty code
sequence when the corresponding runtime family or external declaration does.
The bound excludes declaration calls resolved to local functions. -/
theorem externalImports_falls_for
    {Ext : Name → Prop} {m : Fir.Wasm.Module} {c : FirTalos.Linker.Code}
    {D : RuntimeOp → Prop}
    (imports : ∀ i ∈ m.imports,
      (∃ op, i.key = .runtime op ∧ D op) ∨ ∃ name, i.key = .external name ∧ Ext name)
    (runtime : ∀ op, D op →
      FirTalos.Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [])
    (decls : ∀ name, Ext name → ∀ k,
      findImportTarget? m (.declaration name) = some k →
      FirTalos.Linker.Falls (c (.declaration name)) ∧ c (.declaration name) ≠ []) :
    ∀ t k, callIndex? m t = some k → k < m.imports.size →
      FirTalos.Linker.Falls (c t) ∧ c t ≠ [] := by
  intro target k called inRange
  cases target with
  | runtime op =>
      have found : findImportTarget? m (.runtime op) = some k := by
        simpa [callIndex?] using called
      have found' : m.imports.findIdx? (fun sourceImport =>
          sourceImport.operation? == some op) = some k := by
        simpa [findImportTarget?] using found
      obtain ⟨lt, predicate, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found'
      have atImport : m.imports[k]? = some m.imports[k] :=
        Array.getElem?_eq_getElem lt
      rcases imports _ (Array.mem_of_getElem? atImport) with
        ⟨actual, key, family⟩ | ⟨decl, key, external⟩
      · have same : actual = op := by
          simpa [Fir.Wasm.Import.operation?, key] using predicate
        subst actual
        exact runtime op family
      · simp [Fir.Wasm.Import.operation?, key] at predicate
  | declaration name =>
      have imported : findImportTarget? m (.declaration name) = some k := by
        unfold callIndex? at called
        cases found : findImportTarget? m (.declaration name) with
        | some i =>
            simp [found] at called
            simpa [found] using congrArg some called
        | none =>
            simp [found, findFunctionTarget?] at called
            cases index : m.functions.findIdx? (·.name == name) <;>
              simp [index] at called
            omega
      have found' : m.imports.findIdx? (fun sourceImport =>
          sourceImport.declaration? == some name) = some k := by
        simpa [findImportTarget?] using imported
      obtain ⟨lt, predicate, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found'
      have atImport : m.imports[k]? = some m.imports[k] :=
        Array.getElem?_eq_getElem lt
      rcases imports _ (Array.mem_of_getElem? atImport) with
        ⟨op, key, family⟩ | ⟨decl, key, external⟩
      · simp [Fir.Wasm.Import.declaration?, key] at predicate
      · have same : decl = name := by
          simpa [Fir.Wasm.Import.declaration?, key] using predicate
        subst decl
        exact decls name external k imported

/-- Mixed core imports and designated external imports can use the generic
import fallthrough result with the ordinary core-operation classifier. -/
theorem externalImports_falls
    {Ext : Name → Prop} {m : Fir.Wasm.Module} {c : FirTalos.Linker.Code}
    (imports : ExternalImports Ext m)
    (runtime : ∀ op, NonAllocatingOps op ∨ AllocatingOps op →
      FirTalos.Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [])
    (decls : ∀ name, Ext name → ∀ k,
      findImportTarget? m (.declaration name) = some k →
      FirTalos.Linker.Falls (c (.declaration name)) ∧ c (.declaration name) ≠ []) :
    ∀ t k, callIndex? m t = some k → k < m.imports.size →
      FirTalos.Linker.Falls (c t) ∧ c t ≠ [] :=
  externalImports_falls_for (D := fun op => NonAllocatingOps op ∨ AllocatingOps op) imports runtime decls

namespace ExternalStability

open FirTalos.Renaming
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall sameFVar
  from Fir.Wasm.Emit.TailCall

private def Quiet (f : Function) (p : List Instruction) : Prop :=
  containsDirectSelfTailCall f p = false

private theorem parts {f : Function} {i : Instruction} {p : List Instruction}
    (quiet : Quiet f (i :: p)) :
    instructionContainsDirectSelfTailCall f i = false ∧ Quiet f p := by
  unfold Quiet containsDirectSelfTailCall at quiet
  split at quiet
  · next eq => cases eq; exact ⟨rfl, rfl⟩
  · next eq => cases eq; exact ⟨rfl, rfl⟩
  · next eq => cases eq; exact Bool.or_eq_false_iff.mp quiet
  · contradiction

private theorem quietCons {f : Function} {i : Instruction} {p : List Instruction}
    (a : instructionContainsDirectSelfTailCall f i = false) (b : Quiet f p)
    (two : ∀ n, i = .call (.declaration n) → p = [.ret] → (n == f.name) = false)
    (four : ∀ n x y, i = .call (.declaration n) →
      p = [.localSet x, .localGet y, .ret] →
      (n == f.name && sameFVar x y && f.results.size == 1) = false) : Quiet f (i :: p) := by
  unfold Quiet containsDirectSelfTailCall
  split
  · next eq => cases eq; exact two _ rfl rfl
  · next eq => cases eq; exact four _ _ _ rfl rfl
  · next eq => cases eq; rw [a, b]; rfl
  · rfl

private theorem renCode_eq_nil {ρ : Name → Name} {p : List Instruction}
    (h : renCode ρ p = []) : p = [] := by
  cases p with
  | nil => rfl
  | cons _ _ => rw [renCode_cons] at h; cases h

private theorem renCode_eq_ret {ρ : Name → Name} {p : List Instruction}
    (h : renCode ρ p = [.ret]) : p = [.ret] := by
  cases p with
  | nil => rw [renCode_nil] at h; cases h
  | cons i r =>
      rw [renCode_cons] at h
      have ⟨h1, h2⟩ := List.cons.inj h
      cases renCode_eq_nil h2
      cases i <;> first | rfl | cases h1

private theorem renCode_eq_set_get_ret {ρ : Name → Name} {p : List Instruction} {x y : FVarId}
    (h : renCode ρ p = [.localSet x, .localGet y, .ret]) :
    ∃ x' y', p = [.localSet x', .localGet y', .ret] ∧
      binaryLocalName x' = x ∧ binaryLocalName y' = y := by
  cases p with
  | nil => rw [renCode_nil] at h; cases h
  | cons i1 r1 =>
      rw [renCode_cons] at h
      have ⟨h1, hr1⟩ := List.cons.inj h
      cases i1 <;> try cases h1
      rename_i x'
      cases r1 with
      | nil => rw [renCode_nil] at hr1; cases hr1
      | cons i2 r2 =>
          rw [renCode_cons] at hr1
          have ⟨h2, hr2⟩ := List.cons.inj hr1
          cases i2 <;> try cases h2
          rename_i y'
          cases renCode_eq_ret hr2
          exact ⟨x', y', rfl, rfl, rfl⟩

private theorem renCall {ρ : Name → Name} {i : Instruction} {n : Name}
    (h : renInstr ρ i = .call (.declaration n)) :
    ∃ k, i = .call (.declaration k) ∧ ρ k = n := by
  cases i with
  | call t =>
      cases t with
      | runtime op => simp [renInstr, renTarget] at h
      | declaration decl =>
          simp [renInstr, renTarget] at h ⊢
          exact h
  | _ => cases h

private def Reflects (ρ : Name → Name) (f : Function) (p : List Instruction) : Prop :=
  ∀ n, .declaration n ∈ callees p → ρ n = ρ f.name → n = f.name

private theorem Reflects.eq {ρ : Name → Name} {f : Function} {n : Name}
    (h : Reflects ρ f [.call (.declaration n)]) :
    (ρ n == (renFun ρ f).name) = (n == f.name) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨h n (by simp [callees]), congrArg ρ⟩

mutual
private theorem renQuiet {ρ : Name → Name} {f : Function} {p : List Instruction}
    (names : Reflects ρ f p) (quiet : Quiet f p) :
    Quiet (renFun ρ f) (renCode ρ p) := by
  cases p with
  | nil => rw [renCode_nil]; rfl
  | cons i p =>
      have one : Reflects ρ f [i] := fun n atI => names n
        (by rw [callees_cons]; exact List.mem_append_left _ atI)
      have rest : Reflects ρ f p := fun n atP => names n
        (by rw [callees_cons]; exact List.mem_append_right _ atP)
      obtain ⟨a, b⟩ := parts quiet
      rw [renCode_cons]
      refine quietCons (renQuietOne one a)
        (renQuiet rest b) ?_ ?_
      · intro n call eq
        obtain ⟨k, rfl, rfl⟩ := renCall call
        cases renCode_eq_ret eq
        rw [one.eq]
        unfold Quiet at quiet
        rw [containsDirectSelfTailCall] at quiet
        exact quiet
      · intro n x y call eq
        obtain ⟨k, rfl, rfl⟩ := renCall call
        obtain ⟨x', y', rfl, rfl, rfl⟩ := renCode_eq_set_get_ret eq
        have hSame : sameFVar (binaryLocalName x') (binaryLocalName y') = sameFVar x' y' := by
          rw [Bool.eq_iff_iff]; simp only [sameFVar, beq_iff_eq]
          exact ⟨fun h => congrArg FVarId.name (binaryLocalName_inj
                   (by cases hEq : binaryLocalName x'; cases hEq2 : binaryLocalName y'
                       rw [hEq, hEq2] at h; simp at h; subst h; rfl)),
                 fun h => by cases x'; cases y'; simp at h; subst h; rfl⟩
        rw [one.eq, hSame]
        unfold Quiet at quiet
        rw [containsDirectSelfTailCall] at quiet
        exact quiet
termination_by sizeOf p

private theorem renQuietOne {ρ : Name → Name} {f : Function} {i : Instruction}
    (names : Reflects ρ f [i])
    (quiet : instructionContainsDirectSelfTailCall f i = false) :
    instructionContainsDirectSelfTailCall (renFun ρ f) (renInstr ρ i) = false := by
  cases i with
  | block _ b | loop _ b =>
      simp only [renInstr, instructionContainsDirectSelfTailCall] at quiet ⊢
      exact renQuiet (by simpa [Reflects, callees] using names) quiet
  | ifElse a b =>
      simp only [renInstr, instructionContainsDirectSelfTailCall, Bool.or_eq_false_iff]
        at quiet ⊢
      simp only [Reflects, callees, List.append_nil] at names
      exact ⟨renQuiet (fun n mem => names n (List.mem_append_left _ mem)) quiet.1,
        renQuiet (fun n mem => names n (List.mem_append_right _ mem)) quiet.2⟩
  | _ => rfl
termination_by sizeOf i
end

/-- External declaration names must not collide with the prepared names of
user functions. Under this explicit condition, binary-name preparation
preserves the compiler's tail-stability guarantee for mixed imports. -/
theorem prepared_stable_for
    {prog : Fir.LeanIR.ImpureProgram} {m : Fir.Wasm.Module} {Ext : Name → Prop}
    {f : Function}
    (ok : lowerWithTailCalls prog = .ok m)
    (imports : ∀ i ∈ m.imports, ∀ n, i.key = .external n → Ext n)
    (fresh : ∀ decl, Ext decl → ∀ g ∈ m.functions,
      decl ≠ BinaryNames.reference m g.name)
    (mem : f ∈ (BinaryNames.prepare m).functions) :
    FirTalos.Linker.TailStable f := by
  have reflects {g : Function} (valid : validateModule m = .ok ())
      (atG : g ∈ m.functions) : Reflects (BinaryNames.reference m) g g.body := by
    have functionOk := Fir.Wasm.validateFunction_ok_of_validateModule m g valid
      (by simpa using atG)
    obtain ⟨_, _, _, checked, _⟩ := Fir.Wasm.validateFunction_facts functionOk
    intro n called eq
    obtain ⟨_, sig⟩ := FirTalos.Renaming.checked_calls checked _ called
    obtain ⟨k, index⟩ := FirTalos.Renaming.resolved_of_signature
      ((FirTalos.Renaming.checkIndex_signature m (.declaration n)).symm.trans sig)
    cases found : findImportTarget? m (.declaration n) with
    | some i =>
        have sameIndex : i = k := by
          have h := index
          simpa [callIndex?, found] using h
        subst k
        have found' : m.imports.findIdx? (fun sourceImport =>
            sourceImport.declaration? == some n) = some i := by
          simpa [findImportTarget?] using found
        obtain ⟨lt, predicate, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found'
        have atImport : m.imports[i]? = some m.imports[i] :=
          Array.getElem?_eq_getElem lt
        have externalKey : m.imports[i].key = .external n := by
          cases key : m.imports[i].key with
          | runtime op => simp [Fir.Wasm.Import.declaration?, key] at predicate
          | external decl =>
              have same : decl = n := by
                simpa [Fir.Wasm.Import.declaration?, key] using predicate
              subst decl
              rfl
        have external := imports m.imports[i] (Array.mem_of_getElem? atImport) n externalKey
        have externalMem : n ∈ FirTalos.Renaming.externals m := by
          unfold FirTalos.Renaming.externals
          apply List.mem_filterMap.mpr
          exact ⟨m.imports[i],
            Array.mem_toList_iff.mpr (Array.mem_of_getElem? atImport), by
              simp [Fir.Wasm.Import.declaration?, externalKey]⟩
        rw [FirTalos.Renaming.reference_external valid n externalMem] at eq
        exact (fresh n external g atG eq).elim
    | none =>
        have ge : m.imports.size ≤ k := by
          change (findImportTarget? m (.declaration n) <|> findFunctionTarget? m n) =
            some k at index
          rw [found] at index
          change (m.functions.findIdx? (·.name == n)).map (m.imports.size + ·) =
            some k at index
          obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp index
          omega
        obtain ⟨i, _, name, _⟩ := FirTalos.Linker.defined_target index ge
        have src : g.name ∈ FirTalos.Renaming.defined m :=
          List.mem_map.mpr ⟨g, by simpa using atG, rfl⟩
        have dst : n ∈ FirTalos.Renaming.defined m :=
          List.mem_map.mpr ⟨m.functions[i], by simp,
            (CallTarget.declaration.inj name).symm⟩
        rw [FirTalos.Renaming.reference_defined src,
          FirTalos.Renaming.reference_defined dst] at eq
        exact FirTalos.Renaming.binaryName_injective eq
  rw [FirTalos.Renaming.prepare_eq, FirTalos.Renaming.renMod_eq] at mem
  obtain ⟨g, atG, rfl⟩ := Array.mem_map.mp mem
  exact renQuiet (reflects (Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success ok)
    atG) (FirTalos.Linker.Stability.lowered_stable ok atG)

/-- Preserve the mixed-import API while using the external-only condition
needed by the name-collision proof. -/
theorem prepared_stable
    {prog : Fir.LeanIR.ImpureProgram} {m : Fir.Wasm.Module} {Ext : Name → Prop}
    {f : Function}
    (ok : lowerWithTailCalls prog = .ok m)
    (imports : ExternalImports Ext m)
    (fresh : ∀ decl, Ext decl → ∀ g ∈ m.functions,
      decl ≠ BinaryNames.reference m g.name)
    (mem : f ∈ (BinaryNames.prepare m).functions) :
    FirTalos.Linker.TailStable f := by
  have externalImports : ∀ i ∈ m.imports, ∀ n, i.key = .external n → Ext n := by
    intro i atI n key
    rcases imports i atI with ⟨op, keyOp, _⟩ | ⟨decl, keyDecl, ext⟩
    · have impossible : Fir.Wasm.Import.declaration? i = some n := by
        simp [Fir.Wasm.Import.declaration?, key]
      simp [Fir.Wasm.Import.declaration?, keyOp] at impossible
    · have same : decl = n := by
        have keys : Fir.Wasm.ImportKey.external decl = Fir.Wasm.ImportKey.external n :=
          keyDecl.symm.trans key
        injection keys
      subst decl
      exact ext
  exact prepared_stable_for ok externalImports fresh mem

end ExternalStability

theorem installPanic_of_externalImports {Ext : Name → Prop} {m : Fir.Wasm.Module}
    (imports : ExternalImports Ext m)
    (noPanic : ¬ Ext ResidentPanicReport.panicFunction.name) :
    installPanic m = .ok m := by
  have noPanicImport :
      m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) = none := by
    rw [Array.find?_eq_none]
    intro i mem
    rcases imports i mem with ⟨op, key, _⟩ | ⟨decl, key, ext⟩
    · simp [Fir.Wasm.Import.declaration?, key]
    · have declNe : decl ≠ ResidentPanicReport.panicFunction.name := by
        intro h
        subst decl
        exact noPanic ext
      simp [Fir.Wasm.Import.declaration?, key, declNe]
  simp [installPanic, noPanicImport, pure, Except.pure]

/-- Installation preserves the user-facing source layout when every import
is either a core runtime operation or a non-panic external primitive. -/
theorem installed_of_externalImports {Ext : Name → Prop}
    {m p : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {config : ResidentPanicReport.Config}
    (imports : ExternalImports Ext m)
    (noPanic : ¬ Ext ResidentPanicReport.panicFunction.name)
    (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    p.initializers = m.initializers ∧
    (∀ f ∈ m.functions, f ∈ p.functions) ∧
    p.imports = m.imports := by
  have same := installPanic_of_externalImports imports noPanic
  unfold ResidentPanicReport.installFunctions at ok
  rw [same] at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := FirTalos.Binary.CompiledAbi.output_same (by assumption)
  cases ‹(Except.ok m : Except ResidentPanicReport.Error _) = .ok _›
  exact ⟨rfl, fun f mem => Array.mem_append_left _ mem, rfl⟩

/-- Produce the linked layout for mixed core runtime and designated external
imports. Helper shape/placement is an explicit input. The front conditions
state exactly the guarantees used here: panic installation is inert, each
prepared user function is tail-stable, and checked-decrement specialization
does not change its refined copy. -/
theorem layout_of_external_shape
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {Ext : Name → Prop}
    {d : ResidentPanicReport.Descriptor} {pMod s : Fir.Wasm.Module}
    {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    (ok : compileBinaryArtifact p entries = .ok art)
    (empty : art.source.initializers = #[])
    (imports : ExternalImports Ext (BinaryNames.prepare art.source))
    (noPanic : ¬ Ext ResidentPanicReport.panicFunction.name)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (pMod, d))
    (front : FirTalos.Linker.Front (FirTalos.Linker.artifactFrontPolicy art entries) pMod s)
    (shape : ∀ f ∈ s.functions, FirTalos.Linker.Free f.name →
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) →
        ∃ g ∈ art.linked.functions, FirTalos.Linker.Placed c ρ f g))
    (stable : ∀ f ∈ (BinaryNames.prepare art.source).functions, FirTalos.Linker.TailStable f)
    (unchanged : ∀ f ∈ (BinaryNames.prepare art.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction
        (ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites (FirTalos.Linker.artifactFrontPolicy art entries).steps pMod) f) =
      ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites (FirTalos.Linker.artifactFrontPolicy art entries).steps pMod) f)
    (falls : ∀ t k, callIndex? (BinaryNames.prepare art.source) t = some k →
      k < (BinaryNames.prepare art.source).imports.size →
      FirTalos.Linker.Falls (c t) ∧ c t ≠ []) :
    FirTalos.Linker.Layout (BinaryNames.prepare art.source) art.linked c ρ := by
  have installed := installed_of_externalImports imports noPanic install
  obtain ⟨pInit, sub, _⟩ := installed
  obtain ⟨_, _, _, _, _, _, init, _⟩ := FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source
  have step (f : Function) (mem : f ∈ (BinaryNames.prepare art.source).functions) :
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) →
        ∃ g ∈ art.linked.functions, FirTalos.Linker.Placed c ρ f g) := by
    obtain ⟨g, atG, kept⟩ := FirTalos.Linker.Front.runtime_unchanged front (pInit.trans (init empty))
      (sub f mem) (stable f mem) (unchanged f mem)
    obtain ⟨stays, placed⟩ := shape g atG (by rw [kept.name]; exact FirTalos.Linker.prepared_free mem)
    rw [kept.name] at stays placed
    refine ⟨stays, fun found => ?_⟩
    obtain ⟨h, atH, placedH⟩ := placed found
    exact ⟨h, atH, placedH.afterKeep kept⟩
  exact ⟨fun f mem => (step f mem).2, fun f mem => (step f mem).1,
    fun _ mem => FirTalos.Linker.Stability.prepared_emitted (compileBinaryArtifact_source ok) mem,
    fun _ _ t _ => falls t,
    (CompilerImports.compileBinaryArtifact_success_has_closed_encoded_module _ _ _ ok).1⟩

end FirTalos.Linking

import Fir.Compiler.LinkCoverage.ExtImports

/-!
# Replacing a declaration import by a local provider

Both the reporting panic handler and the object-tag helper retain the
import name. Keep the signature at that name and extend the set of checked
calls. This preserves validation of the original functions, including
initializer calls and cache global accesses.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal

namespace Provider

abbrev externals (m : Fir.Wasm.Module) : Array Fir.Wasm.Import :=
  m.imports.filter (·.operation?.isNone)

structure Form (m : Fir.Wasm.Module) (xs : Array Fir.Wasm.Import) : Prop where
  imports : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ xs
  valid : ValidExtImps xs
  nodup : (m.functions.map (·.name)).toList.Nodup
  disjoint : ∀ d ∈ (xs.filterMap (·.declaration?)).toList, d ∉ (m.functions.map (·.name)).toList

variable {m n : Fir.Wasm.Module} {xs ys : Array Fir.Wasm.Import}

theorem Form.initial (v : validateModule m = .ok ())
    (ext : ∀ i ∈ (externals m).toList, i.moduleName ≠ "fir") : Form m (externals m) := by
  obtain ⟨eq,ok,h⟩ := imports_and_validExtImps_of_validate m v ext
  have shape := (moduleShapeFacts_iff m).mp (ecValidateModuleParts v).1
  exact ⟨eq, ok, firstDuplicateIndexed?_none_nodup _ shape.fnNamesNodup, fun d hd => (h d hd).1⟩

theorem Form.index (p : Form m xs) :
    (∀ op, m.checkIndex.callSignature? (.runtime op) =
      if op ∈ m.runtimeOperations.toList then some op.signature else none) ∧
    (∀ d, m.checkIndex.callSignature? (.declaration d) =
      match xs.find? (·.declaration? == some d) with
      | some i => some i.signature
      | none => (m.functions.find? (·.name == d)).map Function.signature) ∧
    (∀ t, m.checkIndex.callSignature? t = m.callSignature? t) :=
  checkIndex_eq_of_rt_and_ext _ _ p.imports p.valid.allOpNone p.valid.declsNodup p.nodup p.disjoint

theorem Form.local_sig (p : Form m xs) (f : Function) (hf : f ∈ m.functions.toList) :
    m.checkIndex.callSignature? (.declaration f.name) = some f.signature := by
  have none : xs.find? (·.declaration? == some f.name) = none := by
    rw [← Array.find?_toList, List.find?_eq_none]
    intro i hi he
    apply p.disjoint f.name
    · rw [Array.toList_filterMap]; exact List.mem_filterMap.mpr ⟨i,hi,beq_iff_eq.mp he⟩
    · rw [Array.toList_map]; exact List.mem_map.mpr ⟨f,hf,rfl⟩
  rw [p.index.2.1, none, ← Array.find?_toList]
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
  have nd := p.nodup
  rw [Array.toList_map] at nd
  rw [list_find?_of_map_nodup _ _ nd k hk]; rfl

theorem Form.import_sig (p : Form m xs) (i : Fir.Wasm.Import) (hi : i ∈ xs.toList)
    {d : Name} (he : i.declaration? = some d) :
    m.checkIndex.callSignature? (.declaration d) = some i.signature := by
  have single := imp_filter_single_of_valid m xs p.imports p.valid d i hi he
  rw [p.index.2.2, Module.callSignature?, ← Array.find?_toList]
  have first : m.imports.toList.find? (·.declaration? == some d) = some i := by
    have eq := congrArg Array.toList single
    rw [Array.toList_filter] at eq
    rw [← List.head?_filter, eq]; rfl
  rw [first]

/-- Every old name still has its original signature. Old functions may
move to new indices. Runtime operations may be added by a provider. -/
structure Extension (m n : Fir.Wasm.Module) (xs ys : Array Fir.Wasm.Import) : Prop where
  src : Form m xs
  dst : Form n ys
  valid : validateModule m = .ok ()
  retain : ∀ f ∈ m.functions.toList, f ∈ n.functions.toList
  resolve : ∀ i ∈ xs.toList, ∀ d, i.declaration? = some d →
    i ∈ ys.toList ∨ ∃ f ∈ n.functions.toList, f.name = d ∧ f.signature = i.signature
  ops : ∀ op ∈ m.runtimeOperations.toList, op ∈ n.runtimeOperations.toList
  init : n.initializers = m.initializers
  globals : n.globals = m.globals
  memory : n.memory = some ResidentRuntime.residentMemory

theorem Extension.calls (h : Extension m n xs ys) (t : CallTarget) (sig : Signature)
    (q : m.checkIndex.callSignature? t = some sig) :
    n.checkIndex.callSignature? t = some sig := by
  cases t with
  | runtime op =>
    rw [h.src.index.1] at q
    split at q
    · rename_i ho
      rw [h.dst.index.1, ite_eq_left (h.ops op ho)]
      exact q
    · cases q
  | declaration d =>
    rw [h.src.index.2.1] at q
    cases found : xs.find? (·.declaration? == some d) with
    | some i =>
      rw [found] at q
      rw [← Array.find?_toList] at found
      have hi := List.mem_of_find?_eq_some found
      have he := beq_iff_eq.mp (List.find?_some
        (p := fun j : Fir.Wasm.Import => j.declaration? == some d) found)
      rcases h.resolve i hi d he with same | ⟨f,hf,name,sg⟩
      · exact (h.dst.import_sig i same he).trans q
      · rw [← name, h.dst.local_sig f hf, sg]; exact q
    | none =>
      rw [found] at q
      dsimp only at q
      cases eq : m.functions.find? (·.name == d) with
      | none => rw [eq] at q; cases q
      | some f =>
        rw [eq] at q
        rw [← Array.find?_toList] at eq
        have hf := h.retain _ (List.mem_of_find?_eq_some eq)
        have name := beq_iff_eq.mp (List.find?_some (p := fun g : Function => g.name == d) eq)
        rw [← name, h.dst.local_sig f hf]; exact q

theorem Extension.cache (h : Extension m n xs ys) : n.cacheGlobalKinds = m.cacheGlobalKinds := by
  have agree : ∀ i ∈ m.initializers.toList,
      n.callSignature? (.declaration i) = m.callSignature? (.declaration i) := by
    intro i hi
    have shape := (moduleShapeFacts_iff _).mp (ecValidateModuleParts h.valid).1
    obtain ⟨sg, ok, _⟩ := shape.initializersValid i hi
    rw [← h.dst.index.2.2, ← h.src.index.2.2, h.calls _ _ ok, ok]
  unfold Module.cacheGlobalKinds
  rw [h.init, ← Array.foldl_toList, ← Array.foldl_toList]
  have go : ∀ (ls : List Name) (acc : Array AbiKind),
      (∀ i ∈ ls, n.callSignature? (.declaration i) = m.callSignature? (.declaration i)) →
      ls.foldl (fun kinds name =>
        match n.callSignature? (.declaration name) with
        | some sg => match sg.results[0]? with
          | some k => (kinds.push .uint32).push k
          | none => kinds
        | none => kinds) acc =
      ls.foldl (fun kinds name =>
        match m.callSignature? (.declaration name) with
        | some sg => match sg.results[0]? with
          | some k => (kinds.push .uint32).push k
          | none => kinds
        | none => kinds) acc := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons a tl ih =>
      intro acc eq
      simp only [List.foldl_cons, eq a List.mem_cons_self]
      exact ih _ (fun i hi => eq i (List.mem_cons_of_mem _ hi))
  exact go _ _ agree


theorem Extension.valid_function (h : Extension m n xs ys)
    (fn : Function) (hf : fn ∈ m.functions.toList) :
    validateFunctionWithIndex n.checkIndex n fn = .ok () := by
  have v := (ecValidateModuleParts h.valid).2.2 fn (Array.mem_toList_iff.mp hf)
  unfold validateFunction at v
  unfold validateFunctionWithIndex at v ⊢
  dsimp only at v ⊢
  cases hd : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) with
  | some _ => rw [hd] at v; simp [Bind.bind, Except.bind] at v
  | none =>
    rw [hd] at v
    dsimp only at v ⊢
    cases hl : firstDuplicateIndexed? (collectLabels fn.body).toArray with
    | some _ => rw [hl] at v; simp [Bind.bind, Except.bind] at v
    | none =>
      rw [hl] at v
      dsimp only at v ⊢
      simp only [Bind.bind, Except.bind] at v ⊢
      cases c : checkInstructions (validationContext m.checkIndex m fn) (some []) fn.body with
      | error _ => rw [c] at v; simp at v
      | ok flow =>
        rw [c] at v
        have out : checkInstructions (validationContext n.checkIndex n fn) (some []) fn.body = .ok flow :=
          checkInstructions_mono (ctx1 := validationContext m.checkIndex m fn)
            (ctx2 := validationContext n.checkIndex n fn)
            rfl ⟨rfl,rfl⟩ rfl (fun _ => by simp [validationContext, h.memory])
            (fun i k hk => by
              simpa [validationContext, CheckContext.globalKinds, Module.checkIndex, Module.globalKinds,
                h.cache, h.globals] using hk)
            (fun t s ht => h.calls t s ht) c
        rw [out]; exact v

/-- The extra runtime operations must have a checked ABI and cannot add
a new closure table entry. The two report operations are ordinary RC calls. -/
def Ordinary (op : RuntimeOp) : Prop :=
  op.abiWellFormed = true ∧ op.isClosure = false ∧ op.closureTarget? = none ∧ op.closureDescriptor? = none

theorem Extension.valid_module (h : Extension m n xs ys)
    (cd : n.closureDispatch = m.closureDispatch) (desc : n.closureDescriptors = m.closureDescriptors)
    (ops : ∀ op ∈ n.runtimeOperations.toList, op ∈ m.runtimeOperations.toList ∨ Ordinary op)
    (nd : n.runtimeOperations.toList.Nodup)
    (cover : runtimeOperationsValid n n.checkIndex.callSignature? n.runtimeOperations
      (collectRuntimeOps n.functions) = true)
    (exports : n.exports.toList.Nodup)
    (exported : ∀ e ∈ n.exports.toList, e ∈ (n.functions.map (·.name)).toList)
    (free : ∀ e ∈ n.exports.toList, e.toString ≠ "memory")
    (data : ∀ seg ∈ n.dataSegments.toList,
      seg.offset.toNat + seg.bytes.size ≤ ResidentRuntime.residentMemory.pagesMin.toNat * 65536)
    (added : ∀ f ∈ n.functions.toList, f ∈ m.functions.toList ∨
      validateFunctionWithIndex n.checkIndex n f = .ok ()) : validateModule n = .ok () := by
  have fm := (moduleShapeFacts_iff _).mp (ecValidateModuleParts h.valid).1
  obtain ⟨keys, names, decls⟩ := ImportFacts.unique n ys h.dst.imports h.dst.valid nd h.dst.nodup h.dst.disjoint
  have fn : ModuleShapeFacts n := {
    fnNamesNodup := firstDuplicateIndexed?_none_of_nodup_poly _ h.dst.nodup
    closureDispatchNodup := by rw [cd]; exact fm.closureDispatchNodup
    closureDescriptorsNodup := by rw [desc]; exact fm.closureDescriptorsNodup
    rtOpsClosures := by
      intro op hop
      rw [cd, desc]
      rcases ops op hop with old | ⟨_,_,a,b⟩
      · exact fm.rtOpsClosures op old
      · simp [a,b]
    rtOpsCover := cover
    rtOpsValid := by
      rw [validateOperations_iff]
      intro op hop
      rcases ops op hop with old | ⟨a,b,_⟩
      · exact (validateOperations_iff _ _).mp fm.rtOpsValid op old
      · exact ⟨a,b⟩
    importPrefixValid := by
      rw [h.dst.imports]
      exact validateImportPrefix_of_rt_append_ext _ _ h.dst.valid
    importKeysNodup := firstDuplicateIndexed?_none_of_nodup_poly _ keys
    importNamesNodup := firstDuplicateIndexed?_none_of_nodup_poly _ names
    declNamesNodup := firstDuplicateIndexed?_none_of_nodup_poly _ decls
    exportsNodup := firstDuplicateIndexed?_none_of_nodup_poly _ exports
    exportsInFns := exported
    noDataWithoutMem := by simp [h.memory]
    memValid := by
      intro mem eq
      rw [h.memory] at eq
      cases eq
      refine And.intro (by decide +kernel) ?_
      refine And.intro (fun x e => by cases e) ?_
      refine And.intro ?_ data
      intro en he
      cases he
      rw [← Array.any_toList, List.any_eq_false]
      intro e he eq
      exact free e he (beq_iff_eq.mp eq)
    initializersNodup := by rw [h.init]; exact fm.initializersNodup
    initializersValid := by
      rw [h.init]
      intro i hi
      obtain ⟨sg, ok, s⟩ := fm.initializersValid i hi
      exact ⟨sg, h.calls _ _ ok, s⟩
    globalsValid := by rw [h.globals]; exact fm.globalsValid }
  have lazyOK : n.lazyCacheInitializersValid = true := by
    have old := lazyCacheInitializersValid_of_validateModule h.valid
    simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at old ⊢
    refine ⟨by rw [h.init]; exact old.1, Array.all_eq_true'.mpr ?_⟩
    intro i hi
    obtain ⟨sg, ok, params, results⟩ := fn.initializersValid i (Array.mem_toList_iff.mpr hi)
    rw [h.dst.index.2.2] at ok
    rw [ok]
    simp [params,results]
  unfold validateModule; dsimp only
  have hz : validateLazyCacheInitializers n = .ok () := by
    unfold validateLazyCacheInitializers; rw [lazyOK]; rfl
  rw [(moduleShapeFacts_iff n).mpr fn, hz]
  simp only [Bind.bind, Except.bind]
  apply ImportFacts.functions_forM
  intro f hf
  exact (added f hf).elim (h.valid_function f) id


def removeImport (xs : Array Fir.Wasm.Import) (d : Name) : Array Fir.Wasm.Import :=
  xs.filter (·.declaration? != some d)

theorem Form.external_eq (p : Form m xs) : externals m = xs := by
  apply Array.ext'
  rw [externals, p.imports, Array.toList_filter, Array.toList_append, List.filter_append]
  have no : (m.runtimeOperations.mapIdx runtimeImport).toList.filter (·.operation?.isNone) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hi
    simp [runtimeImport, Import.operation?]
  rw [no, List.nil_append, List.filter_eq_self]
  intro i hi
  rw [p.valid.allOpNone i hi]; rfl

theorem Form.exclude (p : Form m xs) {i : Fir.Wasm.Import} (hi : i ∈ xs.toList)
    {d : Name} (he : i.declaration? = some d) : d ∉ (m.functions.map (·.name)).toList := by
  apply p.disjoint d
  rw [Array.toList_filterMap]
  exact List.mem_filterMap.mpr ⟨i,hi,he⟩

/-- Turn an imported name into a function. The caller establishes the
specific order of functions and which runtime operations are present.
The list of additional writers is empty for the object-tag provider. -/
theorem Form.promote (p : Form m xs) (v : validateModule m = .ok ())
    (i : Fir.Wasm.Import) (hi : i ∈ xs.toList) (f : Function)
    (name : i.declaration? = some f.name) (sig : f.signature = i.signature)
    (writers : Array Function)
    (fresh : ∀ w ∈ writers.toList, w.name ∉ (m.functions.map (·.name)).toList ∧
      w.name ∉ (xs.filterMap (·.declaration?)).toList)
    (nd : (writers.map (·.name)).toList.Nodup)
    (fns : n.functions.toList.Perm (m.functions.toList ++ f :: writers.toList))
    (imps : n.imports = n.runtimeOperations.mapIdx runtimeImport ++ removeImport xs f.name)
    (ops : ∀ op ∈ m.runtimeOperations.toList, op ∈ n.runtimeOperations.toList)
    (init : n.initializers = m.initializers) (glob : n.globals = m.globals)
    (mem : n.memory = some ResidentRuntime.residentMemory) :
    Extension m n xs (removeImport xs f.name) := by
  have installed : f.name ∈ (xs.filterMap (·.declaration?)).toList := by
    rw [Array.toList_filterMap]; exact List.mem_filterMap.mpr ⟨i,hi,name⟩
  have names : (n.functions.map (·.name)).toList.Perm
      ((m.functions.map (·.name)).toList ++ f.name :: (writers.map (·.name)).toList) := by
    simpa only [Array.toList_map, List.map_append, List.map_cons] using fns.map Function.name
  have old := p.nodup
  have new : (n.functions.map (·.name)).toList.Nodup := by
    rw [names.nodup_iff, List.nodup_append, List.nodup_cons]
    refine ⟨old, ⟨?_,nd⟩, ?_⟩
    · rw [Array.toList_map]
      rintro h
      obtain ⟨w, hw, eq⟩ := List.mem_map.mp h
      exact (fresh w hw).2 (eq.symm ▸ installed)
    · intro a ha b hb eq
      subst a
      rcases List.mem_cons.mp hb with rfl | hb
      · exact p.disjoint _ installed ha
      · rw [Array.toList_map] at hb
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
        exact (fresh w hw).1 ha
  have disjoint : ∀ d ∈ ((removeImport xs f.name).filterMap (·.declaration?)).toList,
      d ∉ (n.functions.map (·.name)).toList := by
    intro d hd h
    rw [Array.toList_filterMap, removeImport, Array.toList_filter] at hd
    obtain ⟨j,hj,he⟩ := List.mem_filterMap.mp hd
    rw [List.mem_filter, bne_iff_ne] at hj
    rcases List.mem_append.mp (names.mem_iff.mp h) with h | h
    · exact p.exclude hj.1 he h
    · rcases List.mem_cons.mp h with rfl | h
      · exact hj.2 he
      rw [Array.toList_map] at h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      apply (fresh w hw).2
      rw [Array.toList_filterMap]
      exact List.mem_filterMap.mpr ⟨j,hj.1,he⟩
  refine ⟨p, ⟨imps,p.valid.filter_subset _,new,disjoint⟩, v, ?_, ?_, ops, init, glob, mem⟩
  · intro g hg
    exact fns.mem_iff.mpr (List.mem_append_left _ hg)
  · intro j hj d he
    by_cases eq : d = f.name
    · subst d
      have same := Option.some.inj ((p.import_sig i hi name).symm.trans (p.import_sig j hj he))
      exact .inr ⟨f, fns.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self), rfl, sig.trans same⟩
    · left
      simp [removeImport, he, hj, eq]

end Provider
end Fir.Compiler.LinkCoverageGeneral

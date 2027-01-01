import Fir.Compiler.LinkCoverage.CoreTable

/-!
# Table boundary examples with an identity entry

The declarations after the entry are still checked, lowered and included
in the raw operation table. The entry invokes none of them.
-/

namespace Fir.Compiler.LinkCoverageGeneral.TableLimit
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

def unary (name : Name) (body : LCNF.Code .impure) : LCNF.Decl .impure := {
  name
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.object, borrow := false }]
  value := .code body
  inlineAttr? := none }

def entry := unary `main (.return ⟨`u⟩)


def withEntry (ds : List (LCNF.Decl .impure)) : ImpureProgram :=
  {decls := (entry :: ds).toArray}

def sourceWithEntry (ds : List (LCNF.Decl .impure)) := Spec.Module.ofProgram (withEntry ds)

private theorem findEntry (ds : List (LCNF.Decl .impure)) : (withEntry ds).findDecl? `main = some entry := by
  unfold Program.findDecl?
  rw [← Array.find?_toList, withEntry, List.toList_toArray, List.find?_cons]
  rfl

private theorem entryHygienic : ImpureHygiene.declHygienic entry = true := by
  simp [ImpureHygiene.declHygienic, entry, unary, ImpureHygiene.paramIds,
    ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go,
    ImpureHygiene.codeScoped] <;> decide +kernel


structure Ready (ds : List (LCNF.Decl .impure)) (d : LCNF.Decl .impure) : Prop where
  typed : (Spec.Check.declaration .bits32 .leanC (withEntry ds) d).isOk = true
  valid : (sourceWithEntry ds).validDecl d = true
  supported : supportedDecl (withEntry ds) d = true
  body : ∃ c, d.value = .code c ∧ closureFlowSafeCode (withEntry ds) [] c = true ∧
    reuseCapacitySafeCode [] c = true

private theorem readyEntry (ds : List (LCNF.Decl .impure)) : Ready ds entry := by
  constructor
  · change (Spec.Check.code {
      arch := .bits32, limits := .leanC, program := withEntry ds,
      result := .object, vars := [(⟨`u⟩, .object)] } (.return ⟨`u⟩)).isOk = true
    rw [Spec.Check.code]
    rfl'
  · simp only [Spec.Module.validDecl, sourceWithEntry, Spec.Module.ofProgram,
      show entry.name = `main from rfl, findEntry ds]
    rfl'
  · have hh := entryHygienic
    have pars : addSupportedDeclarationParams? (withEntry ds) entry = some [(⟨`u⟩, .object)] := by rfl'
    simp only [supportedDecl, hh, pars, Bool.true_and, Bool.and_eq_true]
    refine ⟨by decide +kernel, ?_⟩
    simp only [entry, unary, supportedCode]
    rfl'
  · refine ⟨_, rfl, ?_, ?_⟩ <;> simp [reuseCapacitySafeCode]

private theorem reaches (ds : List (LCNF.Decl .impure)) :
    Spec.RC.closureNames (sourceWithEntry ds) false [`main] = (false,[`main]) := by
  have lookup : (sourceWithEntry ds).program.findDecl? `main = some entry := findEntry ds
  have uses : Spec.RC.bodyUses (sourceWithEntry ds) `main = [] := by
    simp only [Spec.RC.bodyUses, lookup, entry, unary]
    rfl'
  simp [Spec.RC.closureNames, Spec.RC.reachClosures, uses, Spec.RC.applies]

private theorem certified (ds : List (LCNF.Decl .impure)) :
    (Spec.RC.certifyClosures false .bits32 (sourceWithEntry ds) `main).isOk = true := by
  have lookup : (sourceWithEntry ds).program.findDecl? `main = some entry := findEntry ds
  have get (why : String) : Spec.RC.get ((sourceWithEntry ds).program.findDecl? `main) why =
      .ok ⟨entry, lookup⟩ := by
    revert lookup
    generalize (sourceWithEntry ds).program.findDecl? `main = result
    rintro rfl
    rfl
  have one : (Spec.RC.checkDeclClosures false false .bits32 (sourceWithEntry ds) [`main] `main).isOk =
      true := by
    unfold Spec.RC.checkDeclClosures
    rw [get]
    rfl'
  unfold Spec.RC.certifyClosures
  rw [get, reaches ds]
  dsimp only
  have split : Spec.RC.splitLending false (sourceWithEntry ds) [`main] = ([`main], []) := by rfl'
  rw [split]
  dsimp only
  cases h : Spec.RC.checkDeclClosures false false .bits32 (sourceWithEntry ds) [`main] `main with
  | ok _ => rw [Spec.RC.checkAllClosures, h]; rfl'
  | error _ => simp [h, Except.isOk, Except.toBool] at one


theorem admission {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi))
    {ds : List (LCNF.Decl .impure)} (unique : (withEntry ds).NamesUnique)
    (tail : ∀ d ∈ ds, Ready ds d) :
    Accepted (sourceWithEntry ds) `main ∧ (binaryBackend lookup).Supported (withEntry ds) #[`main] := by
  have good : ∀ d ∈ (withEntry ds).decls, Ready ds d := by
    intro d hd
    rcases List.mem_cons.mp (List.mem_toArray.mp hd) with rfl | rest
    · exact readyEntry ds
    · exact tail _ rest
  have typ : Spec.checkTypedImpureProgram .bits32 .leanC (withEntry ds) = true := by
    simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true, Array.all_eq_true']
    exact ⟨⟨decide_eq_true unique, fun d hd =>
      supportedDecl_declHygienic (good d hd).supported⟩, fun d hd => (good d hd).typed⟩
  have checked : Spec.checkModule .bits32 (sourceWithEntry ds) = true := by
    simp only [Spec.checkModule, show (sourceWithEntry ds).program = withEntry ds from rfl, typ,
      show (sourceWithEntry ds).initOrder = [] from rfl, List.nodup_nil, decide_true, List.all_nil,
      Bool.and_true, Bool.true_and, Array.all_eq_true']
    exact fun d hd => (good d hd).valid
  have acc : Accepted (sourceWithEntry ds) `main := by
    refine ⟨?_, ?_⟩
    · have h : Spec.checkTier1Closures .bits32 (sourceWithEntry ds) `main = .ok () := by
        unfold Spec.checkTier1Closures
        cases Spec.checkTier1Ownership .bits32 (sourceWithEntry ds) `main with
        | ok _ => rfl
        | error _ =>
            simp only [checked, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases h : Spec.RC.certifyClosures false .bits32 (sourceWithEntry ds) `main with
            | ok _ => rfl
            | error _ =>
                have c := certified ds
                simp [h, Except.isOk, Except.toBool] at c
      simp only [Spec.checkTier1Wide, h]
    · have found : (sourceWithEntry ds).program.findDecl? `main = some entry := findEntry ds
      simp only [Unrefined.unrefined, Unrefined.entered, reaches, List.all_cons, found,
        Option.all_some, List.all_nil, Bool.and_true]
      rfl'
  have sup : WasmSupported (withEntry ds) := by
    simp only [WasmSupported, supportedProgram, Bool.and_eq_true, closureFlowSafeProgram,
      reuseCapacitySafeProgram, Array.all_eq_true']
    refine ⟨⟨fun d hd => (good d hd).supported, ?_⟩, ?_⟩
    · intro d hd
      obtain ⟨c, eq, flow, _⟩ := (good d hd).body
      rw [eq]; exact flow
    · intro d hd
      obtain ⟨c, eq, _, reuse⟩ := (good d hd).body
      rw [eq]; exact reuse
  refine ⟨acc, ⟨validated_of_supported sup, by decide +kernel, ?_⟩, ?_⟩
  · intro e he
    simp only [List.mem_toArray, List.mem_singleton] at he
    subst e
    exact ⟨entry, by simp [withEntry], rfl, _, rfl⟩
  · intro d hd a hv
    obtain ⟨c, eq, _⟩ := (good d hd).body
    rw [eq] at hv
    cases hv

def mainFn : Function :=
  { name := `main, params := #[(⟨`u⟩, .object)], results := #[.object], locals := #[],
    body := [.localGet ⟨`u⟩, .ret] }

private theorem declaredEntry (ds : List (LCNF.Decl .impure)) (cache : Array Name) :
    lowerDeclWithClosureCandidates (withEntry ds) cache none entry = .ok (some mainFn) := by
  have hp : addDeclarationParams (withEntry ds) entry = .ok [(⟨`u⟩,.object)] := by rfl'
  have c : compileCode (Fir.Wasm.Context.mk (withEntry ds) [(⟨`u⟩,.object)] [] cache none)
      (.return ⟨`u⟩) = .ok mainFn.body := compileCode_return (kind := .object) rfl
  have hc : collectLocals [] (.return ⟨`u⟩) = .ok [] := by
    simp only [collectLocals, collectLocalKindInsertions]
    rfl'
  have hr : refineNamedCallLocalKinds (withEntry ds) [] (.return ⟨`u⟩) = .ok [] := by
    simp only [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates]
    rfl'
  have ht : effectiveDeclarationResultKind? entry = some .object := rfl
  unfold lowerDeclWithClosureCandidates
  rw [show entry.value = .code (.return ⟨`u⟩) from rfl, hp]
  simp only [hc, hr, ht, Bind.bind, Except.bind, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, c]
  rfl'


theorem noCache_of_noCalls_nonempty {ds : List (LCNF.Decl .impure)}
    (noCalls : ∀ d ∈ ds, match d.value with
      | .code c => ∀ acc, collectCachedCallsCode acc c = acc
      | .extern _ => True)
    (nonempty : ∀ d ∈ ds, d.params.isEmpty = false) :
    cachedDeclarationNames (withEntry ds) = #[] := by
  have hCalled : (withEntry ds).decls.foldl (init := #[]) (fun names decl =>
      match decl.value with
      | .code code => collectCachedCallsCode names code
      | .extern _ => names) = #[] := by
    rw [show (withEntry ds).decls = (entry :: ds).toArray from rfl, ← Array.foldl_toList,
      List.toList_toArray, List.foldl_cons]
    have hEntry : collectCachedCallsCode #[] (.return ⟨`u⟩) = #[] := by
      simp [collectCachedCallsCode]
    change ds.foldl (fun names decl => match decl.value with | .code code => collectCachedCallsCode names code | .extern _ => names)
      (collectCachedCallsCode #[] (.return ⟨`u⟩)) = #[]
    rw [hEntry]
    have go : ∀ xs : List (LCNF.Decl .impure),
        (∀ d ∈ xs, match d.value with | .code c => ∀ acc, collectCachedCallsCode acc c = acc | .extern _ => True) →
        xs.foldl (fun names decl => match decl.value with | .code code => collectCachedCallsCode names code | .extern _ => names) #[] = #[] := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons d rest ih =>
        intro h
        have hd := h d List.mem_cons_self
        rw [List.foldl_cons]
        cases hv : d.value with
        | code c =>
          rw [hv] at hd
          simp only [hv, hd #[]]
          exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        | extern _ =>
          simp only [hv]
          exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact go ds noCalls
  unfold cachedDeclarationNames
  change (withEntry ds).decls.foldl (init := (withEntry ds).decls.foldl (init := #[]) (fun names decl =>
      match decl.value with
      | .code code => collectCachedCallsCode names code
      | .extern _ => names)) (fun names decl =>
      if isCachedConstantDecl decl then
        if names.contains decl.name then names else names.push decl.name
      else names) = #[]
  rw [hCalled, show (withEntry ds).decls = (entry :: ds).toArray from rfl, ← Array.foldl_toList,
    List.toList_toArray, List.foldl_cons]
  have hEntryNot : isCachedConstantDecl entry = false := rfl
  simp only [hEntryNot, Bool.false_eq_true, ↓reduceIte]
  have go2 : ∀ xs : List (LCNF.Decl .impure), (∀ d ∈ xs, d.params.isEmpty = false) →
      xs.foldl (fun names decl => if isCachedConstantDecl decl then if names.contains decl.name then names else names.push decl.name else names) #[] = #[] := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons d rest ih =>
      intro h
      rw [List.foldl_cons]
      have hNot : isCachedConstantDecl d = false := by
        cases hv : d.value <;> simp [isCachedConstantDecl, hv, h d List.mem_cons_self]
      simp only [hNot, Bool.false_eq_true, ↓reduceIte]
      exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  exact go2 ds nonempty

theorem operations {ds : List (LCNF.Decl .impure)} {raw : Fir.Wasm.Module}
    (low : Fir.Wasm.lower (withEntry ds) = .ok raw)
    (rows : List Function)
    (compiled : ∀ cache, ds.filterMapM
      (lowerDeclWithClosureCandidates (withEntry ds) cache none) = .ok rows)
    (simple : ∀ f ∈ rows, Instruction.applyCountCode f.body = 0)
    (noCache : cachedDeclarationNames (withEntry ds) = #[]) :
    raw.runtimeOperations = collectRuntimeOps (mainFn :: rows).toArray := by
  obtain ⟨decls, _, decl, _, _, _, eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
  dsimp only [Option.map, Option.getD] at decl eq
  have all (cache : Array Name) :
      (withEntry ds).decls.filterMapM (lowerDeclWithClosureCandidates (withEntry ds) cache none) =
        .ok (mainFn :: rows).toArray := by
    rw [show (withEntry ds).decls = (entry :: ds).toArray from rfl, List.filterMapM_toArray,
      List.filterMapM_cons, declaredEntry, compiled]
    rfl
  rw [all] at decl
  cases decl
  have count (xs : List Function) (h : ∀ f ∈ xs, Instruction.applyCountCode f.body = 0) :
      xs.foldl (fun j f => max j (Instruction.applyCountCode f.body)) 0 = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.foldl_cons, h x (by simp), Nat.max_self]
        exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
  have noApply :
      applyFunctions (withEntry ds) (withEntry ds).decls (mainFn :: rows).toArray = #[] := by
    have e : Instruction.applyCountCode mainFn.body = 0 := by
      simp [mainFn, Instruction.applyCountCode, Instruction.applyCount]
    simp only [applyFunctions, List.foldl_toArray, List.foldl_cons, e, Nat.max_self, count rows simple]
    simp [Array.range]
  rw [eq, loweredModule, noApply, Array.append_empty, noCache]
  rfl

theorem binderChecks (ids : List FVarId) (unique : ImpureHygiene.BinderNamesUnique ids) :
    ImpureHygiene.bindersUnique ids = true ∧
    (ids.all fun x => (ids.filter (sameFVar x)).length == 1) = true := by
  constructor
  · suffices ∀ seen : Std.HashSet Name, (∀ x ∈ ids, x.name ∉ seen) →
        ImpureHygiene.bindersUnique.go seen ids = true from this {} (by simp)
    induction ids with
    | nil => simp [ImpureHygiene.bindersUnique.go]
    | cons x xs ih =>
        intro seen outside
        obtain ⟨avoid, rest⟩ := List.pairwise_cons.mp unique
        rw [ImpureHygiene.bindersUnique.go, Bool.and_eq_true]
        refine ⟨?_, ih rest _ ?_⟩
        · simpa [Std.HashSet.contains_eq_false_iff_not_mem] using outside x (List.mem_cons_self ..)
        intro y hy
        have hne := avoid y hy
        simp [outside y (List.mem_cons_of_mem _ hy), hne]
  · have nd : (ids.map FVarId.name).Nodup := List.pairwise_map.mpr unique
    rw [List.all_eq_true]
    intro x hx
    have cnt := nd.count_of_mem (List.mem_map_of_mem hx)
    have rev : sameFVar x = fun y => y.name == x.name := by
      funext y
      apply Bool.eq_iff_iff.mpr
      simp only [sameFVar, beq_iff_eq]
      exact eq_comm
    simpa [List.count_eq_length_filter, List.filter_map, Function.comp_def, rev] using cnt

/-- The two index maps used by the shared closure allocation helper. -/
def indices {α : Type} [BEq α] [Hashable α] (table : Array α) : Std.HashMap α Nat :=
  (table.mapIdx fun i x => (x, i)).foldl
    (init := Std.HashMap.emptyWithCapacity table.size)
    fun ids row => ids.insert row.1 row.2

theorem index_get {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {table : Array α} (unique : table.toList.Nodup) {i : Nat} (hi : i < table.size) :
    (indices table).get? table[i] = some i := by
  let pairs := (table.mapIdx fun j x => (x,j)).toList
  have present : (table[i], i) ∈ pairs := by
    refine List.mem_iff_getElem.mpr ⟨i, by simpa [pairs] using hi, ?_⟩
    simp [pairs]
  have consistent : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 → p.2 = q.2 := by
    intro p hp q hq h
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hq
    have length : pairs.length = table.size := by simp [pairs]
    simp only [pairs, Array.getElem_toList, Array.getElem_mapIdx] at h ⊢
    exact (list_nodup_iff_getElem_inj _).mp unique a b
      (by simp; omega) (by simp; omega) (by simpa using h)
  unfold indices
  rw [← Array.foldl_toList]
  exact (hashMap_get?_foldl_insert_consistent pairs _ consistent).1 _ present

end Fir.Compiler.LinkCoverageGeneral.TableLimit

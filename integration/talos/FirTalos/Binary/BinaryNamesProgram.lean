module

public import FirTalos.Binary.BinaryNamesLowering
public import FirTalos.ConcreteResolver
import all Fir.Wasm.Lower

/-!
# The names of a lowered module

The functions, the imports and the tables of a lowered module, in terms of the
declarations of the program. The pass gives a valid module exactly when no
external declaration has the name that the pass gives to a function of the module
(`lowered_prepare_iff`). These functions are the declarations with code and the
apply functions.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Renaming

open Lean (Name FVarId)
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit FirTalos.Correctness FirTalos.Concrete
open Fir.Compiler.Contract (lowerWithTailCalls)
open Fir.Compiler.Coverage

/-! ### The names of a lowered module -/

theorem collected {α β ε : Type} {f : α → Except ε (Option β)} {l : List α} {out : List β} (ok : l.filterMapM f = .ok out) :
    (∀ y ∈ out, ∃ x ∈ l, f x = .ok (some y)) ∧ ∀ x ∈ l, ∃ r, f x = .ok r ∧ ∀ y, r = some y → y ∈ out := by
  induction l generalizing out with
  | nil => cases ok; exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons a l ih =>
    rw [List.filterMapM_cons] at ok
    obtain ⟨r, one, ok⟩ := ok_bind ok
    cases r with
    | none =>
      obtain ⟨back, there⟩ := ih ok
      refine ⟨fun y h => (back y h).imp fun x h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩, fun x h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, one, fun _ h => nomatch h⟩
      · exact there x h
    | some b =>
      obtain ⟨rest, more, ok⟩ := ok_bind ok
      cases ok
      obtain ⟨back, there⟩ := ih more
      constructor
      · intro y h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨a, by simp, one⟩
        · exact (back y h).imp fun x h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · intro x h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, one, fun y h => by cases h; simp⟩
        · obtain ⟨r, eq, mem⟩ := there x h
          exact ⟨r, eq, fun y h => List.mem_cons_of_mem _ (mem y h)⟩

theorem collected_array {α β ε : Type} {f : α → Except ε (Option β)} {l : Array α} {out : Array β}
    (ok : l.filterMapM f = .ok out) :
    (∀ y ∈ out, ∃ x ∈ l, f x = .ok (some y)) ∧ ∀ x ∈ l, ∃ r, f x = .ok r ∧ ∀ y, r = some y → y ∈ out := by
  have ok' : l.toList.filterMapM f = .ok out.toList := by rw [← Array.toList_filterMapM, ok]; rfl
  simpa using collected ok'

/-- The row of the import table for an external declaration. -/
def externalRow (d : LCNF.Decl .impure) : Except CompileError (Option Import) :=
  match d.value with
  | .extern _ => match externalImport d with
    | .ok i => .ok (some i)
    | .error e => .error (.abi e)
  | .code _ => .ok none

theorem lower_tables {p : ImpureProgram} {m : Mod} (ok : lower p = .ok m) :
    ∃ declared ext,
      p.decls.filterMapM (lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none) = .ok declared ∧
      m.functions = declared ++ applyFunctions p p.decls declared ∧
      (∀ f ∈ applyFunctions p p.decls declared, ∀ d ∈ p.decls, d.name ≠ f.name) ∧
      p.decls.filterMapM externalRow = .ok ext ∧
      m.imports = m.runtimeOperations.mapIdx runtimeImport ++ ext ∧ m.memory = none ∧
      m.runtimeOperations = addDeclaredCacheOps (cachedDeclarationNames p) declared (collectRuntimeOps m.functions) := by
  obtain ⟨declared, ext, rows, more, fresh, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp ok
  refine ⟨declared, ext, rows, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · intro f mem d inside same
    have := Array.find?_eq_none.mp (applyFunctions_fresh fresh f mem) d inside
    simp [same] at this
  · rw [← more]; rfl

theorem function_row {p : ImpureProgram} {cached : Array Name} {d : LCNF.Decl .impure} {r : Option Fir.Wasm.Function}
    (ok : lowerDeclWithClosureCandidates p cached none d = .ok r) :
    (∃ a, d.value = .extern a ∧ r = none) ∨ ∃ c f, d.value = .code c ∧ r = some f ∧ f.name = d.name ∧
      Clean p cached f.body ∧ ∀ k, effectiveDeclarationResultKind? d = some k → f.results = #[k] := by
  unfold lowerDeclWithClosureCandidates at ok
  split at ok
  · next a eq => cases ok; exact .inl ⟨a, eq, rfl⟩
  · next c eq =>
    refine .inr ?_
    obtain ⟨ps, _, ok⟩ := ok_bind ok
    obtain ⟨ls, _, ok⟩ := ok_bind ok
    obtain ⟨ls', _, ok⟩ := ok_bind ok
    dsimp only at ok
    obtain ⟨body, code, ok⟩ := ok_bind ok
    have clean := core_clean c (ctx := {
      program := p, localKinds := ps.reverse ++ ls'.reverse, cachedDeclarations := cached, closureCandidates? := none })
      (fun _ h => nomatch h) (finishCompileResult_eq_ok_iff.mp code)
    split at ok
    · next k' kind =>
      cases ok
      refine ⟨c, _, eq, rfl, rfl, clean, fun k h => ?_⟩
      rw [h] at kind; cases kind; rfl
    · next none_ =>
      split at ok
      · cases ok
        exact ⟨c, _, eq, rfl, rfl, clean, fun k h => by rw [h] at none_; cases none_⟩
      · cases ok

theorem external_row {d : LCNF.Decl .impure} {r : Option Import} (ok : externalRow d = .ok r) :
    (∃ c, d.value = .code c ∧ r = none) ∨ ∃ a i, d.value = .extern a ∧ r = some i ∧ i.declaration? = some d.name ∧
      ∀ k, effectiveDeclarationResultKind? d = some k → i.signature.results = #[k] := by
  unfold externalRow at ok
  split at ok
  · next a eq =>
    split at ok <;> cases ok
    next i import_ =>
    refine .inr ⟨a, i, eq, rfl, by unfold Import.declaration?; rw [(externalImport_names import_).1], fun k h => ?_⟩
    unfold externalImport at import_
    obtain ⟨s, sig, import_⟩ := ok_bind import_
    cases import_
    unfold ExternalTypes.signature at sig
    obtain ⟨ps, _, sig⟩ := ok_bind sig
    obtain ⟨rs, results, sig⟩ := ok_bind sig
    cases sig
    unfold resultKinds at results
    obtain ⟨o, kind, results⟩ := ok_bind results
    change abiKind? d.type = _ at kind
    have same : o = some k := by
      simp only [effectiveDeclarationResultKind?, eq, kind] at h
      cases o with
      | none => cases h
      | some k' => simp only [ite_self] at h; exact h
    subst same; cases results; rfl
  · next c eq => cases ok; exact .inl ⟨c, eq, rfl⟩

/-- The operation names things that the module declares. The checker gives the
first part. The kind of a slot is a fact of lowering. -/
def Declared (m : Mod) (op : RuntimeOp) : Prop :=
  (∀ f, op.closureTarget? = some f → f ∈ m.closureDispatch) ∧
  ∀ n k, op = .cacheSet n k → (n, k) ∈ cacheDeclarations m

/-- What is known of the output of lowering. -/
structure Lowered (p : ImpureProgram) (m : Mod) : Prop where
  valid : validateModule m = .ok ()
  memory : m.memory = none
  initializers : m.initializers = cachedDeclarationNames p
  dispatch : m.closureDispatch = collectClosureDispatch m.runtimeOperations
  operations : ∀ op ∈ m.runtimeOperations, Emitted p (cachedDeclarationNames p) op
  imports : ∀ i ∈ m.imports, ∀ op, i.key = .runtime op → op ∈ m.runtimeOperations
  extern_iff : ∀ n, n ∈ externals m ↔ ∃ d ∈ p.decls, d.name = n ∧ ∃ a, d.value = .extern a
  code : ∀ d ∈ p.decls, ∀ c, d.value = .code c → d.name ∈ defined m
  code_or_apply : ∀ n ∈ defined m,
    (∃ d ∈ p.decls, d.name = n ∧ ∃ c, d.value = .code c) ∨ ∃ k, n = applyName k
  results : ∀ d ∈ p.decls, ∀ k, effectiveDeclarationResultKind? d = some k →
    ∃ s, m.callSignature? (.declaration d.name) = some s ∧ s.results = #[k]

theorem of_addUnique {l : List RuntimeOp} {acc : Array RuntimeOp} {x : RuntimeOp} (h : x ∈ l.foldl addUnique acc) :
    x ∈ l ∨ x ∈ acc := by
  induction l generalizing acc with
  | nil => exact .inr h
  | cons a l ih =>
    rw [List.foldl_cons] at h
    rcases ih h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · unfold addUnique at h
      split at h
      · exact .inr h
      · rcases Array.mem_push.mp h with h | rfl
        · exact .inr h
        · exact .inl (by simp)

theorem of_dispatch {ops : Array RuntimeOp} {n : Name} (h : n ∈ collectClosureDispatch ops) :
    ∃ op ∈ ops, op.closureTarget? = some n := by
  unfold collectClosureDispatch at h
  rw [← Array.foldl_toList] at h
  have go : ∀ (l : List RuntimeOp) (acc : Array Name),
      n ∈ l.foldl (fun targets operation => match operation.closureTarget? with
        | none => targets
        | some target => if targets.contains target then targets else targets.push target) acc →
      n ∈ acc ∨ ∃ op ∈ l, op.closureTarget? = some n := by
    intro l
    induction l with
    | nil => intro acc h; exact .inl h
    | cons a l ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih _ h with h | ⟨op, mem, h⟩
      · split at h
        · exact .inl h
        · next t eq =>
          split at h
          · exact .inl h
          · rcases Array.mem_push.mp h with h | rfl
            · exact .inl h
            · exact .inr ⟨a, by simp, eq⟩
      · exact .inr ⟨op, List.mem_cons_of_mem _ mem, h⟩
  rcases go _ _ h with h | ⟨op, mem, h⟩
  · simp at h
  · exact ⟨op, by simpa using mem, h⟩

theorem find_unique {α : Type} {xs : Array α} {key : α → Name} (once : (xs.toList.map key).Nodup) {x : α} (h : x ∈ xs) :
    xs.find? (fun y => key y == key x) = some x := by
  cases found : xs.find? (fun y => key y == key x) with
  | none => have := Array.find?_eq_none.mp found x h; simp at this
  | some y =>
    have same := Array.find?_some found
    exact congrArg some (inj_of_nodup once (by simpa using Array.mem_of_find?_eq_some found) (by simpa using h) (by simpa using same))

theorem signature_defined {m : Mod} (ok : validateModule m = .ok ()) {f : Fir.Wasm.Function} (h : f ∈ m.functions) :
    m.callSignature? (.declaration f.name) = some f.signature := by
  have names := (List.nodup_append.mp (valid_names ok).2.1)
  have hd : f.name ∈ defined m := List.mem_map.mpr ⟨f, by simpa using h, rfl⟩
  have none_ : m.imports.find? (·.declaration? == some f.name) = none := by
    rw [Array.find?_eq_none]
    intro i hi eq
    exact names.2.2 _ (mem_externals.mpr ⟨i, hi, by simpa using eq⟩) _ hd rfl
  simp only [Module.callSignature?, none_]
  have once : (m.functions.toList.map (·.name)).Nodup := names.2.1
  have found := find_unique once h
  rw [found]; rfl

theorem signature_external {m : Mod} (ok : validateModule m = .ok ()) {i : Import} (h : i ∈ m.imports) {n : Name}
    (name : i.declaration? = some n) : m.callSignature? (.declaration n) = some i.signature := by
  have keys := (valid_names ok).1
  have key : ∀ {j : Import}, j.declaration? = some n → j.key = .external n := by
    intro j h; unfold Import.declaration? at h; split at h <;> cases h; assumption
  cases found : m.imports.find? (·.declaration? == some n) with
  | none => have := Array.find?_eq_none.mp found i h; simp [name] at this
  | some j =>
    have same := Array.find?_some found
    have eq : j = i := inj_of_nodup (r := (·.key)) keys (by simpa using Array.mem_of_find?_eq_some found) (by simpa using h)
      ((key (by simpa using same)).trans (key name).symm)
    simp only [Module.callSignature?, found, eq]

theorem lowered {p : ImpureProgram} {m : Mod} (ok : lowerWithTailCalls p = .ok m) : Lowered p m := by
  obtain ⟨s, raw, valid⟩ := (lowerWithTailCalls_success_iff p).mp ⟨m, ok⟩
  have out := Except.ok.inj (ok.symm.trans (lowerWithTailCalls_eq_of_valid raw valid))
  have valid' := validateModule_of_lowerWithTailCalls_success ok
  obtain ⟨_, inits, _, disp, _⟩ := lower_success_field_equations raw
  obtain ⟨declared, ext, rows, functions, _, erows, imports, mem, ops⟩ := lower_tables raw
  obtain ⟨back, there⟩ := collected_array rows
  obtain ⟨eback, ethere⟩ := collected_array erows
  have shape := fun f => tailCall_rewrite_preserves_shape f
  have o : m.runtimeOperations = s.runtimeOperations := by rw [out]
  have i : m.imports = s.runtimeOperations.mapIdx runtimeImport ++ ext := by rw [out]; exact imports
  have fs : m.functions = s.functions.map fun f => (TailCall.rewriteFunction f).1 := by rw [out]
  have inside : ∀ {f}, f ∈ declared → f ∈ s.functions := fun h => by
    rw [functions]; exact Array.mem_append_left _ h
  have names : defined m = s.functions.toList.map (·.name) := by
    unfold defined; rw [fs, Array.toList_map, List.map_map]
    exact List.map_congr_left fun f _ => (shape f).1
  have isExternal : ∀ {j : Import} {n : Name}, j ∈ m.imports → j.declaration? = some n → j ∈ ext := by
    intro j n h name
    rw [i] at h
    rcases Array.mem_append.mp h with h | h
    · obtain ⟨k, lt, rfl⟩ := Array.mem_mapIdx.mp h
      cases name
    · exact h
  refine ⟨valid', by rw [out]; exact mem, by rw [out]; exact inits, by rw [out]; exact disp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro op h
    rw [o, ops] at h
    rcases mem_addDeclaredCacheOps_iff.mp h with hCol | ⟨name, hNameC, f, k, hFind, hRes, _, rfl⟩
    · rw [collect_eq] at hCol
      rcases of_addUnique hCol with hCol | hCol
      · obtain ⟨f, hf, hCol⟩ := List.mem_flatMap.mp hCol
        rw [functions, Array.toList_append, List.mem_append] at hf
        rcases hf with hf | hf
        · obtain ⟨d, _, row⟩ := back f (by simpa using hf)
          rcases function_row row with ⟨_, _, no⟩ | ⟨_, f', _, eq, _, clean, _⟩
          · cases no
          · cases eq; exact clean.names op hCol
        · obtain ⟨n, rfl⟩ := mem_applyFunctions (Array.mem_toList_iff.mp hf)
          exact (applyFunction_clean (n + 1)).names op hCol
      · simp at hCol
    · refine ⟨fun _ hc => by simp [RuntimeOp.closureTarget?] at hc, fun n' k' hEq => ?_⟩
      cases hEq
      have hFMem : f ∈ declared := Array.mem_of_find?_eq_some hFind
      have hFName : f.name = name := beq_iff_eq.mp (Array.find?_some (p := fun x : Fir.Wasm.Function => x.name == name) hFind)
      obtain ⟨d, hd, row⟩ := back f hFMem
      rcases function_row row with ⟨_, _, no⟩ | ⟨c, f', eqCode, eqF, eqName, _, _⟩
      · cases no
      · cases eqF
        have hDName : d.name = name := eqName.symm.trans hFName
        have hFindDecl : p.findDecl? name = some d := by
          unfold Program.findDecl?
          cases hFD : p.decls.find? (·.name == name) with
          | none =>
              have := Array.find?_eq_none.mp hFD d hd
              simp [hDName] at this
          | some d' =>
              have hD'Mem : d' ∈ p.decls := Array.mem_of_find?_eq_some hFD
              have hD'Name : d'.name = name := beq_iff_eq.mp (Array.find?_some (p := fun x : LCNF.Decl .impure => x.name == name) hFD)
              have hEqD : d' = d := by
                have hAllNames := List.nodup_append.mp (valid_names valid).2.1
                cases hD'Val : d'.value with
                | extern a =>
                    obtain ⟨r', erow, emem⟩ := ethere d' hD'Mem
                    rcases external_row erow with ⟨_, eq', _⟩ | ⟨_, j, _, eqJ, hJName, _⟩
                    · rw [hD'Val] at eq'; cases eq'
                    · exfalso
                      have hExtN : name ∈ externals s := mem_externals.mpr ⟨j, by rw [imports]; exact Array.mem_append_right _ (emem j eqJ), hD'Name ▸ hJName⟩
                      have hDefN : name ∈ defined s := List.mem_map.mpr ⟨f, Array.mem_toList_iff.mpr (inside hFMem), hFName⟩
                      exact hAllNames.2.2 _ hExtN _ hDefN rfl
                | code c' =>
                    obtain ⟨r', frow, fmem⟩ := there d' hD'Mem
                    rcases function_row frow with ⟨_, eq', _⟩ | ⟨_, g, _, eqG, hGName, _, _⟩
                    · rw [hD'Val] at eq'; cases eq'
                    · have hGMem : g ∈ declared := fmem g eqG
                      have hSameIdx : g = f := inj_of_nodup hAllNames.2.1
                        (Array.mem_toList_iff.mpr (inside hGMem))
                        (Array.mem_toList_iff.mpr (inside hFMem))
                        (hGName.trans (hD'Name.trans hFName.symm))
                      -- Use `d' = d` via `filterMapM` uniqueness? Actually `d'` and `d` can't be at different indices in `p.decls`!
                      have hD'Pos := Array.find?_eq_some_iff_getElem.mp hFD
                      obtain ⟨_, i1, hi1, hAt1, _⟩ := hD'Pos
                      obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hd
                      by_cases hI : i1 = i2
                      · subst hI; exact hAt1.symm.trans hAt2
                      · exfalso
                        have hRowsList := congrArg (Functor.map Array.toList) rows
                        rw [Array.toList_filterMapM] at hRowsList
                        -- Two distinct indices in `p.decls` both mapping to `some _` with name `name` would produce duplicate `name` in `declared.map (·.name)`!
                        have hDup : ∀ (xs : List (LCNF.Decl .impure)) (ys : List Fir.Wasm.Function),
                            xs.filterMapM (lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none) = .ok ys →
                            ∀ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length), a < b →
                            (∃ fa, lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none xs[a] = .ok (some fa) ∧ fa.name = name) →
                            (∃ fb, lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none xs[b] = .ok (some fb) ∧ fb.name = name) →
                            ¬ (ys.map (·.name)).Nodup := by
                          intro xs
                          induction xs with
                          | nil => intro _ _ a _ ha; simp at ha
                          | cons x xs ih =>
                              intro ys hFM a b ha hb hlt hA hB hNd
                              rw [List.filterMapM_cons] at hFM
                              cases hx : lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none x with
                              | error _ => simp [hx, Bind.bind, Except.bind] at hFM
                              | ok opt =>
                                  simp only [hx, Bind.bind, Except.bind] at hFM
                                  cases hRest : xs.filterMapM (lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none) with
                                  | error _ => cases opt <;> simp [hRest] at hFM
                                  | ok rest =>
                                      simp only [hRest, pure, Except.pure] at hFM
                                      cases a with
                                      | zero =>
                                          cases b with
                                          | zero => omega
                                          | succ b' =>
                                              obtain ⟨fa, hfa, hfaN⟩ := hA
                                              simp only [List.getElem_cons_zero] at hfa
                                              rw [hx] at hfa; cases hfa
                                              simp only [Except.ok.injEq] at hFM; subst hFM
                                              obtain ⟨fb, hfb, hfbN⟩ := hB
                                              simp only [List.getElem_cons_succ] at hfb
                                              have hInRest : fb ∈ rest := by
                                                have hMemList : ∀ (zs : List (LCNF.Decl .impure)) (rs : List Fir.Wasm.Function),
                                                    zs.filterMapM (lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none) = .ok rs →
                                                    ∀ z ∈ zs, lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none z = .ok (some fb) →
                                                    fb ∈ rs := by
                                                  intro zs
                                                  induction zs with
                                                  | nil => intro _ _ _ hz; cases hz
                                                  | cons z0 zs0 ihz =>
                                                      intro rs hF z hz hzf
                                                      rw [List.filterMapM_cons] at hF
                                                      cases hz0 : lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none z0 with
                                                      | error _ => simp [hz0, Bind.bind, Except.bind] at hF
                                                      | ok o0 =>
                                                          simp only [hz0, Bind.bind, Except.bind] at hF
                                                          cases hR0 : zs0.filterMapM (lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none) with
                                                          | error _ => cases o0 <;> simp [hR0] at hF
                                                          | ok r0 =>
                                                              simp only [hR0, pure, Except.pure] at hF
                                                              rcases List.mem_cons.mp hz with rfl | htl
                                                              · rw [hzf] at hz0; cases hz0
                                                                simp only [Except.ok.injEq] at hF; subst hF; exact List.mem_cons_self
                                                              · have hIn0 := ihz r0 hR0 z htl hzf
                                                                cases o0 with
                                                                | none => simp only [Except.ok.injEq] at hF; subst hF; exact hIn0
                                                                | some _ => simp only [Except.ok.injEq] at hF; subst hF; exact List.mem_cons_of_mem _ hIn0
                                                exact hMemList xs rest hRest (xs[b']'(by simpa using hb)) (List.getElem_mem _) hfb
                                              simp only [List.map_cons, List.nodup_cons] at hNd
                                              exact hNd.1 (hfaN ▸ hfbN ▸ List.mem_map.mpr ⟨fb, hInRest, rfl⟩)
                                      | succ a' =>
                                          cases b with
                                          | zero => omega
                                          | succ b' =>
                                              have hNdRest : (rest.map (·.name)).Nodup := by
                                                cases opt with
                                                | none => simp only [Except.ok.injEq] at hFM; subst hFM; exact hNd
                                                | some fx => simp only [Except.ok.injEq] at hFM; subst hFM; exact (List.nodup_cons.mp hNd).2
                                              exact ih rest hRest a' b' (by simpa using ha) (by simpa using hb) (by omega) hA hB hNdRest
                        have hDeclNd : (declared.toList.map (·.name)).Nodup := by
                          have hSub : (declared.toList.map (·.name)).Sublist (defined s) := by
                            unfold defined; rw [functions, Array.toList_append, List.map_append]
                            exact List.sublist_append_left _ _
                          exact hAllNames.2.1.sublist hSub
                        have hR1 : lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none
                            (p.decls.toList[i1]'(by simpa using hi1)) = .ok (some g) := by
                          simpa [hAt1] using frow.trans (congrArg Except.ok eqG)
                        have hR2 : lowerDeclWithClosureCandidates p (cachedDeclarationNames p) none
                            (p.decls.toList[i2]'(by simpa using hi2)) = .ok (some f) := by
                          simpa [hAt2] using row
                        rcases Nat.lt_or_gt_of_ne hI with hLt | hGt
                        · exact hDup p.decls.toList declared.toList hRowsList i1 i2 (by simpa using hi1) (by simpa using hi2) hLt ⟨g, hR1, hGName.trans hD'Name⟩ ⟨f, hR2, hFName⟩ hDeclNd
                        · exact hDup p.decls.toList declared.toList hRowsList i2 i1 (by simpa using hi2) (by simpa using hi1) hGt ⟨f, hR2, hFName⟩ ⟨g, hR1, hGName.trans hD'Name⟩ hDeclNd
              rw [hEqD]
        have hEff : effectiveDeclarationResultKind? d = some k := by
          unfold lowerDeclWithClosureCandidates at row
          rw [eqCode] at row; dsimp only at row
          obtain ⟨_, _, row⟩ := ok_bind row
          obtain ⟨_, _, row⟩ := ok_bind row
          obtain ⟨_, _, row⟩ := ok_bind row
          obtain ⟨_, _, row⟩ := ok_bind row
          split at row
          · rename_i k' hEff'
            cases row
            have hK : k' = k := by simpa using hRes
            exact hK ▸ hEff'
          · rename_i hEffNone
            split at row
            · rename_i res hResK
              cases row
              unfold resultKinds at hResK
              cases hAbi : abiKind? d.type with
              | error _ => simp [hAbi, Bind.bind, Except.bind] at hResK
              | ok opt =>
                  cases opt with
                  | none =>
                      simp [hAbi, Bind.bind, Except.bind, pure, Except.pure] at hResK
                      subst hResK; simp at hRes
                  | some ka =>
                      exfalso
                      unfold effectiveDeclarationResultKind? at hEffNone
                      simp only [hAbi, eqCode, Option.join, Bind.bind, Option.bind, pure] at hEffNone
                      split at hEffNone
                      · cases hEffNone
                      · split at hEffNone
                        · split at hEffNone
                          · split at hEffNone <;> cases hEffNone
                          · cases hEffNone
                        · cases hEffNone
            · cases row
        exact ⟨hNameC, d, hFindDecl, hEff⟩
  · intro j h op key
    rw [i] at h
    rcases Array.mem_append.mp h with h | h
    · obtain ⟨k, lt, rfl⟩ := Array.mem_mapIdx.mp h
      cases key
      rw [o]; exact Array.getElem_mem _
    · obtain ⟨d, _, row⟩ := eback j h
      rcases external_row row with ⟨_, _, no⟩ | ⟨_, i', _, eq, name, _⟩
      · cases no
      · cases eq; unfold Import.declaration? at name; rw [key] at name; cases name
  · intro n
    rw [mem_externals]
    constructor
    · rintro ⟨j, hj, name⟩
      obtain ⟨d, hd, row⟩ := eback j (isExternal hj name)
      rcases external_row row with ⟨_, _, no⟩ | ⟨a, i', eq, same, name', _⟩
      · cases no
      · cases same; exact ⟨d, hd, Option.some.inj (name'.symm.trans name), a, eq⟩
    · rintro ⟨d, hd, rfl, a, eq⟩
      obtain ⟨r, row, mem⟩ := ethere d hd
      rcases external_row row with ⟨_, eq', _⟩ | ⟨_, j, _, same, name, _⟩
      · rw [eq] at eq'; cases eq'
      · exact ⟨j, by rw [i]; exact Array.mem_append_right _ (mem j same), name⟩
  · intro d hd c eq
    rw [names, List.mem_map]
    obtain ⟨r, row, mem⟩ := there d hd
    rcases function_row row with ⟨_, eq', _⟩ | ⟨_, f, _, same, name, _⟩
    · rw [eq] at eq'; cases eq'
    · exact ⟨f, Array.mem_toList_iff.mpr (inside (mem f same)), name⟩
  · intro n h
    rw [names, List.mem_map] at h
    obtain ⟨f, hf, rfl⟩ := h
    rw [functions, Array.toList_append, List.mem_append] at hf
    rcases hf with hf | hf
    · obtain ⟨d, hd, row⟩ := back f (by simpa using hf)
      rcases function_row row with ⟨_, _, no⟩ | ⟨c, f', eq, same, name, _⟩
      · cases no
      · cases same; exact .inl ⟨d, hd, name.symm, c, eq⟩
    · obtain ⟨k, rfl⟩ := mem_applyFunctions (Array.mem_toList_iff.mp hf)
      exact .inr ⟨k + 1, rfl⟩
  · intro d hd k kind
    obtain ⟨r, row, mem⟩ := there d hd
    rcases function_row row with ⟨a, eq, _⟩ | ⟨_, f, _, same, name, _, results⟩
    · obtain ⟨r', row', mem'⟩ := ethere d hd
      rcases external_row row' with ⟨_, eq', _⟩ | ⟨_, j, _, same, name, results⟩
      · rw [eq] at eq'; cases eq'
      · exact ⟨_, signature_external valid' (by rw [i]; exact Array.mem_append_right _ (mem' j same)) name, results k kind⟩
    · have hf : (TailCall.rewriteFunction f).1 ∈ m.functions := by
        rw [fs]; exact Array.mem_map_of_mem (inside (mem f same))
      have sig := signature_defined valid' hf
      rw [(shape f).1, name] at sig
      exact ⟨_, sig, (shape f).2.2.1.trans (results k kind)⟩

/-- Every name in the tables of a lowered module is one of its functions. -/
theorem Lowered.known {p : ImpureProgram} {m : Mod} (L : Lowered p m) : Known m := by
  have declared : ∀ {n}, (∃ d ∈ p.decls, d.name = n) → n ∈ externals m ++ defined m := by
    rintro n ⟨d, hd, rfl⟩
    refine List.mem_append.mpr ?_
    cases eq : d.value with
    | extern a => exact .inl ((L.extern_iff _).mpr ⟨d, hd, rfl, a, eq⟩)
    | code c => exact .inr (L.code d hd c eq)
  constructor
  · intro i hi op n key name
    obtain ⟨target, slot⟩ := L.operations op (L.imports i (by simpa using hi) op key)
    cases op <;> cases name
    rotate_left
    · exact declared (target _ rfl)
    · exact declared (target _ rfl)
    · exact declared (target _ rfl)
    · obtain ⟨_, d, found, _⟩ := slot _ _ rfl
      exact declared ⟨d, Array.mem_of_find?_eq_some found, by simpa using Array.find?_some found⟩
  · intro n h
    rw [L.dispatch] at h
    obtain ⟨op, mem, target⟩ := of_dispatch (by simpa using h)
    exact declared ((L.operations op mem).1 n target)

/-- Every operation of a lowered module names a closure target of the module
or a slot of the right kind. -/
theorem Lowered.declared {p : ImpureProgram} {m : Mod} (L : Lowered p m) {op : RuntimeOp} (h : op ∈ m.runtimeOperations) :
    Declared m op := by
  constructor
  · intro f eq
    have := ((names_iff m).mp (valid_shape L.valid).1).2.2.2 op (by simpa using h)
    simpa using this.1 f eq
  · intro n k eq
    obtain ⟨cached, d, found, kind⟩ := (L.operations op h).2 n k eq
    have name : d.name = n := by simpa using Array.find?_some found
    obtain ⟨s, sig, results⟩ := L.results d (Array.mem_of_find?_eq_some found) k kind
    unfold cacheDeclarations
    refine List.mem_filterMap.mpr ⟨n, by rw [L.initializers]; simpa using cached, ?_⟩
    rw [name] at sig
    simp [sig, results]

/-- No external declaration of the program has the name that the pass gives to
a declaration with code or to an apply function. -/
def NoClash (p : ImpureProgram) : Prop :=
  ∀ n, ((∃ d ∈ p.decls, d.name = n ∧ ∃ c, d.value = .code c) ∨ ∃ k, n = applyName k) →
    ∀ e ∈ p.decls, (∃ a, e.value = .extern a) → binaryPlain n = false → binaryName n ≠ e.name

theorem Lowered.fresh {p : ImpureProgram} {m : Mod} (L : Lowered p m) (free : NoClash p) : Fresh m := by
  intro n hn odd ext
  obtain ⟨e, he, name, ext⟩ := (L.extern_iff _).mp ext
  exact free n (L.code_or_apply n hn) e he ext odd name.symm

/-- For a lowered module, the pass gives a valid module exactly when no
external declaration has a name of the pass. -/
theorem lowered_prepare_iff {p : ImpureProgram} {m : Mod} (ok : lowerWithTailCalls p = .ok m) :
    validateModule (BinaryNames.prepare m) = .ok () ↔ Fresh m := by
  have L := lowered ok
  rw [prepare_valid_iff L.valid, separate_iff L.valid L.known L.memory]

end FirTalos.Renaming

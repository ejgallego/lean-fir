module

public import FirTalos.Binary.BinaryNamesAdapt
import all Fir.Wasm.Validate
import all Fir.Wasm.Symbol

/-!
# The checker on a renamed module

The checker accepts the renamed module exactly when the renaming keeps the names
apart (`Separate`, `valid_iff`). For `BinaryNames.prepare` of a module whose names
are all known, this means that no imported function has a name of the pass
(`Fresh`, `separate_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Renaming

section
open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit FirTalos.Correctness

open private validateFunctionWithIndex forM_ok_of_all from Fir.Wasm.Validate
open Fir.Wasm (firstDuplicateIndexed? validateLazyCacheInitializers validateModuleShapeWithIndex)

attribute [local instance] keyBEq keyHash

variable {ρ : Name → Name}

/-- What the renaming needs beyond `Apart` for the checker to accept its result. -/
structure Separate (m : Mod) (ρ : Name → Name) : Prop extends Apart m ρ where
  dispatch : (m.closureDispatch.toList.map ρ).Nodup
  memory : ∀ mem e, m.memory = some mem → mem.exportName = some e →
    (m.exports.any fun n => (ρ n).toString == e) = false

/-- The renaming keeps the declared names apart. -/
theorem Apart.inj {m : Mod} (A : Apart m ρ) {a b : Name} (ha : a ∈ externals m ++ defined m)
    (hb : b ∈ externals m ++ defined m) (eq : ρ a = ρ b) : a = b := by
  refine inj_of_nodup (r := ρ) ?_ ha hb eq
  rw [List.map_append]
  have e : (externals m).map ρ = externals m := (List.map_congr_left A.fixed).trans (List.map_id' _)
  rw [e]; exact A.names

theorem declared_of_signature {m : Mod} {n : Name} {s : Signature} (h : m.callSignature? (.declaration n) = some s) :
    n ∈ externals m ++ defined m := by
  simp only [Module.callSignature?] at h
  rw [List.mem_append]
  split at h
  · next i found =>
    have p := Array.find?_some found
    exact .inl (mem_externals.mpr ⟨i, Array.mem_of_find?_eq_some found, by simpa using p⟩)
  · obtain ⟨f, found, _⟩ := Option.map_eq_some_iff.mp h
    have p := Array.find?_some found
    exact .inr (List.mem_map.mpr ⟨f, by simpa using Array.mem_of_find?_eq_some found, by simpa using p⟩)

theorem names_ren {m : Mod} (S : Separate m ρ) (ok : validateModule m = .ok ()) :
    shapeNames (renMod m ρ) = .ok () := by
  obtain ⟨_, _, desc, listed⟩ := (names_iff m).mp (valid_shape ok).1
  refine (names_iff _).mpr ⟨?_, ?_, desc, ?_⟩
  · rw [defined_ren]; exact (List.nodup_append.mp S.names).2.1
  · rw [renMod_eq]; dsimp only; rw [Array.toList_map]; exact S.dispatch
  · intro op h
    rw [renMod_eq] at h; dsimp only at h
    rw [Array.toList_map] at h
    obtain ⟨o, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨t, d⟩ := listed o mem
    constructor
    · intro n eq
      rw [renOp_target] at eq
      obtain ⟨k, at_, rfl⟩ := Option.map_eq_some_iff.mp eq
      rw [renMod_eq]; dsimp only
      rw [Array.toList_map]; exact List.mem_map_of_mem (t k at_)
    · intro k eq; rw [renOp_descriptor] at eq; exact d k eq

theorem exports_ren {m : Mod} (A : Apart m ρ) (ok : validateModule m = .ok ()) :
    shapeExports (renMod m ρ) = .ok () := by
  obtain ⟨_, _, once, known⟩ := valid_names ok
  have e : (renMod m ρ).exports.toList = m.exports.toList.map ρ := by rw [renMod_eq]; simp
  refine (exports_iff _).mpr ⟨?_, ?_⟩
  · rw [e]
    exact nodup_map once fun a ha b hb => A.inj (List.mem_append_right _ (known a ha)) (List.mem_append_right _ (known b hb))
  · rw [e, defined_ren]
    intro n h
    obtain ⟨k, mem, rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem (known k mem)

theorem memory_iff (m : Mod) : shapeMemory m = .ok () ↔
    (∀ mem, m.memory = some mem → mem.pagesMin.toNat ≤ 65536 ∧
      (∀ hi, mem.pagesMax = some hi → mem.pagesMin.toNat ≤ hi.toNat ∧ hi.toNat ≤ 65536) ∧
      ∀ e, mem.exportName = some e → (m.exports.any fun n => n.toString == e) = false) ∧
    (m.memory = none → m.dataSegments.isEmpty = true) := by
  simp only [shapeMemory]
  cases m.memory with
  | none =>
    cases m.dataSegments.isEmpty <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  | some mem =>
    obtain ⟨lo, hi, name⟩ := mem
    by_cases l : lo.toNat ≤ 65536
    case neg => simp [l, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    cases hi with
    | none =>
      cases name with
      | none => simp [l, pure, Except.pure]
      | some e =>
        cases h : m.exports.any fun n => n.toString == e with
        | false => simp only [h]; simp [l, pure, Except.pure, h, -Array.any_eq_true, -Array.any_eq_false]
        | true => simp only [h]; simp [l, h, throw, throwThe, MonadExceptOf.throw, -Array.any_eq_true, -Array.any_eq_false]
    | some hi =>
      by_cases k : lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ 65536
      case neg =>
        have k' : (decide (lo.toNat ≤ hi.toNat) && decide (hi.toNat ≤ 65536)) = false := by
          rw [← Bool.not_eq_true]; simpa using k
        simp only [k']; simp [l, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        intro a b; exact absurd ⟨a, b⟩ k
      have k' : (decide (lo.toNat ≤ hi.toNat) && decide (hi.toNat ≤ 65536)) = true := by simpa using k
      cases name with
      | none => simp [l, k.1, k.2, pure, Except.pure]
      | some e =>
        cases h : m.exports.any fun n => n.toString == e with
        | false => simp only [h, k']; simp [l, k.1, k.2, pure, Except.pure, h, -Array.any_eq_true, -Array.any_eq_false]
        | true => simp only [h, k']; simp [l, h, throw, throwThe, MonadExceptOf.throw, -Array.any_eq_true, -Array.any_eq_false]

theorem memory_ren {m : Mod} (S : Separate m ρ) (ok : validateModule m = .ok ()) :
    shapeMemory (renMod m ρ) = .ok () := by
  obtain ⟨some_, none_⟩ := (memory_iff m).mp (valid_shape ok).2.2.2.1
  refine (memory_iff _).mpr ⟨fun mem h => ?_, none_⟩
  obtain ⟨a, b, _⟩ := some_ mem h
  refine ⟨a, b, fun e name => ?_⟩
  rw [renMod_eq]; dsimp only
  rw [Array.any_map]; exact S.memory mem e h name

/-- An initializer has one result and no parameters. -/
def Constant (s : Signature) : Prop := (s.params.isEmpty && s.results.size == 1) = true

theorem data_iff (index : CheckIndex) (m : Mod) : shapeData index m = .ok () ↔
    (∀ mem, m.memory = some mem → ∀ x ∈ m.dataSegments.toList.zipIdx,
      x.1.offset.toNat + x.1.bytes.size ≤ mem.pagesMin.toNat * 65536) ∧
    m.initializers.toList.Nodup ∧
    ∀ n ∈ m.initializers.toList, ∃ s, index.callSignature? (.declaration n) = some s ∧ Constant s := by
  have inits := array_loop_iff m.initializers (fun initializer _ => do
    let some signature := index.callSignature? (.declaration initializer) |
      throw (.invalidInitializer initializer)
    unless signature.params.isEmpty && signature.results.size == 1 do
      throw (.invalidInitializer initializer)
    return ForInStep.yield PUnit.unit)
    (fun n => ∃ s, index.callSignature? (.declaration n) = some s ∧ Constant s) ?_ ?_
  · have segs : ∀ mem : MemoryDecl, _ := fun mem =>
      loop_iff m.dataSegments.toList.zipIdx (fun x _ => do
        unless x.1.offset.toNat + x.1.bytes.size ≤ mem.pagesMin.toNat * 65536 do
          throw (.dataSegmentOutOfBounds x.2)
        return ForInStep.yield PUnit.unit)
      (fun x => x.1.offset.toNat + x.1.bytes.size ≤ mem.pagesMin.toNat * 65536)
      (fun x h => by simp only [h, ite_true]; rfl) (fun x h => by simp only [h, ite_false]; exact ⟨_, rfl⟩)
    rw [← inits, ← noDuplicate]
    simp only [shapeData]
    have tail : ∀ r : E PUnit, ((if (firstDuplicateIndexed? m.initializers).isSome = true then
          (throw (.invalidInitializer m.initializers[0]!) : E PUnit) >>= fun _ => r >>= fun _ => (pure () : E Unit)
        else r >>= fun _ => pure ()) = .ok ()) ↔ firstDuplicateIndexed? m.initializers = none ∧ r = .ok ⟨⟩ := by
      intro r
      cases firstDuplicateIndexed? m.initializers with
      | some => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      | none => cases r <;> simp [bind, Except.bind, pure, Except.pure]
    cases m.memory with
    | none => simp only [reduceCtorEq, false_implies, implies_true, true_and]; exact tail _
    | some mem =>
      simp only [Option.some.injEq, forall_eq']
      rw [← segs mem]
      constructor
      · intro h; obtain ⟨_, a, b⟩ := ok_bind h; exact ⟨a, (tail _).mp b⟩
      · rintro ⟨a, b⟩
        refine (congrArg (fun x : E PUnit => x >>= _) a).trans ?_
        exact (tail _).mpr b
  · rintro n ⟨s, sig, c⟩
    have c : (s.params.isEmpty && s.results.size == 1) = true := c
    simp only [sig, c]; rfl
  · intro n no
    cases sig : index.callSignature? (.declaration n) with
    | none => exact ⟨_, rfl⟩
    | some s =>
      cases c : s.params.isEmpty && s.results.size == 1 with
      | true => exact absurd ⟨s, sig, c⟩ no
      | false => simp only [c]; exact ⟨_, rfl⟩

theorem data_ren {m : Mod} (A : Apart m ρ) (ok : validateModule m = .ok ()) :
    shapeData (renMod m ρ).checkIndex (renMod m ρ) = .ok () := by
  obtain ⟨segs, once, known⟩ := (data_iff _ m).mp (valid_shape ok).2.2.2.2.1
  have known : ∀ n ∈ m.initializers.toList, ∃ s, m.callSignature? (.declaration n) = some s ∧ Constant s := by
    intro n h; obtain ⟨s, sig, c⟩ := known n h; rw [checkIndex_signature] at sig; exact ⟨s, sig, c⟩
  have e : (renMod m ρ).initializers.toList = m.initializers.toList.map ρ := by rw [renMod_eq]; simp
  refine (data_iff _ _).mpr ⟨segs, ?_, ?_⟩
  · rw [e]
    refine nodup_map once fun a ha b hb => A.inj ?_ ?_
    · obtain ⟨s, sig, _⟩ := known a ha; exact declared_of_signature sig
    · obtain ⟨s, sig, _⟩ := known b hb; exact declared_of_signature sig
  · rw [e]
    intro n h
    obtain ⟨k, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨s, sig, c⟩ := known k mem
    obtain ⟨i, found⟩ := resolved_of_signature sig
    exact ⟨s, by rw [checkIndex_signature, ← sig]; exact signature_ren A found, c⟩

theorem allUnique_iff (l : List Name) : listAllUnique l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [listAllUnique]
  | cons a l ih => simp [listAllUnique, ih, List.nodup_cons]

theorem lazy_ren {m : Mod} (A : Apart m ρ) (ok : validateModule m = .ok ()) :
    validateLazyCacheInitializers (renMod m ρ) = .ok () := by
  obtain ⟨_, once, known⟩ := (data_iff _ _).mp (data_ren A ok)
  have yes : (renMod m ρ).lazyCacheInitializersValid = true := by
    unfold Module.lazyCacheInitializersValid
    rw [Bool.and_eq_true, allUnique_iff, Array.all_eq_true']
    refine ⟨once, fun n h => ?_⟩
    obtain ⟨s, sig, c⟩ := known n (by simpa using h)
    rw [checkIndex_signature] at sig
    rw [sig]; exact c
  unfold validateLazyCacheInitializers
  rw [yes]; rfl

/-! ### Functions -/

theorem labels_ren (c : Code) : collectLabels (renCode ρ c) = collectLabels c := by
  cases c with
  | nil => rw [renCode_nil]
  | cons i c =>
    have ih := labels_ren c
    rw [collectLabels_eq_flatMap] at ih ⊢
    rw [collectLabels_eq_flatMap] at ih ⊢
    rw [renCode_cons, List.flatMap_cons, List.flatMap_cons, ih]
    congr 1
    cases i with
    | localGet _ | localGetObject _ | localSet _ => simp only [renInstr, collectLabelsInstruction]
    | call t => rw [renInstr, collectLabelsInstruction, collectLabelsInstruction] <;> simp
    | block l b | loop l b => rw [renInstr, collectLabelsInstruction, collectLabelsInstruction, labels_ren b]
    | ifElse a b => rw [renInstr, collectLabelsInstruction, collectLabelsInstruction, labels_ren a, labels_ren b]
    | _ => rfl
termination_by sizeOf c

/-- Code that the checker accepts has only calls with a signature. -/
theorem checked_calls {c : CheckContext} {s : Option OperandStack} {code : Code} {flow : Flow}
    (ok : checkInstructions c s code = .ok flow) : ∀ t ∈ callees code, ∃ g, c.callSignature? t = some g := by
  cases code with
  | nil => intro t h; rw [callees] at h; cases h
  | cons i rest =>
    rw [checkInstructions_cons] at ok
    obtain ⟨one, first, ok⟩ := ok_bind ok
    obtain ⟨_, more, _⟩ := ok_bind ok
    have ih := checked_calls more
    by_cases f : flat i = true
    · rw [callees_flat f]; exact ih
    cases i with
    | call t =>
      rw [callees]
      intro u h
      rcases List.mem_cons.mp h with rfl | h
      · rw [checkInstruction] at first
        split at first
        · next g found => exact ⟨g, found⟩
        · cases first
      · exact ih u h
    | block l b | loop l b =>
      rw [checkInstruction] at first
      obtain ⟨_, inner, _⟩ := ok_bind first
      have here := checked_calls inner
      rw [callees]
      intro u h
      rcases List.mem_append.mp h with h | h
      · exact here u h
      · exact ih u h
    | ifElse a b =>
      rw [checkInstruction] at first
      obtain ⟨_, _, first⟩ := ok_bind first
      obtain ⟨_, inner, first⟩ := ok_bind first
      obtain ⟨_, inner', _⟩ := ok_bind first
      rw [callees]
      intro u h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact checked_calls inner u h
        · exact checked_calls inner' u h
      · exact ih u h
    | _ => exact absurd rfl f
termination_by sizeOf code

theorem localKind?_validationContext_ren (m : Mod) (ρ : Name → Name) (f : Fir.Wasm.Function)
    (v : FVarId) :
    (validationContext (renMod m ρ).checkIndex (renMod m ρ) (renFun ρ f)).localKind? (binaryLocalName v) =
      (validationContext m.checkIndex m f).localKind? v := by
  have hStep : ∀ (xs : List (FVarId × AbiKind))
      (t1 t2 : Std.HashMap Name AbiKind),
      (∀ u : FVarId, t2[(binaryLocalName u).name]? = t1[u.name]?) →
      ((xs.map renLocalBind).foldl (fun t p => t.insert p.1.name p.2) t2)[(binaryLocalName v).name]? =
      (xs.foldl (fun t p => t.insert p.1.name p.2) t1)[v.name]? := by
    intro xs
    induction xs with
    | nil => intro t1 t2 h; exact h v
    | cons p rest ih =>
        intro t1 t2 h
        simp only [List.map_cons, List.foldl_cons, renLocalBind]
        apply ih
        intro u
        rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, binaryLocalName_name_beq]
        cases (p.1.name == u.name) <;> simp [h u]
  simp only [CheckContext.localKind?, validationContext, renFun, ← Array.foldl_toList,
    Array.toList_append, Array.toList_map, ← List.map_append]
  exact hStep (f.params.toList ++ f.locals.toList) _ _ (fun _ => by simp)

theorem validFunction_ren {m : Mod} (A : Apart m ρ) (ok : validateModule m = .ok ()) {f : Fir.Wasm.Function}
    (one : validateFunction m f = .ok ()) : validateFunction (renMod m ρ) (renFun ρ f) = .ok () := by
  obtain ⟨locals, labels, flow, checked, none_, results⟩ := validateFunction_facts one
  have calls : ∀ t ∈ callees f.body, ∃ k, callIndex? m t = some k := by
    intro t h
    obtain ⟨g, sig⟩ := checked_calls checked t h
    exact resolved_of_signature ((checkIndex_signature m t).symm.trans sig)
  have globals : (renMod m ρ).globalKinds = m.globalKinds := by
    unfold Module.globalKinds
    rw [cacheKinds_ren A (initializers_known ok)]; rfl
  have L : Alike ρ (fun t => ∃ k, callIndex? m t = some k) (validationContext m.checkIndex m f)
      (validationContext (renMod m ρ).checkIndex (renMod m ρ) (renFun ρ f)) := by
    refine ⟨fun t h => ?_, globals, rfl, localKind?_validationContext_ren m ρ f, rfl, rfl⟩
    obtain ⟨k, found⟩ := h
    change (renMod m ρ).checkIndex.callSignature? _ = m.checkIndex.callSignature? _
    rw [checkIndex_signature, checkIndex_signature]; exact signature_ren A found
  have same := check_opt L (some []) f.body calls
  rw [checked] at same
  have checked' : checkInstructions (validationContext (renMod m ρ).checkIndex (renMod m ρ) (renFun ρ f))
      (some []) (renCode ρ f.body) = .ok flow := by
    revert same
    generalize checkInstructions _ _ (renCode ρ f.body) = x
    intro same
    cases x <;> cases same; rfl
  have locals' : (((renFun ρ f).params ++ (renFun ρ f).locals).map (·.fst)).toList.Nodup := by
    have hEq : (((renFun ρ f).params ++ (renFun ρ f).locals).map (·.fst)).toList =
        ((f.params ++ f.locals).map (·.fst)).toList.map binaryLocalName := by
      simp [renFun, renLocalBind, Array.toList_append, Array.toList_map, List.map_append,
        List.map_map, Function.comp_def]
    rw [hEq]
    exact nodup_map locals fun _ _ _ _ h => binaryLocalName_inj h
  refine validateFunction_ok_of_nodup _ _ locals' ?_ flow checked' (by rw [none_]; rfl) results
  change (collectLabels (renCode ρ f.body)).Nodup
  rw [labels_ren]; exact labels

/-- The checker accepts the renamed module. -/
theorem valid_ren {m : Mod} (S : Separate m ρ) (ok : validateModule m = .ok ()) :
    validateModule (renMod m ρ) = .ok () := by
  have globals : shapeGlobals (renMod m ρ) = .ok () := (valid_shape ok).2.2.2.2.2
  have shape : validateModuleShapeWithIndex (renMod m ρ).checkIndex (renMod m ρ) = .ok () := by
    have hImp : shapeImportsWith (renMod m ρ).checkIndex (renMod m ρ) = .ok () :=
      imports_ren S.toApart ok
    rw [shape_eq, names_ren S ok, hImp, exports_ren S.toApart ok, memory_ren S ok,
      data_ren S.toApart ok, globals]; rfl
  have all : (renMod m ρ).functions.forM (validateFunction (renMod m ρ)) = .ok () := by
    refine forM_ok_of_all _ _ fun f h => ?_
    rw [renMod_eq] at h; dsimp only at h
    rw [Array.toList_map] at h
    obtain ⟨g, mem, rfl⟩ := List.mem_map.mp h
    exact validFunction_ren S.toApart ok (validateFunction_ok_of_validateModule m g ok mem)
  change (do validateModuleShapeWithIndex (renMod m ρ).checkIndex (renMod m ρ)
             validateLazyCacheInitializers (renMod m ρ)
             (renMod m ρ).functions.forM (validateFunction (renMod m ρ))) = .ok ()
  rw [shape, lazy_ren S.toApart ok, all]; rfl

/-- `Separate` is the exact condition. -/
theorem valid_iff {m : Mod} (fixed : ∀ n ∈ externals m, ρ n = n) (ok : validateModule m = .ok ()) :
    validateModule (renMod m ρ) = .ok () ↔ Separate m ρ := by
  refine ⟨fun h => { apart_of_valid fixed h with dispatch := ?_, memory := ?_ }, fun S => valid_ren S ok⟩
  · have d := ((names_iff _).mp (valid_shape h).1).2.1
    rw [renMod_eq] at d; dsimp only at d
    rwa [Array.toList_map] at d
  · intro mem e at_ name
    have d := (((memory_iff _).mp (valid_shape h).2.2.2.1).1 mem at_).2.2 e name
    rw [renMod_eq] at d; dsimp only at d
    rwa [Array.any_map] at d

/-- The translated module, from the translated functions. -/
def moduleOf (m : Mod) (spell : Name → String) (fs : List Wasm.Function) : Wasm.Module where
  funcs := fs
  imports := m.imports.toList.map importDecl
  memory := m.memory.map fun memory =>
    { pagesMin := memory.pagesMin, pagesMax := memory.pagesMax, data := m.dataSegments.toList.map dataSegment }
  memoryExports := m.memory.toList.filterMap fun memory => memory.exportName.map fun name => (name, 0)
  globals := globalDecls m
  exports := exportsAs m spell

theorem adapt_iff (m : Mod) (spell : Name → String) (w : Wasm.Module) :
    (∃ a, adapt m spell = .ok a ∧ a.wasmModule = w) ↔ validateModule m = .ok () ∧
      ∃ fs, m.functions.toList.mapM (FirTalos.function m) = .ok fs ∧ w = moduleOf m spell fs ∧ w.validate = .ok () := by
  have unfold_ : adapt m spell = (do
      match validateModule m with
      | .ok _ => pure ()
      | .error error => throw (.invalidModule error)
      let fs ← m.functions.toList.mapM (FirTalos.function m)
      match (moduleOf m spell fs).validate with
      | .ok _ => pure ()
      | .error message => throw (.targetValidation message)
      return ⟨moduleOf m spell fs, ⟨m.imports.map (FunctionOrigin.import ·.key) ++
        m.functions.map (FunctionOrigin.definition ·.name)⟩⟩) := rfl
  rw [unfold_]
  cases validateModule m with
  | error => constructor
             · rintro ⟨_, h, _⟩; cases h
             · rintro ⟨h, _⟩; cases h
  | ok u =>
    cases u
    cases m.functions.toList.mapM (FirTalos.function m) with
    | error => constructor
               · rintro ⟨_, h, _⟩; cases h
               · rintro ⟨_, _, h, _⟩; cases h
    | ok fs =>
      simp only [bind, Except.bind, pure, Except.pure]
      cases h : (moduleOf m spell fs).validate with
      | error =>
        constructor
        · rintro ⟨_, h, _⟩; cases h
        · rintro ⟨_, _, h', rfl, v⟩; cases h'; rw [h] at v; cases v
      | ok u =>
        cases u
        constructor
        · rintro ⟨_, h', rfl⟩; cases h'; exact ⟨trivial, fs, rfl, rfl, h⟩
        · rintro ⟨_, _, h', rfl, _⟩; cases h'; exact ⟨_, rfl, rfl⟩

/-- The translation of the renamed module exists, for a spelling that gives an
export the name that it had. It is the same module. -/
theorem adapt_ok {m : Mod} (S : Separate m ρ) {spell spell' : Name → String} {a : AdaptedModule}
    (ok : adapt m spell = .ok a) (names : ∀ n ∈ m.exports.toList, spell' (ρ n) = spell n) :
    ∃ b, adapt (renMod m ρ) spell' = .ok b ∧ b.wasmModule = a.wasmModule := by
  obtain ⟨valid, fs, bodies, eq, fine⟩ := (adapt_iff m spell _).mp ⟨a, ok, rfl⟩
  refine (adapt_iff _ _ _).mpr ⟨valid_ren S valid, fs, ?_, ?_, fine⟩
  · have fns : (renMod m ρ).functions.toList = m.functions.toList.map (renFun ρ) := by rw [renMod_eq]; simp
    rw [fns]; exact mapM_ren (fun f g => function_ren S.toApart valid) bodies
  · have imports : (renMod m ρ).imports.toList.map importDecl = m.imports.toList.map importDecl := by
      rw [renMod_eq]; dsimp only
      rw [Array.toList_map, List.map_map]
      exact List.map_congr_left fun i _ => (renImport_wire ρ i).1
    have known := (valid_names valid).2.2.2
    have exports : exportsAs (renMod m ρ) spell' = exportsAs m spell := by
      rw [exportsAs_ren S.toApart known]
      unfold exportsAs
      generalize m.exports.toList = l at names
      induction l with
      | nil => rfl
      | cons n l ih =>
        rw [List.filterMap_cons, List.filterMap_cons, ih fun n h => names n (List.mem_cons_of_mem _ h)]
        rw [Function.comp_apply, names n List.mem_cons_self]
    rw [eq]; unfold moduleOf
    rw [imports, globals_ren S.toApart valid, exports]; rfl

end

section
open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit FirTalos.Correctness

open Fir.Wasm.Emit.BinaryNames (operation)

attribute [local instance] keyBEq keyHash

variable {ρ : Name → Name}

/-! ### When the pass keeps the names apart -/

/-- An operation without a name. -/
def nameless : RuntimeOp → Bool
  | .cacheSet .. | .partialApply .. | .closureMatches .. | .closureProj .. => false
  | _ => true

theorem renOp_nameless {op : RuntimeOp} (h : nameless op = true) : renOp ρ op = op := by
  cases op <;> first | rfl | cases h

/-- The name that an operation mentions. -/
def nameOf? : RuntimeOp → Option Name
  | .cacheSet n _ | .partialApply n .. | .closureMatches n .. | .closureProj n .. => some n
  | _ => none

/-- Every name that an import or the closure table mentions is a function of the module. -/
structure Known (m : Mod) : Prop where
  imports : ∀ i ∈ m.imports.toList, ∀ op n, i.key = .runtime op → nameOf? op = some n → n ∈ externals m ++ defined m
  dispatch : ∀ n ∈ m.closureDispatch.toList, n ∈ externals m ++ defined m

/-- No imported function has the name that the pass gives to a defined function. -/
def Fresh (m : Mod) : Prop := ∀ f ∈ defined m, binaryPlain f = false → binaryName f ∉ externals m

theorem binaryName_injective {a b : Name} (h : binaryName a = binaryName b) : a = b := binaryName_inj (by rw [h])

theorem reference_inj {m : Mod} (ok : validateModule m = .ok ()) (free : Fresh m) {a b : Name}
    (ha : a ∈ externals m ++ defined m) (hb : b ∈ externals m ++ defined m)
    (eq : BinaryNames.reference m a = BinaryNames.reference m b) : a = b := by
  have mixed : ∀ {x y}, x ∈ externals m → y ∈ defined m → BinaryNames.reference m x = BinaryNames.reference m y → x = y := by
    intro x y hx hy eq
    rw [reference_external ok x hx, reference_defined hy] at eq
    cases plain : binaryPlain y with
    | true => rw [eq, binaryName, ite_eq_left plain]
    | false => exact absurd (eq ▸ hx) (free y hy plain)
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · rwa [reference_external ok a ha, reference_external ok b hb] at eq
  · exact mixed ha hb eq
  · exact (mixed hb ha eq.symm).symm
  · rw [reference_defined ha, reference_defined hb] at eq; exact binaryName_injective eq

theorem renOp_inj {P : Name → Prop} (inj : ∀ a b, P a → P b → ρ a = ρ b → a = b) {a b : RuntimeOp}
    (ha : ∀ n, nameOf? a = some n → P n) (hb : ∀ n, nameOf? b = some n → P n) (eq : renOp ρ a = renOp ρ b) : a = b := by
  have back : ∀ op, nameless op = true ∨ ∃ n, nameOf? op = some n := by intro op; cases op <;> simp [nameless, nameOf?]
  have same : nameless (renOp ρ a) = nameless a ∧ nameless (renOp ρ b) = nameless b := by
    constructor
    · cases a <;> rfl
    · cases b <;> rfl
  by_cases pa : nameless a = true
  · have pb : nameless b = true := by rw [← same.2, ← eq, same.1]; exact pa
    rwa [renOp_nameless pa, renOp_nameless pb] at eq
  · have pb : ¬ nameless b = true := by rw [← same.2, ← eq, same.1]; exact pa
    cases a <;> try exact absurd rfl pa
    all_goals cases b <;> try exact absurd rfl pb
    all_goals simp only [renOp, BinaryNames.operation, reduceCtorEq, RuntimeOp.cacheSet.injEq, RuntimeOp.partialApply.injEq,
      RuntimeOp.closureMatches.injEq, RuntimeOp.closureProj.injEq] at eq
    all_goals
      have := inj _ _ (ha _ rfl) (hb _ rfl) eq.1
      simp_all

/-- For a module whose names are all known, the only danger is an imported function. -/
theorem separate_iff {m : Mod} (ok : validateModule m = .ok ()) (known : Known m) (memory : m.memory = none) :
    Separate m (BinaryNames.reference m) ↔ Fresh m := by
  constructor
  · intro S f hf _ ext
    refine (List.nodup_append.mp S.names).2.2 _ ext _ (List.mem_map_of_mem hf) ?_
    rw [reference_defined hf]
  · intro free
    have inj : ∀ a b, a ∈ externals m ++ defined m → b ∈ externals m ++ defined m →
        BinaryNames.reference m a = BinaryNames.reference m b → a = b := fun a b ha hb => reference_inj ok free ha hb
    obtain ⟨keys, names, _⟩ := valid_names ok
    refine { fixed := reference_external ok, names := ?_, keys := ?_, dispatch := ?_, memory := ?_ }
    · have := nodup_map names fun a ha b hb => inj a b ha hb
      rw [List.map_append] at this
      rwa [(List.map_congr_left (reference_external ok)).trans (List.map_id' _)] at this
    · have eq : (m.imports.toList.map fun i => (renImport (BinaryNames.reference m) i).key) =
          (m.imports.toList.map (·.key)).map fun k => match k with
            | .runtime op => .runtime (renOp (BinaryNames.reference m) op) | .external n => .external n := by
        rw [List.map_map]; exact List.map_congr_left fun i _ => renImport_key i
      rw [eq]
      refine nodup_map keys fun a ha b hb eq => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      cases ki : i.key with
      | external => rw [ki] at eq; cases kj : j.key with
        | external => rw [kj] at eq; exact eq
        | runtime => rw [kj] at eq; cases eq
      | runtime => rw [ki] at eq; cases kj : j.key with
        | external => rw [kj] at eq; cases eq
        | runtime =>
          rw [kj] at eq
          rw [renOp_inj (P := (· ∈ externals m ++ defined m)) inj (known.imports i hi _ · ki) (known.imports j hj _ · kj)
            (ImportKey.runtime.inj eq)]
    · exact nodup_map ((names_iff m).mp (valid_shape ok).1).2.1 fun a ha b hb =>
        inj a b (known.dispatch a ha) (known.dispatch b hb)
    · intro mem e at_; rw [memory] at at_; cases at_

/-- The checker accepts the result of the pass exactly when the names stay apart. -/
theorem prepare_valid_iff {m : Mod} (ok : validateModule m = .ok ()) :
    validateModule (BinaryNames.prepare m) = .ok () ↔ Separate m (BinaryNames.reference m) := by
  rw [prepare_eq]; exact valid_iff (reference_external ok) ok

/-! ### The translation of the renamed module -/

/-- Two modules of the wire format that differ in the names of their exports. -/
theorem prepare_adapt {m : Mod} {spell spell' : Name → String} {a b : AdaptedModule} (ok : adapt m spell = .ok a)
    (ok' : adapt (BinaryNames.prepare m) spell' = .ok b) :
    b.wasmModule = { a.wasmModule with exports := exportsAs m (spell' ∘ BinaryNames.reference m) } := by
  rw [prepare_eq] at ok'
  exact adapt_ren (reference_external (adapt_source_valid ok)) ok ok'

/-- The spelling that makes the exports equal too. -/
noncomputable def respell (m : Mod) (spell : Name → String) (n : Name) : String :=
  open Classical in if h : ∃ e ∈ m.exports.toList, binaryName e = n then spell h.choose else ""

theorem respell_binaryName {m : Mod} (spell : Name → String) {e : Name} (h : e ∈ m.exports.toList) :
    respell m spell (binaryName e) = spell e := by
  have ex : ∃ e' ∈ m.exports.toList, binaryName e' = binaryName e := ⟨e, h, rfl⟩
  unfold respell
  rw [dite_eq_left ex, binaryName_injective ex.choose_spec.2]

/-- The renamed module translates to the same module, for every spelling that follows the renaming. -/
theorem prepare_adapt_ok {m : Mod} (S : Separate m (BinaryNames.reference m)) {spell spell' : Name → String}
    {a : AdaptedModule} (ok : adapt m spell = .ok a) (names : ∀ e ∈ m.exports.toList, spell' (binaryName e) = spell e) :
    ∃ b, adapt (BinaryNames.prepare m) spell' = .ok b ∧ b.wasmModule = a.wasmModule := by
  rw [prepare_eq]
  refine adapt_ok S ok fun e h => ?_
  rw [reference_defined ((valid_names (adapt_source_valid ok)).2.2.2 e h)]; exact names e h

end

end FirTalos.Renaming

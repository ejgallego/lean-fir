import FirTalos.TailCallRefinementStatic
import Fir.Wasm.Emit.BinaryNames
import Fir.Wasm.RuntimeOpLaws

/-!
# The renaming of functions, on one module

`BinaryNames.prepare` applies one map of names to a module (`prepare_eq`). This
file says when the map keeps names apart (`Apart`). Then a call has the same
index and the same signature, and simple instructions have the same types.
-/

set_option autoImplicit false

namespace FirTalos.Renaming

open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit

private theorem key_lawful (a b : ImportKey) : (a == b) = true ↔ a = b := by
  cases a with
  | runtime a =>
    cases b with
    | runtime b => exact ⟨fun h => congrArg _ (eq_of_beq (α := RuntimeOp) h), fun h => (by cases h; exact beq_self_eq_true a)⟩
    | external b => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | external a =>
    cases b with
    | runtime b => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | external b => exact ⟨fun h => congrArg _ (eq_of_beq (α := Name) h), fun h => (by cases h; exact beq_self_eq_true a)⟩

theorem keyBEq : LawfulBEq ImportKey where
  eq_of_beq h := (key_lawful _ _).mp h
  rfl := (key_lawful _ _).mpr rfl

attribute [local instance] keyBEq

theorem keyHash : LawfulHashable ImportKey where
  hash_eq _ _ h := by rw [eq_of_beq h]

abbrev Mod := Fir.Wasm.Module
abbrev Instr := Fir.Wasm.Instruction
abbrev Code := List Instr

open private BinaryNames.operation BinaryNames.instructions BinaryNames.rewrite BinaryNames.table
  BinaryNames.table_reference BinaryNames.instructionsLocalsPlain BinaryNames.functionLocalsPlain
  from Fir.Wasm.Emit.BinaryNames
open private checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical
  from Fir.Wasm.Validate

abbrev renOp := BinaryNames.operation
abbrev renCode := BinaryNames.instructions
abbrev renMod := BinaryNames.rewrite

/-- The callee of a call under a renaming. -/
def renTarget (ρ : Name → Name) : CallTarget → CallTarget
  | .declaration n => .declaration (ρ n)
  | .runtime op => .runtime (renOp ρ op)

/-- One instruction under a renaming. -/
def renInstr (ρ : Name → Name) : Instr → Instr
  | .localGet v => .localGet (binaryLocalName v)
  | .localGetObject v => .localGetObject (binaryLocalName v)
  | .localSet v => .localSet (binaryLocalName v)
  | .call t => .call (renTarget ρ t)
  | .block l b => .block l (renCode ρ b)
  | .loop l b => .loop l (renCode ρ b)
  | .ifElse a b => .ifElse (renCode ρ a) (renCode ρ b)
  | i => i

theorem renCode_nil (ρ : Name → Name) : renCode ρ [] = [] := by
  rw [renCode, BinaryNames.instructions.eq_def]

theorem renCode_cons (ρ : Name → Name) (i : Instr) (c : Code) :
    renCode ρ (i :: c) = renInstr ρ i :: renCode ρ c := by
  rw [renCode, BinaryNames.instructions.eq_def]
  cases i with
  | localGet _ | localGetObject _ | localSet _ => rfl
  | call t => cases t <;> rfl
  | _ => rfl

theorem renCode_id (ρ : Name → Name) (h : ∀ n, ρ n = n) (c : Code)
    (hp : BinaryNames.instructionsLocalsPlain c = true) : renCode ρ c = c := by
  have op : ∀ op, renOp ρ op = op := by intro op; cases op <;> simp [renOp, BinaryNames.operation, h]
  cases c with
  | nil => exact renCode_nil ρ
  | cons i c =>
    rw [BinaryNames.instructionsLocalsPlain.eq_def] at hp
    cases i with
    | localGet v =>
      simp only [Bool.and_eq_true] at hp
      rw [renCode_cons, renInstr, binaryLocalName_eq_self hp.1, renCode_id ρ h c hp.2]
    | localGetObject v =>
      simp only [Bool.and_eq_true] at hp
      rw [renCode_cons, renInstr, binaryLocalName_eq_self hp.1, renCode_id ρ h c hp.2]
    | localSet v =>
      simp only [Bool.and_eq_true] at hp
      rw [renCode_cons, renInstr, binaryLocalName_eq_self hp.1, renCode_id ρ h c hp.2]
    | call t =>
      rw [renCode_cons, renCode_id ρ h c hp]
      cases t <;> simp [renInstr, renTarget, h, op]
    | block l b | loop l b =>
      simp only [Bool.and_eq_true] at hp
      rw [renCode_cons, renInstr, renCode_id ρ h b hp.1, renCode_id ρ h c hp.2]
    | ifElse a b =>
      simp only [Bool.and_eq_true] at hp
      rw [renCode_cons, renInstr, renCode_id ρ h a hp.1.1, renCode_id ρ h b hp.1.2,
        renCode_id ρ h c hp.2]
    | _ =>
      rw [renCode_cons, renCode_id ρ h c hp]; rfl
termination_by sizeOf c

/-- Map a local or parameter binding through `binaryLocalName`. -/
def renLocalBind (p : FVarId × AbiKind) : FVarId × AbiKind :=
  (binaryLocalName p.1, p.2)

theorem binaryLocalName_name_beq (a b : FVarId) :
    ((binaryLocalName a).name == (binaryLocalName b).name) = (a.name == b.name) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro hEq
    have hF : binaryLocalName a = binaryLocalName b := by
      cases ha : binaryLocalName a; cases hb : binaryLocalName b
      rw [ha, hb] at hEq; dsimp only at hEq; rw [hEq]
    exact congrArg FVarId.name (binaryLocalName_inj hF)
  · intro hEq
    have hF : a = b := by cases a; cases b; dsimp only at hEq; rw [hEq]
    rw [hF]

theorem findLocalKind?_ren (xs : Fir.Wasm.LocalKinds) (v : FVarId) :
    Fir.Wasm.findLocalKind? (xs.map renLocalBind) (binaryLocalName v) =
      Fir.Wasm.findLocalKind? xs v := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, Fir.Wasm.findLocalKind?, renLocalBind, Fir.Wasm.sameFVar,
      binaryLocalName_name_beq]
    split <;> simp [ih]

/-- One function under a renaming. -/
def renFun (ρ : Name → Name) (f : Fir.Wasm.Function) : Fir.Wasm.Function :=
  { f with
    name := ρ f.name
    params := f.params.map renLocalBind
    locals := f.locals.map renLocalBind
    body := renCode ρ f.body }

theorem renFun_signature (ρ : Name → Name) (f : Fir.Wasm.Function) :
    (renFun ρ f).signature = f.signature := by
  simp [renFun, renLocalBind, Fir.Wasm.Function.signature, Array.map_map, Function.comp_def]

/-- One import under a renaming. The wire names stay. -/
def renImport (ρ : Name → Name) (i : Import) : Import :=
  match i.key with
  | .runtime op => { i with key := .runtime (renOp ρ op) }
  | .external _ => i

theorem renMod_eq (m : Mod) (ρ : Name → Name) : renMod m ρ =
    { m with
      functions := m.functions.map (renFun ρ)
      exports := m.exports.map ρ
      initializers := m.initializers.map ρ
      closureDispatch := m.closureDispatch.map ρ
      runtimeOperations := m.runtimeOperations.map (renOp ρ)
      imports := m.imports.map (renImport ρ) } := rfl

/-- The pass is one renaming, also when it has nothing to rename. -/
theorem prepare_eq (m : Mod) : BinaryNames.prepare m = renMod m (BinaryNames.reference m) := by
  have same : (fun n => ((BinaryNames.table m)[n]?).getD n) = BinaryNames.reference m :=
    funext (BinaryNames.table_reference m)
  unfold BinaryNames.prepare
  dsimp only
  split
  · rename_i fast
    have ⟨empty, plainFns⟩ := Bool.and_eq_true _ _ |>.mp fast
    have id_ : ∀ n, BinaryNames.reference m n = n := by
      intro n
      rw [← BinaryNames.table_reference, Std.HashMap.getElem?_of_isEmpty empty]; rfl
    have op : ∀ op, renOp (BinaryNames.reference m) op = op := by
      intro op; cases op <;> simp [renOp, BinaryNames.operation, id_]
    have fn : ∀ f ∈ m.functions, renFun (BinaryNames.reference m) f = f := by
      intro f hf
      have hF := Array.all_eq_true'.mp plainFns f hf
      unfold BinaryNames.functionLocalsPlain at hF
      simp only [Bool.and_eq_true] at hF
      have hP : f.params.map renLocalBind = f.params := by
        apply Array.ext'
        rw [Array.toList_map]
        refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
        simp only [renLocalBind, id,
          binaryLocalName_eq_self (Array.all_eq_true'.mp hF.1.1 p (Array.mem_toList_iff.mp hp))]
      have hL : f.locals.map renLocalBind = f.locals := by
        apply Array.ext'
        rw [Array.toList_map]
        refine (List.map_congr_left fun l hl => ?_).trans (List.map_id _)
        simp only [renLocalBind, id,
          binaryLocalName_eq_self (Array.all_eq_true'.mp hF.1.2 l (Array.mem_toList_iff.mp hl))]
      cases f with
      | mk name params results locals body =>
        simp only [renFun, id_, hP, hL, renCode_id _ id_ _ hF.2]
    have fnsEq : m.functions.map (renFun (BinaryNames.reference m)) = m.functions := by
      apply Array.ext'
      rw [Array.toList_map]
      exact (List.map_congr_left fun f hf => fn f (Array.mem_toList_iff.mp hf)).trans (List.map_id _)
    have im : renImport (BinaryNames.reference m) = id := by
      funext i; unfold renImport; split
      · next h => rw [op, ← h]; rfl
      · rfl
    have nm : BinaryNames.reference m = id := funext id_
    have opf : renOp id = id := by rw [← nm]; exact funext op
    rw [renMod_eq, fnsEq, im, nm, opf]
    simp
  · rw [same]

theorem renOp_signature (ρ : Name → Name) (op : RuntimeOp) : (renOp ρ op).signature = op.signature := by
  cases op <;> rfl

theorem renImport_declaration (ρ : Name → Name) (i : Import) :
    (renImport ρ i).declaration? = i.declaration? := by
  unfold renImport; split <;> simp_all [Import.declaration?]

theorem renImport_operation (ρ : Name → Name) (i : Import) :
    (renImport ρ i).operation? = i.operation?.map (renOp ρ) := by
  unfold renImport; split <;> simp_all [Import.operation?]

theorem renImport_wire (ρ : Name → Name) (i : Import) :
    importDecl (renImport ρ i) = importDecl i ∧ (renImport ρ i).signature = i.signature ∧
      (renImport ρ i).externalTypes? = i.externalTypes? ∧
      (renImport ρ i).moduleName = i.moduleName ∧ (renImport ρ i).itemName = i.itemName := by
  unfold renImport; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The names of the functions that a module imports. -/
def externals (m : Mod) : List Name := m.imports.toList.filterMap (·.declaration?)
/-- The names of the functions that a module defines. -/
def defined (m : Mod) : List Name := m.functions.toList.map (·.name)

/-- The renaming does not merge two things that a call can name. -/
structure Apart (m : Mod) (ρ : Name → Name) : Prop where
  fixed : ∀ n ∈ externals m, ρ n = n
  names : (externals m ++ (defined m).map ρ).Nodup
  keys : (m.imports.toList.map fun i => (renImport ρ i).key).Nodup

theorem findIdx_unique {α β : Type} [BEq β] [LawfulBEq β] (xs : Array α) (key : α → β)
    (unique : (xs.toList.map key).Nodup) (i : Nat) (lt : i < xs.size) :
    xs.findIdx? (fun x => key x == key xs[i]) = some i := by
  rw [Array.findIdx?_eq_some_iff_getElem]
  refine ⟨lt, by simp, fun j jlt => ?_⟩
  intro same
  have := (List.nodup_iff_eq_of_getElem_eq.mp unique) j i (by simp; omega) (by simpa using lt)
    (by simpa using same)
  omega

theorem mem_externals {m : Mod} {n : Name} : n ∈ externals m ↔ ∃ i ∈ m.imports, i.declaration? = some n := by
  simp [externals]

theorem noImport_iff {m : Mod} {n : Name} :
    m.imports.findIdx? (fun i => i.declaration? == some n) = none ↔ n ∉ externals m := by
  rw [Array.findIdx?_eq_none_iff, mem_externals]
  constructor
  · rintro h ⟨i, mem, eq⟩; simpa [eq] using h i mem
  · intro h i mem; simpa using fun eq => h ⟨i, mem, eq⟩

/-- A resolved call keeps its index. -/
theorem callIndex_ren {m : Mod} {ρ : Name → Name} (A : Apart m ρ) {t : CallTarget} {k : Nat}
    (found : callIndex? m t = some k) :
    callIndex? (renMod m ρ) (renTarget ρ t) = some k := by
  cases t with
  | runtime op =>
    simp only [callIndex?, findImportTarget?, renTarget, renMod_eq] at found ⊢
    obtain ⟨lt, hit, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have hit : m.imports[k].operation? = some op := by simpa using hit
    have key : (renImport ρ m.imports[k]).key = .runtime (renOp ρ op) := by
      have h := renImport_operation ρ m.imports[k]
      rw [hit] at h
      unfold Import.operation? at h
      split at h
      · next h' => rw [h']; simpa using h
      · cases h
    have at_ := findIdx_unique m.imports (fun i => (renImport ρ i).key) A.keys k lt
    rw [key] at at_
    rw [← at_]
    refine TailCallRefinement.findIdx_map_eq _ _ _ _ fun i => ?_
    unfold Import.operation?
    cases (renImport ρ i).key <;> rfl
  | declaration n =>
    simp only [callIndex?, findImportTarget?, findFunctionTarget?, renTarget, renMod_eq] at found ⊢
    have imports : ∀ n', (m.imports.map (renImport ρ)).findIdx? (fun i => i.declaration? == some n') =
        m.imports.findIdx? (fun i => i.declaration? == some n') := fun n' =>
      TailCallRefinement.findIdx_map_eq _ _ _ _ fun i => by rw [renImport_declaration]
    rw [imports, Array.size_map]
    cases here : m.imports.findIdx? (fun i => i.declaration? == some n) with
    | some j =>
      have ext : n ∈ externals m := by
        apply Classical.byContradiction; intro no
        rw [noImport_iff.mpr no] at here; cases here
      rw [A.fixed n ext, here]
      rw [here] at found; exact found
    | none =>
      rw [here] at found
      change (m.functions.findIdx? (·.name == n)).map (m.imports.size + ·) = some k at found
      obtain ⟨j, at_, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨lt, hit, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp at_
      have hit : m.functions[j].name = n := by simpa using hit
      have mem : ρ n ∈ (defined m).map ρ :=
        List.mem_map_of_mem (List.mem_map.mpr ⟨_, by simp, hit⟩)
      have apart := List.nodup_append.mp A.names
      have none_ : m.imports.findIdx? (fun i => i.declaration? == some (ρ n)) = none :=
        noImport_iff.mpr fun ext => apart.2.2 _ ext _ mem rfl
      rw [none_]
      refine Option.map_eq_some_iff.mpr ⟨j, ?_, rfl⟩
      have uniq := findIdx_unique m.functions (fun f => ρ f.name)
        (by simpa [defined, Function.comp_def] using apart.2.1) j lt
      rw [hit] at uniq
      rw [← uniq]
      exact TailCallRefinement.findIdx_map_eq _ _ _ _ fun f => rfl

theorem renTarget_runtime (ρ : Name → Name) (op : RuntimeOp) :
    renTarget ρ (.runtime op) = .runtime (renOp ρ op) := rfl

theorem signature_runtime {m : Mod} {op : RuntimeOp} {k : Nat} (found : callIndex? m (.runtime op) = some k) :
    m.callSignature? (.runtime op) = some op.signature := by
  obtain ⟨lt, hit, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  have key : m.imports[k].key = .runtime op := by
    have hit : m.imports[k].operation? = some op := by simpa using hit
    unfold Import.operation? at hit; split at hit
    · next h => cases hit; exact h
    · cases hit
  refine ite_eq_left (Array.any_eq_true.mpr ⟨k, lt, ?_⟩)
  rw [key]; exact (key_lawful _ _).mpr rfl

/-- The signature of the import or function with index `k`. -/
def signatureAt (m : Mod) (k : Nat) : Option Signature :=
  if k < m.imports.size then (m.imports[k]?).map (·.signature)
  else (m.functions[k - m.imports.size]?).map (·.signature)

theorem signature_declaration {m : Mod} {n : Name} {k : Nat} (found : callIndex? m (.declaration n) = some k) :
    m.callSignature? (.declaration n) = signatureAt m k := by
  simp only [Module.callSignature?, Array.find?_eq_bind_findIdx?_getElem?]
  simp only [callIndex?, findImportTarget?, findFunctionTarget?] at found
  cases here : m.imports.findIdx? (fun i => i.declaration? == some n) with
  | some j =>
    rw [here] at found; cases found
    have lt := (Array.findIdx?_eq_some_iff_getElem.mp here).1
    simp [signatureAt, lt]
  | none =>
    rw [here] at found
    change (m.functions.findIdx? (·.name == n)).map (m.imports.size + ·) = some k at found
    obtain ⟨j, at_, rfl⟩ := Option.map_eq_some_iff.mp found
    simp [signatureAt, at_]

theorem signatureAt_ren (m : Mod) (ρ : Name → Name) (k : Nat) :
    signatureAt (renMod m ρ) k = signatureAt m k := by
  simp only [signatureAt, renMod_eq, Array.size_map, Array.getElem?_map, Option.map_map]
  have i : (fun i : Import => i.signature) ∘ renImport ρ = fun i => i.signature :=
    funext fun i => (renImport_wire ρ i).2.1
  have f : (fun f : Fir.Wasm.Function => f.signature) ∘ renFun ρ = fun f => f.signature :=
    funext fun f => renFun_signature ρ f
  rw [i, f]

/-- A resolved call keeps its signature. -/
theorem signature_ren {m : Mod} {ρ : Name → Name} (A : Apart m ρ) {t : CallTarget} {k : Nat}
    (found : callIndex? m t = some k) :
    (renMod m ρ).callSignature? (renTarget ρ t) = m.callSignature? t := by
  have found' := callIndex_ren A found
  cases t with
  | runtime op =>
    rw [signature_runtime found, renTarget_runtime, signature_runtime found', renOp_signature]
  | declaration n =>
    rw [signature_declaration found, renTarget, signature_declaration found', signatureAt_ren]

theorem resolved_of_signature {m : Mod} {t : CallTarget} {s : Signature} (h : m.callSignature? t = some s) :
    ∃ k, callIndex? m t = some k := by
  cases t with
  | runtime op =>
    simp only [Module.callSignature?] at h
    split at h
    · next any =>
      obtain ⟨i, lt, hit⟩ := Array.any_eq_true.mp any
      have key := (key_lawful _ _).mp hit
      cases found : callIndex? m (.runtime op) with
      | some k => exact ⟨k, rfl⟩
      | none =>
        have := Array.findIdx?_eq_none_iff.mp found _ (Array.getElem_mem lt)
        simp [Import.operation?, key] at this
    · cases h
  | declaration n =>
    simp only [Module.callSignature?, Array.find?_eq_bind_findIdx?_getElem?] at h
    simp only [callIndex?, findImportTarget?, findFunctionTarget?]
    cases here : m.imports.findIdx? (fun i => i.declaration? == some n) with
    | some j => exact ⟨j, rfl⟩
    | none =>
      rw [here] at h
      cases there : m.functions.findIdx? (fun f => f.name == n) with
      | some j => exact ⟨m.imports.size + j, rfl⟩
      | none => rw [there] at h; cases h

/-! ### The checker -/

/-- The callees of some code. -/
def callees : Code → List CallTarget
  | [] => []
  | .call t :: c => t :: callees c
  | .block _ b :: c => callees b ++ callees c
  | .loop _ b :: c => callees b ++ callees c
  | .ifElse a b :: c => callees a ++ callees b ++ callees c
  | _ :: c => callees c
termination_by c => sizeOf c

/-- Two contexts that differ in names only, for calls of `T`. -/
structure Alike (ρ : Name → Name) (T : CallTarget → Prop) (c d : CheckContext) : Prop where
  calls : ∀ t, T t → d.callSignature? (renTarget ρ t) = c.callSignature? t
  globals : d.globalKinds = c.globalKinds
  memory : d.module.memory = c.module.memory
  locals : ∀ x, d.localKind? (binaryLocalName x) = c.localKind? x
  labels : d.labels = c.labels
  results : d.function.results = c.function.results

section
variable {α β : Type}
theorem opt_bind (x : Except SymbolicError α) (f : α → Except SymbolicError β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by cases x <;> rfl
theorem opt_map (x : Except SymbolicError α) (f : α → β) : (f <$> x).toOption = x.toOption.map f := by
  cases x <;> rfl
theorem opt_throw (e : SymbolicError) : (throw e : Except SymbolicError α).toOption = none := rfl
theorem opt_error (e : SymbolicError) : (Except.error e : Except SymbolicError α).toOption = none := rfl
theorem opt_pure (a : α) : (pure a : Except SymbolicError α).toOption = some a := rfl
theorem opt_ite (p : Prop) [Decidable p] (x y : Except SymbolicError α) :
    (if p then x else y).toOption = if p then x.toOption else y.toOption := by split <;> rfl
theorem opt_mapM (x : Option α) (f g : α → Except SymbolicError β) (h : ∀ a, (f a).toOption = (g a).toOption) :
    (x.mapM f).toOption = (x.mapM g).toOption := by
  cases x with
  | none => rfl
  | some a => simp only [Option.mapM_some, opt_map, h]
end

theorem popKinds_opt (a b : Name) (s e : OperandStack) :
    (popKinds a s e).toOption = (popKinds b s e).toOption := by
  simp only [popKinds]; repeat' split
  all_goals rfl

theorem merge_opt (a b : Name) (s e : Option OperandStack) :
    (mergeFallthrough a s e).toOption = (mergeFallthrough b s e).toOption := by
  unfold mergeFallthrough; repeat' split
  all_goals rfl

variable {ρ : Name → Name} {T : CallTarget → Prop} {c d : CheckContext}

theorem unary_opt (s : Option OperandStack) (i : ValueType) (r : AbiKind) :
    (checkUnaryPhysical d s i r).toOption = (checkUnaryPhysical c s i r).toOption := by
  simp only [checkUnaryPhysical, opt_bind]
  congr 1
  refine opt_mapM _ _ _ fun a => ?_
  repeat' split
  all_goals rfl

theorem binary_opt (s : Option OperandStack) (i : ValueType) (r : AbiKind) :
    (checkBinaryPhysical d s i r).toOption = (checkBinaryPhysical c s i r).toOption := by
  simp only [checkBinaryPhysical, opt_bind]
  congr 1
  refine opt_mapM _ _ _ fun a => ?_
  repeat' split
  all_goals rfl

theorem load_opt (L : Alike ρ T c d) (s : Option OperandStack) (r : AbiKind) :
    (checkLoadPhysical d s r).toOption = (checkLoadPhysical c s r).toOption := by
  simp only [checkLoadPhysical, L.memory]
  split
  · simp only [opt_bind]
    congr 1
    refine opt_mapM _ _ _ fun a => ?_
    repeat' split
    all_goals rfl
  · rfl

theorem store_opt (L : Alike ρ T c d) (s : Option OperandStack) (r : AbiKind) :
    (checkStorePhysical d s r).toOption = (checkStorePhysical c s r).toOption := by
  simp only [checkStorePhysical, L.memory]
  split
  · simp only [opt_bind]
    congr 1
    exact opt_mapM _ _ _ fun a => popKinds_opt _ _ _ _
  · rfl

/-- The instructions without code inside them. -/
def flat : Instr → Bool
  | .block .. | .loop .. | .ifElse .. | .call _ => false
  | _ => true

set_option maxHeartbeats 1000000 in
theorem flat_opt (L : Alike ρ T c d) (s : Option OperandStack) (i : Instr) (h : flat i = true) :
    (checkInstruction d s (renInstr ρ i)).toOption = (checkInstruction c s i).toOption := by
  cases i
  case block | loop | ifElse | call => cases h
  case br l =>
    simp only [renInstr, checkInstruction, CheckContext.findLabel?, L.labels]
    split
    · repeat' split
      all_goals rfl
    · rfl
  case ret => simp only [renInstr, checkInstruction, L.results]; repeat' split
              all_goals rfl
  case localGet | localGetObject =>
    simp only [renInstr, checkInstruction, L.locals]; repeat' split
    all_goals rfl
  case localSet =>
    simp only [renInstr, checkInstruction, L.locals]; split
    · simp only [opt_bind]; congr 1; exact opt_mapM _ _ _ fun a => popKinds_opt _ _ _ _
    · rfl
  case globalGet =>
    simp only [renInstr, checkInstruction, L.globals]; repeat' split
    all_goals rfl
  case globalSet =>
    simp only [renInstr, checkInstruction, L.globals]; split
    · split
      · simp only [opt_bind]; congr 1; exact opt_mapM _ _ _ fun a => popKinds_opt _ _ _ _
      · rfl
    · rfl
  case memorySize => simp only [renInstr, checkInstruction, L.memory]; split <;> rfl
  case memoryGrow =>
    simp only [renInstr, checkInstruction, L.memory]; split
    · simp only [opt_bind]; congr 1
      refine opt_mapM _ _ _ fun a => ?_
      simp only [opt_bind]; congr 1; exact popKinds_opt _ _ _ _
    · rfl
  case f32Const | f64Const | unreachable => simp only [renInstr, checkInstruction]
  case i32Eq =>
    simp only [renInstr, checkInstruction, opt_bind]; congr 1
    refine opt_mapM _ _ _ fun a => ?_
    repeat' split
    all_goals rfl
  case i32ReinterpretF32 | i64ReinterpretF64 | f32ReinterpretI32 | f64ReinterpretI64 =>
    simp only [renInstr, checkInstruction]; split
    · simp only [opt_bind]; congr 1
      refine opt_mapM _ _ _ fun a => ?_
      repeat' split
      all_goals rfl
    · rfl
  all_goals simp only [renInstr, checkInstruction]
  all_goals first
    | with_reducible exact unary_opt _ _ _
    | with_reducible exact binary_opt _ _ _
    | with_reducible exact load_opt L _ _
    | with_reducible exact store_opt L _ _
    | (split
       · first
         | with_reducible exact unary_opt _ _ _
         | with_reducible exact load_opt L _ _
         | with_reducible exact store_opt L _ _
         | rfl
       · rfl)

end FirTalos.Renaming

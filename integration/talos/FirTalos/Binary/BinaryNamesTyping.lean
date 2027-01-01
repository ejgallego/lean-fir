module

public import FirTalos.Binary.BinaryNamesCode
import all Fir.Wasm.Validate

/-!
# The translation of renamed code

Renamed code has the same types and the same translation as the original code.
The second part splits the check of the shape of a module in small checks.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Renaming

section
open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit

variable {ρ : Name → Name} {T : CallTarget → Prop}

theorem Alike.nest {c d : CheckContext} (L : Alike ρ T c d) (x : LabelTarget) :
    Alike ρ T { c with labels := x :: c.labels } { d with labels := x :: d.labels } :=
  ⟨L.calls, L.globals, L.memory, L.locals, by simp only [L.labels], L.results⟩

theorem findFVar?_ren {α : Type} (xs : List (FVarId × α)) (v : FVarId) :
    FirTalos.findFVar? (xs.map fun p => (binaryLocalName p.1, p.2)) (binaryLocalName v) =
      FirTalos.findFVar? xs v := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, FirTalos.findFVar?, binaryLocalName_name_beq]
    split <;> simp [ih]

theorem callees_flat {i : Instr} (h : flat i = true) (c : Code) : callees (i :: c) = callees c := by
  cases i <;> first | (rw [callees.eq_def]; done) | cases h

theorem check_opt {c d : CheckContext} (L : Alike ρ T c d) (s : Option OperandStack) (code : Code)
    (h : ∀ t ∈ callees code, T t) :
    (checkInstructions d s (renCode ρ code)).toOption = (checkInstructions c s code).toOption := by
  cases code with
  | nil => rw [renCode_nil]; rfl
  | cons i rest =>
    have one : (checkInstruction d s (renInstr ρ i)).toOption = (checkInstruction c s i).toOption := by
      by_cases f : flat i = true
      · exact flat_opt L s i f
      cases i with
      | call t =>
        have sig := L.calls t (h t (by rw [callees]; exact List.mem_cons_self))
        simp only [renInstr, checkInstruction, sig]
        split
        · simp only [opt_bind]; congr 1
          refine opt_mapM _ _ _ fun a => ?_
          simp only [opt_bind]; congr 1; exact popKinds_opt _ _ _ _
        · rfl
      | block l b =>
        have ih := check_opt (L.nest ⟨l, s⟩) s b fun t m => h t (by rw [callees]; exact List.mem_append_left _ m)
        simp only [renInstr, checkInstruction, opt_bind, ih]
        congr 1; funext flow
        repeat' split
        all_goals rfl
      | loop l b =>
        have ih := check_opt (L.nest ⟨l, s⟩) s b fun t m => h t (by rw [callees]; exact List.mem_append_left _ m)
        simp only [renInstr, checkInstruction, opt_bind, ih]
        congr 1; funext flow
        repeat' split
        all_goals rfl
      | ifElse a b =>
        have iha := fun s => check_opt L s a fun t m => h t (by rw [callees]; simp [m])
        have ihb := fun s => check_opt L s b fun t m => h t (by rw [callees]; simp [m])
        simp only [renInstr, checkInstruction, opt_bind]
        rw [opt_mapM s _ _ fun a => popKinds_opt d.function.name c.function.name a _]
        congr 1; funext inp
        rw [iha]; congr 1; funext x
        rw [ihb]; congr 1; funext y
        rw [merge_opt d.function.name c.function.name]; congr 1; funext z
        repeat' split
        all_goals rfl
      | _ => exact absurd rfl f
    have more : ∀ t ∈ callees rest, T t := fun t m => h t (by
      cases i <;> rw [callees] <;> simp [m])
    rw [renCode_cons, checkInstructions_cons, checkInstructions_cons, opt_bind, opt_bind, one]
    congr 1; funext x
    simp only [opt_bind, check_opt L x.fallthrough rest more]
termination_by sizeOf code

theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Code that the adapter accepts has only calls that resolve. -/
theorem resolved {m : Mod} {f : Fir.Wasm.Function} {L : LabelContext} {code : Code} {p : Wasm.Program}
    (ok : FirTalos.instructions m f L code = .ok p) : ∀ t ∈ callees code, ∃ k, callIndex? m t = some k := by
  cases code with
  | nil => intro t h; rw [callees] at h; cases h
  | cons i rest =>
    rw [FirTalos.instructions] at ok
    obtain ⟨j, one, ok⟩ := ok_bind ok
    obtain ⟨js, more, _⟩ := ok_bind ok
    have ih := resolved more
    by_cases f : flat i = true
    · rw [callees_flat f]; exact ih
    cases i with
    | call t =>
      rw [callees]
      intro u h
      rcases List.mem_cons.mp h with rfl | h
      · rw [FirTalos.instruction] at one
        split at one
        · next k found => exact ⟨k, found⟩
        · cases one
      · exact ih u h
    | block l b | loop l b =>
      rw [FirTalos.instruction] at one
      obtain ⟨q, inner, _⟩ := ok_bind one
      rw [callees]
      intro u h
      rcases List.mem_append.mp h with h | h
      · exact resolved inner u h
      · exact ih u h
    | ifElse a b =>
      rw [FirTalos.instruction] at one
      obtain ⟨q, inner, one⟩ := ok_bind one
      obtain ⟨q', inner', _⟩ := ok_bind one
      rw [callees]
      intro u h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact resolved inner u h
        · exact resolved inner' u h
      · exact ih u h
    | _ => exact absurd rfl f
termination_by sizeOf code

/-- The renamed code has the same translation. -/
theorem instructions_ren {m : Mod} (A : Apart m ρ) {f : Fir.Wasm.Function} {L : LabelContext} {code : Code}
    {p : Wasm.Program} (ok : FirTalos.instructions m f L code = .ok p) :
    FirTalos.instructions (renMod m ρ) (renFun ρ f) L (renCode ρ code) = .ok p := by
  cases code with
  | nil => rw [renCode_nil]; rw [FirTalos.instructions] at ok ⊢; exact ok
  | cons i rest =>
    rw [FirTalos.instructions] at ok
    obtain ⟨j, one, ok⟩ := ok_bind ok
    obtain ⟨js, more, ok⟩ := ok_bind ok
    have ih := instructions_ren A more
    have one' : FirTalos.instruction (renMod m ρ) (renFun ρ f) L (renInstr ρ i) = .ok j := by
      by_cases h : flat i = true
      · cases i with
        | localGet v =>
          rw [renInstr, FirTalos.instruction]
          rw [FirTalos.instruction] at one
          have hLoc : (renFun ρ f).params.toList ++ (renFun ρ f).locals.toList =
              (f.params.toList ++ f.locals.toList).map fun p => (binaryLocalName p.1, p.2) := by
            simp only [renFun, Array.toList_map, List.map_append]; rfl
          dsimp only at one ⊢
          rw [hLoc, findFVar?_ren]
          cases hF : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v with
          | none => simp [hF] at one
          | some idx => simp [hF] at one ⊢; exact one
        | localGetObject v =>
          rw [renInstr, FirTalos.instruction]
          rw [FirTalos.instruction] at one
          have hLoc : (renFun ρ f).params.toList ++ (renFun ρ f).locals.toList =
              (f.params.toList ++ f.locals.toList).map fun p => (binaryLocalName p.1, p.2) := by
            simp only [renFun, Array.toList_map, List.map_append]; rfl
          dsimp only at one ⊢
          rw [hLoc, findFVar?_ren]
          cases hF : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v with
          | none => simp [hF] at one
          | some idx => simp [hF] at one ⊢; exact one
        | localSet v =>
          rw [renInstr, FirTalos.instruction]
          rw [FirTalos.instruction] at one
          have hLoc : (renFun ρ f).params.toList ++ (renFun ρ f).locals.toList =
              (f.params.toList ++ f.locals.toList).map fun p => (binaryLocalName p.1, p.2) := by
            simp only [renFun, Array.toList_map, List.map_append]; rfl
          dsimp only at one ⊢
          rw [hLoc, findFVar?_ren]
          cases hF : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v with
          | none => simp [hF] at one
          | some idx => simp [hF] at one ⊢; exact one
        | block _ _ | loop _ _ | ifElse _ _ | call _ => cases h
        | _ =>
          dsimp only [renInstr]
          rw [FirTalos.instruction] at one ⊢
          try simp only [renFun, renMod_eq] at one ⊢
          exact one
      cases i with
      | call t =>
        rw [FirTalos.instruction] at one
        split at one
        · next k found =>
          rw [renInstr, FirTalos.instruction, callIndex_ren A found]; exact one
        · cases one
      | block l b | loop l b =>
        rw [FirTalos.instruction] at one
        obtain ⟨q, inner, one⟩ := ok_bind one
        rw [renInstr, FirTalos.instruction, instructions_ren A inner]; exact one
      | ifElse a b =>
        rw [FirTalos.instruction] at one
        obtain ⟨q, inner, one⟩ := ok_bind one
        obtain ⟨q', inner', one⟩ := ok_bind one
        rw [renInstr, FirTalos.instruction, instructions_ren A inner, instructions_ren A inner']; exact one
      | _ => exact absurd rfl h
    rw [renCode_cons, FirTalos.instructions, one', ih]; exact ok
termination_by sizeOf code

theorem cacheKinds_ren {m : Mod} (A : Apart m ρ)
    (known : ∀ n ∈ m.initializers.toList, ∃ s, m.callSignature? (.declaration n) = some s) :
    (renMod m ρ).cacheGlobalKinds = m.cacheGlobalKinds := by
  have same : ∀ n ∈ m.initializers.toList,
      (renMod m ρ).callSignature? (.declaration (ρ n)) = m.callSignature? (.declaration n) := by
    intro n h
    obtain ⟨s, sig⟩ := known n h
    obtain ⟨k, found⟩ := resolved_of_signature sig
    exact signature_ren A found
  unfold Module.cacheGlobalKinds
  have inits : (renMod m ρ).initializers = m.initializers.map ρ := rfl
  rw [inits, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  generalize (#[] : Array AbiKind) = acc
  generalize m.initializers.toList = l at same
  induction l generalizing acc with
  | nil => rfl
  | cons n l ih =>
    simp only [List.foldl_cons]
    rw [same n (by simp)]
    exact ih _ (fun k h => same k (List.mem_cons_of_mem _ h))

theorem initializers_known {m : Mod} (ok : validateModule m = .ok ()) :
    ∀ n ∈ m.initializers.toList, ∃ s, m.callSignature? (.declaration n) = some s := by
  intro n h
  obtain ⟨k, eq⟩ := initializerResultKind_of_validateModule ok h
  cases sig : m.callSignature? (.declaration n) with
  | none => rw [sig] at eq; cases eq
  | some s => exact ⟨s, rfl⟩

theorem getLast_ren (code : Code) : (renCode ρ code).getLast? = code.getLast?.map (renInstr ρ) := by
  induction code with
  | nil => rw [renCode_nil]; rfl
  | cons i rest ih =>
    rw [renCode_cons]
    cases rest with
    | nil => rw [renCode_nil]; rfl
    | cons j rest => rw [renCode_cons, List.getLast?_cons_cons, List.getLast?_cons_cons, ← renCode_cons, ih]

/-- The renamed function has the same translation. -/
theorem function_ren {m : Mod} (A : Apart m ρ) (valid : validateModule m = .ok ()) {f : Fir.Wasm.Function}
    {g : Wasm.Function} (ok : FirTalos.function m f = .ok g) :
    FirTalos.function (renMod m ρ) (renFun ρ f) = .ok g := by
  unfold FirTalos.function at ok ⊢
  obtain ⟨p, body, ok⟩ := ok_bind ok
  have calls := resolved body
  have globals : (renMod m ρ).globalKinds = m.globalKinds := by
    unfold Module.globalKinds
    rw [cacheKinds_ren A (initializers_known valid)]; rfl
  have L : Alike ρ (fun t => ∃ k, callIndex? m t = some k)
      { module := m, function := f, locals := (f.params ++ f.locals).toList }
      { module := renMod m ρ, function := renFun ρ f,
        locals := ((renFun ρ f).params ++ (renFun ρ f).locals).toList } := by
    refine ⟨fun t h => by obtain ⟨k, found⟩ := h; exact signature_ren A found, globals, rfl,
      fun x => ?_, rfl, rfl⟩
    simp only [CheckContext.localKind?, renFun, Array.toList_append, Array.toList_map,
      ← List.map_append]
    exact findLocalKind?_ren (f.params.toList ++ f.locals.toList) x
  have same := check_opt L (some []) f.body calls
  have terminal : functionTerminal (renMod m ρ) (renFun ρ f) = functionTerminal m f := by
    unfold functionTerminal
    have last := getLast_ren (ρ := ρ) f.body
    have b : (renFun ρ f).body = renCode ρ f.body := rfl
    dsimp only
    rw [b, last]
    change _ = _ at same
    revert same
    generalize checkInstructions _ _ (renCode ρ f.body) = x
    generalize checkInstructions _ _ f.body = y
    intro same
    cases x <;> cases y <;> cases same
    · rfl
    · dsimp only
      cases f.body.getLast? with
      | none => rfl
      | some i => cases i <;> rfl
  have b : (renFun ρ f).body = renCode ρ f.body := rfl
  have pKinds : (renFun ρ f).params.toList.map (fun entry => abiKind entry.snd) =
      f.params.toList.map (fun entry => abiKind entry.snd) := by
    simp [renFun, renLocalBind, Array.toList_map, List.map_map, Function.comp_def]
  have lKinds : (renFun ρ f).locals.toList.map (fun entry => abiKind entry.snd) =
      f.locals.toList.map (fun entry => abiKind entry.snd) := by
    simp [renFun, renLocalBind, Array.toList_map, List.map_map, Function.comp_def]
  rw [b, instructions_ren A body, terminal]
  simp only [pKinds, lKinds]
  exact ok

end

section
open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit

open private validator_bind_ok firstDuplicateIndexed?_none_nodup duplicateScan
  duplicatePass_absent_of_nodup
  from Fir.Wasm.Validate
open Fir.Wasm (firstDuplicateIndexed? hashSetOfArray validateModuleShapeWithIndex)

attribute [local instance] keyBEq keyHash

abbrev E := Except SymbolicError

/-- The checks of names, up to the exports. -/
def shapeNames (m : Mod) : E Unit := do
  let functionNames := m.functions.map (·.name)
  if let some name := firstDuplicateIndexed? functionNames then
    throw (.duplicateFunction name)
  if let some name := firstDuplicateIndexed? m.closureDispatch then
    throw (.duplicateClosureTarget name)
  if let some descriptor := firstDuplicateIndexed? m.closureDescriptors then
    throw (.duplicateClosureDescriptor descriptor)
  let closureTargets := hashSetOfArray m.closureDispatch
  let closureDescriptors := hashSetOfArray m.closureDescriptors
  for operation in m.runtimeOperations do
    if let some name := operation.closureTarget? then
      unless closureTargets.contains name do
        throw (.missingClosureTarget name)
    if let some descriptor := operation.closureDescriptor? then
      unless closureDescriptors.contains descriptor do
        throw (.missingClosureDescriptor descriptor)

/-- The checks of operations and imports for a given check index. -/
def shapeImportsWith (index : CheckIndex) (m : Mod) : E Unit := do
  unless runtimeOperationsValid m index.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) do
    throw .runtimeOperationOrder
  validateOperations m.runtimeOperations.toList 0
  validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0
  if (firstDuplicateIndexed? (m.imports.map (·.key))).isSome then
    throw .duplicateImportKey
  if let some (moduleName, itemName) := firstDuplicateIndexed? (m.imports.map fun i => (i.moduleName, i.itemName)) then
    throw (.duplicateImportName moduleName itemName)
  if let some name := firstDuplicateIndexed? (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) then
    throw (.duplicateDeclaration name)

/-- The checks of operations and imports. -/
abbrev shapeImports (m : Mod) : E Unit := shapeImportsWith m.checkIndex m

/-- The checks of exports. -/
def shapeExports (m : Mod) : E Unit := do
  if let some name := firstDuplicateIndexed? m.exports then
    throw (.duplicateExport name)
  let functionNameSet := hashSetOfArray (m.functions.map (·.name))
  for name in m.exports do
    unless functionNameSet.contains name do
      throw (.unknownExport name)

/-- The checks of the memory. -/
def shapeMemory (m : Mod) : E Unit := do
  if let some memory := m.memory then
    unless memory.pagesMin.toNat ≤ 65536 do
      throw .invalidMemoryLimits
    if let some pagesMax := memory.pagesMax then
      unless memory.pagesMin.toNat ≤ pagesMax.toNat &&
          pagesMax.toNat ≤ 65536 do
        throw .invalidMemoryLimits
    if let some exportName := memory.exportName then
      if m.exports.any (·.toString == exportName) then
        throw (.duplicateExport (Name.mkSimple exportName))
  else if !m.dataSegments.isEmpty then
    throw (.dataSegmentWithoutMemory 0)

/-- The checks of data, cached constants and globals. -/
def shapeData (index : CheckIndex) (m : Mod) : E Unit := do
  if let some memory := m.memory then
    let initialBytes := memory.pagesMin.toNat * 65536
    for (segment, index) in m.dataSegments.toList.zipIdx do
      unless segment.offset.toNat + segment.bytes.size ≤ initialBytes do
        throw (.dataSegmentOutOfBounds index)
  if (firstDuplicateIndexed? m.initializers).isSome then
    throw (.invalidInitializer m.initializers[0]!)
  for initializer in m.initializers do
    let some signature := index.callSignature? (.declaration initializer) |
      throw (.invalidInitializer initializer)
    unless signature.params.isEmpty && signature.results.size == 1 do
      throw (.invalidInitializer initializer)

def shapeGlobals (m : Mod) : E Unit := do
  for (global, index) in m.globals.toList.zipIdx do
    unless global.kind.valueType == global.init.valueType do
      throw (.invalidGlobalInitializer index)

set_option maxHeartbeats 2000000 in
theorem shape_eq (index : CheckIndex) (m : Mod) : validateModuleShapeWithIndex index m = (do
    shapeNames m; shapeImportsWith index m; shapeExports m; shapeMemory m; shapeData index m; shapeGlobals m) := by
  have thr : ∀ {α β : Type} (e : SymbolicError) (k : α → E β), ((throw e : E α) >>= k) = throw e := fun _ _ => rfl
  simp only [validateModuleShapeWithIndex, shapeNames, shapeImportsWith, shapeExports, shapeMemory, shapeData, shapeGlobals]
  cases firstDuplicateIndexed? (m.functions.map (·.name)) with
  | some => rfl
  | none =>
  cases firstDuplicateIndexed? m.closureDispatch with
  | some => rfl
  | none =>
  cases firstDuplicateIndexed? m.closureDescriptors with
  | some => rfl
  | none =>
  simp only [bind_assoc, pure_bind, thr]
  congr 1; funext _
  cases runtimeOperationsValid m index.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) with
  | false => rfl
  | true =>
  simp only [bind_assoc, ite_true]
  congr 1; funext _
  congr 1; funext _
  cases (firstDuplicateIndexed? (m.imports.map (·.key))).isSome with
  | true => rfl
  | false =>
  cases firstDuplicateIndexed? (m.imports.map fun i => (i.moduleName, i.itemName)) with
  | some => rfl
  | none =>
  cases firstDuplicateIndexed? (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) with
  | some => rfl
  | none =>
  cases firstDuplicateIndexed? m.exports with
  | some => rfl
  | none =>
  simp only [bind_assoc, pure_bind, ite_false, Bool.false_eq_true]
  congr 1; funext _
  cases m.memory with
  | none =>
    cases !m.dataSegments.isEmpty with
    | true => rfl
    | false =>
      cases (firstDuplicateIndexed? m.initializers).isSome with
      | true => rfl
      | false => simp only [bind_assoc, pure_bind, ite_false, Bool.false_eq_true]; rfl
  | some memory =>
    obtain ⟨lo, hi, name⟩ := memory
    dsimp only
    by_cases h : lo.toNat ≤ 65536
    case neg => simp only [h, ite_false, thr]
    simp only [h, ite_true]
    have tail : (firstDuplicateIndexed? m.initializers).isSome = true ∨
        (firstDuplicateIndexed? m.initializers).isSome = false := by
      cases (firstDuplicateIndexed? m.initializers).isSome <;> simp
    cases hi with
    | none =>
      cases name with
      | none =>
        rcases tail with t | t
        · simp only [t, bind_assoc, pure_bind, thr, ite_true]
        · simp only [t, bind_assoc, pure_bind, ite_false, Bool.false_eq_true]; rfl
      | some name =>
        dsimp only
        cases m.exports.any fun n => n.toString == name with
        | true => rfl
        | false =>
          rcases tail with t | t
          · simp only [t, bind_assoc, pure_bind, thr, ite_true, ite_false, Bool.false_eq_true]
          · simp only [t, bind_assoc, pure_bind, ite_false, Bool.false_eq_true]; rfl
    | some hi =>
      dsimp only
      cases decide (lo.toNat ≤ hi.toNat) && decide (hi.toNat ≤ 65536) with
      | false => rfl
      | true =>
      cases name with
      | none =>
        rcases tail with t | t
        · simp only [t, bind_assoc, pure_bind, thr, ite_true]
        · simp only [t, bind_assoc, pure_bind, ite_false, Bool.false_eq_true]; rfl
      | some name =>
        dsimp only
        cases m.exports.any fun n => n.toString == name with
        | true => rfl
        | false =>
          rcases tail with t | t
          · simp only [t, bind_assoc, pure_bind, thr, ite_true, ite_false, Bool.false_eq_true]
          · simp only [t, bind_assoc, pure_bind, ite_false, Bool.false_eq_true]; rfl

theorem noDuplicate {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (xs : Array α) :
    firstDuplicateIndexed? xs = none ↔ xs.toList.Nodup := by
  refine ⟨firstDuplicateIndexed?_none_nodup xs, fun unique => ?_⟩
  have absent := duplicatePass_absent_of_nodup xs.toList (Std.HashSet.emptyWithCapacity xs.size)
    (Std.HashSet.emptyWithCapacity xs.size) unique (fun _ _ => by simp) (fun _ => by simp)
  rw [duplicateScan]
  dsimp only
  rw [Array.find?_eq_none]
  intro x _
  rw [← Array.foldl_toList, absent x]
  simp

theorem hashSet_contains {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (xs : Array α) (x : α) :
    (hashSetOfArray xs).contains x = true ↔ x ∈ xs.toList := by
  unfold hashSetOfArray
  rw [← Array.foldl_toList]
  have h : ∀ (l : List α) (s : Std.HashSet α),
      (l.foldl (fun s v => s.insert v) s).contains x = true ↔ x ∈ l ∨ s.contains x = true := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro s
      rw [List.foldl_cons, ih, Std.HashSet.contains_insert, List.mem_cons, Bool.or_eq_true, beq_iff_eq, eq_comm (a := a)]
      tauto
  rw [h]; simp

/-- A loop of checks passes when each check passes. -/
theorem loop_iff {α : Type} (l : List α) (body : α → PUnit → E (ForInStep PUnit)) (P : α → Prop)
    (yes : ∀ a, P a → body a ⟨⟩ = .ok (.yield ⟨⟩)) (no : ∀ a, ¬ P a → ∃ e, body a ⟨⟩ = .error e) :
    forIn l PUnit.unit body = .ok PUnit.unit ↔ ∀ a ∈ l, P a := by
  induction l with
  | nil => simp [pure, Except.pure]
  | cons a l ih =>
    rw [List.forIn_cons]
    by_cases h : P a
    · rw [yes a h]
      change forIn l PUnit.unit body = _ ↔ _
      rw [ih]; simp [h]
    · obtain ⟨e, eq⟩ := no a h
      rw [eq]
      constructor
      · intro h; cases h
      · intro all; exact absurd (all a (by simp)) h

theorem array_loop_iff {α : Type} (l : Array α) (body : α → PUnit → E (ForInStep PUnit)) (P : α → Prop)
    (yes : ∀ a, P a → body a ⟨⟩ = .ok (.yield ⟨⟩)) (no : ∀ a, ¬ P a → ∃ e, body a ⟨⟩ = .error e) :
    forIn l PUnit.unit body = .ok PUnit.unit ↔ ∀ a ∈ l.toList, P a := by
  rw [← Array.forIn_toList]; exact loop_iff _ _ _ yes no

/-- What a check of one operation needs. -/
def Listed (m : Mod) (op : RuntimeOp) : Prop :=
  (∀ n, op.closureTarget? = some n → n ∈ m.closureDispatch.toList) ∧
  ∀ d, op.closureDescriptor? = some d → (hashSetOfArray m.closureDescriptors).contains d = true

theorem names_iff (m : Mod) : shapeNames m = .ok () ↔
    (defined m).Nodup ∧ m.closureDispatch.toList.Nodup ∧ firstDuplicateIndexed? m.closureDescriptors = none ∧
      ∀ op ∈ m.runtimeOperations.toList, Listed m op := by
  have a := noDuplicate (m.functions.map (·.name))
  have b := noDuplicate m.closureDispatch
  rw [Array.toList_map] at a
  unfold defined
  rw [← a, ← b]
  simp only [shapeNames]
  cases firstDuplicateIndexed? (m.functions.map (·.name)) with
  | some => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | none =>
  cases firstDuplicateIndexed? m.closureDispatch with
  | some => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | none =>
  cases firstDuplicateIndexed? m.closureDescriptors with
  | some => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | none =>
  simp only [true_and]
  have loop := array_loop_iff m.runtimeOperations (fun operation _ => do
    if let some name := operation.closureTarget? then
      unless (hashSetOfArray m.closureDispatch).contains name do
        throw (.missingClosureTarget name)
    if let some descriptor := operation.closureDescriptor? then
      unless (hashSetOfArray m.closureDescriptors).contains descriptor do
        throw (.missingClosureDescriptor descriptor)
    return ForInStep.yield PUnit.unit) (Listed m) ?_ ?_
  · rw [← loop]
    constructor
    · intro h; obtain ⟨u, h, _⟩ := ok_bind h; exact h
    · intro h
      exact congrArg (fun x : E PUnit => x >>= fun _ => (pure () : E Unit)) h
  · intro op ⟨t, d⟩
    cases ht : op.closureTarget? with
    | none =>
      cases hd : op.closureDescriptor? with
      | none => rfl
      | some => simp only [d _ hd]; rfl
    | some n =>
      have hit := (hashSet_contains m.closureDispatch n).mpr (t n ht)
      cases hd : op.closureDescriptor? with
      | none => simp only [hit]; rfl
      | some => simp only [hit, d _ hd]; rfl
  · intro op no
    cases ht : op.closureTarget? with
    | none =>
      cases hd : op.closureDescriptor? with
      | none => exact absurd ⟨by simp [ht], by simp [hd]⟩ no
      | some k =>
        cases c : (hashSetOfArray m.closureDescriptors).contains k with
        | true => exact absurd ⟨by simp [ht], fun d e => by cases hd.symm.trans e; exact c⟩ no
        | false => simp only [c]; exact ⟨_, rfl⟩
    | some n =>
      cases b : (hashSetOfArray m.closureDispatch).contains n with
      | false => simp only [b]; exact ⟨_, rfl⟩
      | true =>
        have hit := (hashSet_contains m.closureDispatch n).mp b
        cases hd : op.closureDescriptor? with
        | none => exact absurd ⟨by simpa [ht] using hit, by simp [hd]⟩ no
        | some k =>
          cases c : (hashSetOfArray m.closureDescriptors).contains k with
          | true => exact absurd ⟨by simpa [ht] using hit, fun d e => by cases hd.symm.trans e; exact c⟩ no
          | false => simp only [b, c]; exact ⟨_, rfl⟩

theorem exports_iff (m : Mod) : shapeExports m = .ok () ↔
    m.exports.toList.Nodup ∧ ∀ n ∈ m.exports.toList, n ∈ defined m := by
  have a := noDuplicate m.exports
  rw [← a]
  simp only [shapeExports]
  cases firstDuplicateIndexed? m.exports with
  | some => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | none =>
  simp only [true_and]
  have loop := array_loop_iff m.exports (fun name _ => do
    unless (hashSetOfArray (m.functions.map (·.name))).contains name do
      throw (.unknownExport name)
    return ForInStep.yield PUnit.unit) (fun n => n ∈ defined m) ?_ ?_
  · rw [← loop]
    constructor
    · intro h; obtain ⟨u, h, _⟩ := ok_bind h; exact h
    · intro h; exact congrArg (fun x : E PUnit => x >>= fun _ => (pure () : E Unit)) h
  · intro n h
    have hit := (hashSet_contains (m.functions.map (·.name)) n).mpr (by simpa [defined] using h)
    simp only [hit]; rfl
  · intro n h
    cases c : (hashSetOfArray (m.functions.map (·.name))).contains n with
    | true => exact absurd (by simpa [defined] using (hashSet_contains _ _).mp c) h
    | false => exact ⟨_, rfl⟩

theorem imports_iff (m : Mod) : shapeImports m = .ok () ↔
    ((∀ op, op ∈ collectRuntimeOps m.functions → op ∈ m.runtimeOperations) ∧
      (∀ op, op ∈ m.runtimeOperations →
        op ∈ collectRuntimeOps m.functions ∨
        isDeclaredInitializerCacheSet m m.checkIndex.callSignature? op = true)) ∧
    validateOperations m.runtimeOperations.toList 0 = .ok () ∧
    validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 = .ok () ∧
    (m.imports.toList.map (·.key)).Nodup ∧
    firstDuplicateIndexed? (m.imports.map fun i => (i.moduleName, i.itemName)) = none ∧
    (externals m ++ defined m).Nodup := by
  rw [← runtimeOperationsValid_iff m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions)]
  have a := noDuplicate (m.imports.map (·.key))
  have b := noDuplicate (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name))
  rw [Array.toList_map] at a
  rw [Array.toList_append, Array.toList_filterMap, Array.toList_map] at b
  unfold defined externals
  rw [← a, ← b]
  simp only [shapeImports, shapeImportsWith]
  cases runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) with
  | false => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | true =>
  cases validateOperations m.runtimeOperations.toList 0 with
  | error => simp [bind, Except.bind]
  | ok =>
  cases validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 with
  | error => simp [bind, Except.bind]
  | ok =>
  cases firstDuplicateIndexed? (m.imports.map (·.key)) with
  | some => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | none =>
  cases firstDuplicateIndexed? (m.imports.map fun i => (i.moduleName, i.itemName)) with
  | some => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | none =>
  cases firstDuplicateIndexed? (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) with
  | some => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | none => simp [pure, Except.pure, bind, Except.bind]

/-- The parts of a successful validation. -/
theorem valid_shape {m : Mod} (ok : validateModule m = .ok ()) :
    shapeNames m = .ok () ∧ shapeImports m = .ok () ∧ shapeExports m = .ok () ∧ shapeMemory m = .ok () ∧
      shapeData m.checkIndex m = .ok () ∧ shapeGlobals m = .ok () := by
  unfold validateModule at ok
  obtain ⟨_, shape, _⟩ := ok_bind ok
  rw [shape_eq] at shape
  obtain ⟨_, a, shape⟩ := ok_bind shape
  obtain ⟨_, b, shape⟩ := ok_bind shape
  obtain ⟨_, c, shape⟩ := ok_bind shape
  obtain ⟨_, d, shape⟩ := ok_bind shape
  obtain ⟨_, e, shape⟩ := ok_bind shape
  exact ⟨a, b, c, d, e, shape⟩

end

end FirTalos.Renaming

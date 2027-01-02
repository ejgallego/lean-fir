module

public import Fir.Wasm.Lower
import Fir.LeanIR.CoreBodies

@[expose] public section

namespace Fir.Wasm

open Lean

local instance instLawfulBEqFVarId : LawfulBEq FVarId :=
  Fir.LeanIR.CoreBodies.fvarId_lawfulBEq

/-!
This is the authoritative checker for the symbolic FIR-to-Wasm subset. It
tracks semantic ABI kinds, not only physical Wasm lanes, and validates code
that has become unreachable so unresolved locals, labels, and calls cannot be
hidden after a terminator. Blocks have no parameters or results in this IR;
their named branches must restore the operand stack present at block entry.
-/

inductive SymbolicError where
  | duplicateFunction (name : Name)
  | duplicateDeclaration (name : Name)
  | duplicateImportKey
  | duplicateImportName (moduleName itemName : String)
  | runtimeOperationOrder
  | duplicateClosureTarget (name : Name)
  | missingClosureTarget (name : Name)
  | duplicateClosureDescriptor (descriptor : Array AbiKind)
  | missingClosureDescriptor (descriptor : Array AbiKind)
  | invalidRuntimeOperation (index : Nat)
  | invalidRuntimeImport (index : Nat)
  | invalidExternalImport (index : Nat)
  | nonExternalImport (index : Nat)
  | unsupportedClosure (index : Nat)
  | duplicateExport (name : Name)
  | unknownExport (name : Name)
  | duplicateLocal (function : Name) (fvarId : FVarId)
  | duplicateLabel (function : Name) (fvarId : FVarId)
  | unknownLocal (function : Name) (fvarId : FVarId)
  | unknownLabel (function : Name) (fvarId : FVarId)
  | unknownGlobal (function : Name) (index : Nat)
  | invalidGlobalKind (function : Name) (index : Nat)
  | unknownCallTarget (function : Name)
  | invalidInitializer (name : Name)
  | invalidGlobalInitializer (index : Nat)
  | invalidConstant (function : Name) (kind : AbiKind) (physical : ValueType)
  | invalidLocalRefinement (function : Name) (fvarId : FVarId) (kind : AbiKind)
  | invalidMemoryLimits
  | dataSegmentWithoutMemory (index : Nat)
  | dataSegmentOutOfBounds (index : Nat)
  | memoryInstructionWithoutMemory (function : Name)
  | stackUnderflow (function : Name) (expected : List AbiKind)
  | stackMismatch (function : Name) (expected actual : List AbiKind)
  | branchStackMismatch (function : Name) (label : FVarId)
      (expected actual : List AbiKind)
  | branchMergeMismatch (function : Name) (left right : List AbiKind)
  | escapingBranch (function : Name) (label : FVarId)
  deriving Inhabited, BEq, Repr

def listAllUnique [BEq α] : List α → Bool
  | [] => true
  | value :: rest => !rest.contains value && listAllUnique rest

private def duplicatePassStep [BEq α] [Hashable α]
    (state : Std.HashSet α × Std.HashSet α) (value : α) : Std.HashSet α × Std.HashSet α :=
  if state.1.contains value then
    (state.1, state.2.insert value)
  else
    (state.1.insert value, state.2)

def firstDuplicateIndexed? [BEq α] [Hashable α]
    (values : Array α) : Option α := Id.run do
  let mut seen := Std.HashSet.emptyWithCapacity values.size
  let mut duplicates := Std.HashSet.emptyWithCapacity values.size
  for value in values do
    if seen.contains value then duplicates := duplicates.insert value
    else seen := seen.insert value
  for value in values do
    if duplicates.contains value then return some value
  return none

private theorem scanFirstRepeated [BEq α] [Hashable α]
    (xs : List α) (dups : Std.HashSet α) :
    (forIn xs (none, ()) (fun value _ =>
        if value ∈ dups then pure (.done (some (some value), ()))
        else pure (.yield (none, ())) : α → _ → Id _)).run.fst =
        (xs.find? dups.contains).map some := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    by_cases has : v ∈ dups
    · simp [List.forIn_cons, has]
    · simp [List.forIn_cons, has, ih]

/-- The second pass selects the first duplicated identifier in input order. -/
private theorem duplicateScan [BEq α] [Hashable α] (values : Array α) :
    firstDuplicateIndexed? values =
      let initial :=
        (Std.HashSet.emptyWithCapacity values.size, Std.HashSet.emptyWithCapacity values.size)
      let duplicates := (values.foldl duplicatePassStep initial).2
      values.find? duplicates.contains := by
  have body (v : α) (s : Std.HashSet α × Std.HashSet α) :
      (if v ∈ s.1 then pure (ForInStep.yield (s.1, s.2.insert v))
        else pure (ForInStep.yield (s.1.insert v, s.2)) : Id _) =
        pure (ForInStep.yield (duplicatePassStep s v)) := by
    by_cases h : v ∈ s.1 <;> simp [h, duplicatePassStep]
  simp [firstDuplicateIndexed?, body]
  rw [← Array.forIn_toList, scanFirstRepeated, Array.find?_toList]
  generalize Array.find? _ values = found
  cases found <;> rfl

private theorem duplicatePass_preservesDuplicate [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α]
    (values : List α) (seen duplicates : Std.HashSet α) (query : α)
    (duplicate : duplicates.contains query = true) :
    (values.foldl duplicatePassStep (seen, duplicates)).2.contains query = true := by
  induction values generalizing seen duplicates with
  | nil => exact duplicate
  | cons head tail ih =>
      have duplicateAfter : (duplicatePassStep (seen, duplicates) head).2.contains query = true := by
        by_cases headSeen : seen.contains head = true
        · simp [duplicatePassStep, headSeen, Std.HashSet.contains_insert, duplicate]
        · simp [duplicatePassStep, headSeen, duplicate]
      simpa [List.foldl_cons] using ih
        (duplicatePassStep (seen, duplicates) head).1
        (duplicatePassStep (seen, duplicates) head).2 duplicateAfter

private theorem duplicatePass_contains_of_seenMember [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α]
    (values : List α) (seen duplicates : Std.HashSet α) (query : α)
    (member : query ∈ values) (seenQuery : seen.contains query = true) :
    (values.foldl duplicatePassStep (seen, duplicates)).2.contains query = true := by
  induction values generalizing seen duplicates with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with headEq | tailMember
      · subst query
        have headSeen : seen.contains head = true := seenQuery
        have afterStep :
            (duplicatePassStep (seen, duplicates) head).2.contains head = true := by
          simp [duplicatePassStep, headSeen, Std.HashSet.contains_insert]
        simpa [List.foldl_cons] using duplicatePass_preservesDuplicate tail
          (duplicatePassStep (seen, duplicates) head).1
          (duplicatePassStep (seen, duplicates) head).2 head afterStep
      · have tailSeen : (duplicatePassStep (seen, duplicates) head).1.contains query = true := by
          by_cases headSeen : seen.contains head = true
          · simp [duplicatePassStep, headSeen, seenQuery]
          · have inserted : (seen.insert head).contains query = true := by
              rw [Std.HashSet.contains_insert]
              simp [seenQuery]
            simpa [duplicatePassStep, headSeen] using inserted
        simpa [List.foldl_cons] using ih (duplicatePassStep (seen, duplicates) head).1
          (duplicatePassStep (seen, duplicates) head).2 tailMember tailSeen

private theorem duplicatePass_contains_of_not_nodup [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α]
    (values : List α) (seen duplicates : Std.HashSet α)
    (notUnique : ¬ values.Nodup) :
    ∃ query ∈ values,
      (values.foldl duplicatePassStep (seen, duplicates)).2.contains query = true := by
  induction values generalizing seen duplicates with
  | nil => simp at notUnique
  | cons head tail ih =>
      by_cases headSeen : seen.contains head = true
      · exact ⟨head, by simp,
          duplicatePass_contains_of_seenMember (head :: tail) seen duplicates head
            (by simp) headSeen⟩
      · have notUniqueCons : ¬ (head ∉ tail ∧ tail.Nodup) := by
          simpa only [List.nodup_cons] using notUnique
        by_cases tailUnique : tail.Nodup
        · have headMember : head ∈ tail := by
            by_cases member : head ∈ tail
            · exact member
            · exact False.elim (notUniqueCons ⟨member, tailUnique⟩)
          have headSeenAfter :
              (duplicatePassStep (seen, duplicates) head).1.contains head = true := by
            simp [duplicatePassStep, headSeen]
          refine ⟨head, by simp [headMember], ?_⟩
          exact duplicatePass_contains_of_seenMember tail
            (duplicatePassStep (seen, duplicates) head).1
            (duplicatePassStep (seen, duplicates) head).2 head headMember headSeenAfter
        · obtain ⟨query, queryMember, duplicateFound⟩ :=
            ih (duplicatePassStep (seen, duplicates) head).1
              (duplicatePassStep (seen, duplicates) head).2 tailUnique
          refine ⟨query, by simp [queryMember], ?_⟩
          simpa [List.foldl_cons] using duplicateFound

private theorem duplicatePass_absent_of_nodup [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α]
    (values : List α) (seen duplicates : Std.HashSet α)
    (unique : values.Nodup)
    (fresh : ∀ value ∈ values, seen.contains value = false)
    (duplicatesAbsent : ∀ value, duplicates.contains value = false) :
    ∀ query, (values.foldl duplicatePassStep (seen, duplicates)).2.contains query = false := by
  induction values generalizing seen duplicates with
  | nil => exact duplicatesAbsent
  | cons head tail ih =>
      have unique' : head ∉ tail ∧ tail.Nodup := by
        simpa only [List.nodup_cons] using unique
      have headAbsent : seen.contains head = false := fresh head (by simp)
      have tailFresh : ∀ query ∈ tail, (seen.insert head).contains query = false := by
        intro query member
        have queryFresh : seen.contains query = false :=
          fresh query (by simp [member])
        have queryNeHead : query ≠ head := by
          intro same
          subst query
          exact unique'.1 member
        have headNeQuery : head ≠ query := by
          intro same
          apply queryNeHead
          exact same.symm
        rw [Std.HashSet.contains_insert]
        simp [queryFresh, headNeQuery]
      have tailAbsent := ih (seen.insert head) duplicates unique'.2 tailFresh duplicatesAbsent
      simpa [List.foldl_cons, duplicatePassStep, headAbsent] using tailAbsent

private theorem firstDuplicateIndexed?_none_nodup {α : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (values : Array α)
    (noDuplicate : firstDuplicateIndexed? values = none) : values.toList.Nodup := by
  let initial : Std.HashSet α := Std.HashSet.emptyWithCapacity values.size
  let duplicates := (values.toList.foldl duplicatePassStep (initial, initial)).2
  by_cases unique : values.toList.Nodup
  · exact unique
  · obtain ⟨query, member, duplicateFound⟩ :=
      duplicatePass_contains_of_not_nodup values.toList initial initial unique
    have noMatch : ∀ query ∈ values.toList, duplicates.contains query = false := by
      simpa [duplicateScan, initial, duplicates, Array.foldl_toList, Array.find?_eq_none]
        using noDuplicate
    have notFound := noMatch query member
    exact False.elim (by
      rw [duplicateFound] at notFound
      cases notFound)

private theorem firstDuplicateIndexed?_none_of_nodup (values : Array FVarId)
    (unique : values.toList.Nodup) : firstDuplicateIndexed? values = none := by
  let initial : Std.HashSet FVarId := Std.HashSet.emptyWithCapacity values.size
  let duplicates := (values.toList.foldl duplicatePassStep (initial, initial)).2
  have passAbsent : ∀ query,
      (values.toList.foldl duplicatePassStep (initial, initial)).2.contains query = false :=
    duplicatePass_absent_of_nodup values.toList initial initial unique
      (by
        intro query member
        change (Std.HashSet.emptyWithCapacity values.size : Std.HashSet FVarId).contains query = false
        simp only [Std.HashSet.contains_emptyWithCapacity])
      (by
        intro query
        change (Std.HashSet.emptyWithCapacity values.size : Std.HashSet FVarId).contains query = false
        simp only [Std.HashSet.contains_emptyWithCapacity])
  have noMatch : ∀ query ∈ values.toList, duplicates.contains query = false := by
    intro query member
    exact passAbsent query
  simpa [duplicateScan, initial, duplicates, Array.foldl_toList, Array.find?_eq_none]
    using noMatch

private theorem fvarNames_nodup_of_nodup : ∀ values : List FVarId,
    values.Nodup → (values.map (·.name)).Nodup
  | [], _ => by simp
  | head :: tail, unique => by
      have unique' : head ∉ tail ∧ tail.Nodup := by
        simpa only [List.nodup_cons] using unique
      simp only [List.map_cons, List.nodup_cons]
      constructor
      · intro member
        obtain ⟨fvar, fvarMember, sameName⟩ := List.mem_map.mp member
        have sameFvar : fvar = head := by
          cases fvar with
          | mk fvarName =>
            cases head with
            | mk headName =>
                cases sameName
                rfl
        exact unique'.1 (sameFvar ▸ fvarMember)
      · exact fvarNames_nodup_of_nodup tail unique'.2

def hashSetOfArray [BEq α] [Hashable α]
    (values : Array α) : Std.HashSet α :=
  values.foldl
    (init := Std.HashSet.emptyWithCapacity values.size) fun seen value =>
      seen.insert value

def RuntimeOp.isClosure : RuntimeOp → Bool
  | .closureApply .. => true
  | _ => false

def Function.signature (function : Function) : Signature :=
  { params := function.params.map (·.snd), results := function.results }

def Module.callSignature? (module : Module) : CallTarget → Option Signature
  | .runtime operation =>
      if module.imports.any (·.key == .runtime operation) then some operation.signature else none
  | .declaration name =>
      match module.imports.find? (·.declaration? == some name) with
      | some import_ => some import_.signature
      | none => (module.functions.find? (·.name == name)).map Function.signature

/-- Physical lazy-cache layout: an i32 initialized flag followed by the
declaration's singleton semantic result. -/
def Module.cacheGlobalKinds (module : Module) : Array AbiKind :=
  module.initializers.foldl (init := #[]) fun kinds name =>
    match module.callSignature? (.declaration name) with
    | some signature =>
        match signature.results[0]? with
        | some result => (kinds.push .uint32).push result
        | none => kinds
    | none => kinds

/--
The number of lazy-cache globals that the linker counts on: a flag and a value
for each initializer. The resident linker numbers its own globals from here.
It reads modules between its steps, which are not validated, so it must not
look up signatures as `cacheGlobalKinds` does. For a valid module the two agree
(`Module.cacheGlobalKinds_size_of_validateModule`).

An initializer need not be a function of the module. A nullary external that
only unreachable code calls is an initializer and an import; pruning drops both.
-/
def Module.cacheGlobalCount (module : Module) : Nat :=
  2 * module.initializers.size

/--
Physical global order is a shared ABI: lazy-cache flag/value pairs retain
their historical prefix and resident-runtime globals follow in declaration
order.
-/
def Module.globalKinds (module : Module) : Array AbiKind :=
  module.cacheGlobalKinds ++ module.globals.map (·.kind)

/-- Proof-facing summary of the lazy-cache initializer checks performed by
symbolic module validation.

The Boolean deliberately uses the public `Module.callSignature?` lookup.  It
therefore gives downstream correctness proofs an accessor that is independent
of the validator's private hash-table index while checking the same unique,
nullary, singleton-result initializer surface. -/
def Module.lazyCacheInitializersValid (module : Module) : Bool :=
  listAllUnique module.initializers.toList &&
    module.initializers.all fun declaration =>
      match module.callSignature? (.declaration declaration) with
      | some signature =>
          signature.params.isEmpty && signature.results.size == 1
      | none => false

/-- Fail-closed executable form of `Module.lazyCacheInitializersValid`. -/
def validateLazyCacheInitializers
    (module : Module) : Except SymbolicError Unit := do
  unless module.lazyCacheInitializersValid do
    throw (.invalidInitializer module.initializers[0]!)

/--
Module-wide lookups shared by every symbolic function check. The arrays in a
`Module` remain authoritative and retain their stable order; this index only
avoids rescanning them at every call and global instruction.
-/
structure CheckIndex where
  runtimeCalls : Std.HashSet RuntimeOp
  declarationCalls : Std.HashMap Name Signature
  globalKinds : Array AbiKind

def insertDeclarationCall
    (calls : Std.HashMap Name Signature) (name : Name) (signature : Signature) :
    Std.HashMap Name Signature :=
  if calls.contains name then calls else calls.insert name signature

/-- Build the order-insensitive lookup view of one symbolic module. -/
@[no_expose] def Module.checkIndex (module : Module) : CheckIndex :=
  let runtimeCalls := module.imports.foldl
    (init := Std.HashSet.emptyWithCapacity module.runtimeOperations.size)
    fun calls import_ =>
      match import_.operation? with
      | some operation => calls.insert operation
      | none => calls
  let declarationCalls := module.imports.foldl
    (init := Std.HashMap.emptyWithCapacity
      (module.imports.size + module.functions.size))
    fun calls import_ =>
      match import_.declaration? with
      | some name => insertDeclarationCall calls name import_.signature
      | none => calls
  let declarationCalls := module.functions.foldl
    (init := declarationCalls) fun calls function =>
      insertDeclarationCall calls function.name function.signature
  { runtimeCalls
    declarationCalls
    globalKinds := module.globalKinds }

def CheckIndex.callSignature? (index : CheckIndex) : CallTarget → Option Signature
  | .runtime operation =>
      if index.runtimeCalls.contains operation then some operation.signature else none
  | .declaration name => index.declarationCalls.get? name

def validateOperations : List RuntimeOp → Nat → Except SymbolicError Unit
  | [], _ => pure ()
  | operation :: rest, index => do
      unless operation.abiWellFormed do
        throw (.invalidRuntimeOperation index)
      if operation.isClosure then
        throw (.unsupportedClosure index)
      validateOperations rest (index + 1)

def validateImportPrefix : List Import → List Import → Nat → Except SymbolicError Unit
  | [], actual, index =>
      let rec go : List Import → Nat → Except SymbolicError Unit
        | [], _ => pure ()
        | import_ :: rest, index => do
            match import_.key with
            | .runtime _ => throw (.nonExternalImport index)
            | .external _ =>
                let some types := import_.externalTypes? |
                  throw (.invalidExternalImport index)
                match types.signature with
                | .error _ => throw (.invalidExternalImport index)
                | .ok signature =>
                    unless signature == import_.signature do
                      throw (.invalidExternalImport index)
            go rest (index + 1)
      go actual index
  | _ :: _, [], index => throw (.invalidRuntimeImport index)
  | expected :: expectedRest, actual :: actualRest, index => do
      unless actual == expected do
        throw (.invalidRuntimeImport index)
      validateImportPrefix expectedRest actualRest (index + 1)

/-- A pass can change the first use of an operation while preserving its
assigned import index. Check both directions of membership. The indexed
import prefix and unique import keys below enforce one row per operation.
Keep the lowerer's common case free of hash table allocation. -/
def runtimeOperationsCover (actual expected : Array RuntimeOp) : Bool :=
  if actual == expected then true
  else
    let declared := Std.HashSet.ofList actual.toList
    let used := Std.HashSet.ofList expected.toList
    expected.toList.all declared.contains && actual.toList.all used.contains

theorem runtimeOperationsCover_iff [LawfulBEq RuntimeOp] [LawfulHashable RuntimeOp]
    (actual expected : Array RuntimeOp) :
    runtimeOperationsCover actual expected = true ↔ ∀ op, op ∈ expected ↔ op ∈ actual := by
  unfold runtimeOperationsCover
  split
  · rename_i same
    rw [eq_of_beq same]
    simp
  · simp only [Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_iff_mem,
      Std.HashSet.mem_ofList, List.contains_iff_mem, Array.mem_toList_iff]
    exact ⟨fun ⟨a, b⟩ op => ⟨a op, b op⟩, fun h => ⟨fun op => (h op).1, fun op => (h op).2⟩⟩

/-- Check whether an unused `.cacheSet` runtime operation is backed by a valid
lazy-cache initializer of matching nullary singleton-result signature.
Lowering declares `.cacheSet` for every cached constant so `CachedExport.route`
can route directly-exported constants without shifting runtime import indices. -/
def isDeclaredInitializerCacheSet (module : Module) (callSig? : CallTarget → Option Signature) :
    RuntimeOp → Bool
  | .cacheSet name kind =>
      module.initializers.contains name &&
        match callSig? (.declaration name) with
        | some sig => sig.params.isEmpty && sig.results == #[kind]
        | none => false
  | _ => false

/-- Validate `module.runtimeOperations` against the operations called in
`module.functions`: every called operation must be declared, and every declared
operation must either be called or be a `.cacheSet` for a matching initializer. -/
def runtimeOperationsValid (module : Module) (callSig? : CallTarget → Option Signature)
    (actual expected : Array RuntimeOp) : Bool :=
  if actual == expected then true
  else
    let declared := Std.HashSet.ofList actual.toList
    let used := Std.HashSet.ofList expected.toList
    expected.toList.all declared.contains &&
      actual.toList.all fun op =>
        used.contains op || isDeclaredInitializerCacheSet module callSig? op

theorem runtimeOperationsValid_iff [LawfulBEq RuntimeOp] [LawfulHashable RuntimeOp]
    (module : Module) (callSig? : CallTarget → Option Signature)
    (actual expected : Array RuntimeOp) :
    runtimeOperationsValid module callSig? actual expected = true ↔
      (∀ op, op ∈ expected → op ∈ actual) ∧
      (∀ op, op ∈ actual → op ∈ expected ∨ isDeclaredInitializerCacheSet module callSig? op = true) := by
  unfold runtimeOperationsValid
  split
  · rename_i same
    rw [eq_of_beq same]
    exact ⟨fun _ => ⟨fun _ h => h, fun _ h => .inl h⟩, fun _ => rfl⟩
  · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Std.HashSet.contains_iff_mem,
      Std.HashSet.mem_ofList, List.contains_iff_mem, Array.mem_toList_iff]

theorem runtimeOperationsValid_of_cover [LawfulBEq RuntimeOp] [LawfulHashable RuntimeOp]
    (module : Module) (callSig? : CallTarget → Option Signature)
    (actual expected : Array RuntimeOp)
    (h : runtimeOperationsCover actual expected = true) :
    runtimeOperationsValid module callSig? actual expected = true := by
  rw [runtimeOperationsValid_iff]
  have hCov := (runtimeOperationsCover_iff actual expected).mp h
  exact ⟨fun op hm => (hCov op).mp hm, fun op hm => .inl ((hCov op).mpr hm)⟩

def validateModuleShapeWithIndex (index : CheckIndex)
    (module : Module) : Except SymbolicError Unit := do
  let functionNames := module.functions.map (·.name)
  if let some name := firstDuplicateIndexed? functionNames then
    throw (.duplicateFunction name)
  if let some name := firstDuplicateIndexed? module.closureDispatch then
    throw (.duplicateClosureTarget name)
  if let some descriptor := firstDuplicateIndexed? module.closureDescriptors then
    throw (.duplicateClosureDescriptor descriptor)
  let closureTargets := hashSetOfArray module.closureDispatch
  let closureDescriptors := hashSetOfArray module.closureDescriptors
  for operation in module.runtimeOperations do
    if let some name := operation.closureTarget? then
      unless closureTargets.contains name do
        throw (.missingClosureTarget name)
    if let some descriptor := operation.closureDescriptor? then
      unless closureDescriptors.contains descriptor do
        throw (.missingClosureDescriptor descriptor)
  let expectedOperations := collectRuntimeOps module.functions
  unless runtimeOperationsValid module index.callSignature? module.runtimeOperations expectedOperations do
    throw .runtimeOperationOrder
  validateOperations module.runtimeOperations.toList 0
  let expectedImports := module.runtimeOperations.mapIdx runtimeImport
  validateImportPrefix expectedImports.toList module.imports.toList 0
  if (firstDuplicateIndexed? (module.imports.map (·.key))).isSome then
    throw .duplicateImportKey
  let importNames := module.imports.map fun import_ =>
    (import_.moduleName, import_.itemName)
  if let some (moduleName, itemName) := firstDuplicateIndexed? importNames then
    throw (.duplicateImportName moduleName itemName)
  let externalNames := module.imports.filterMap (·.declaration?)
  if let some name := firstDuplicateIndexed? (externalNames ++ functionNames) then
    throw (.duplicateDeclaration name)
  if let some name := firstDuplicateIndexed? module.exports then
    throw (.duplicateExport name)
  let functionNameSet := hashSetOfArray functionNames
  for name in module.exports do
    unless functionNameSet.contains name do
      throw (.unknownExport name)
  if let some memory := module.memory then
    unless memory.pagesMin.toNat ≤ 65536 do
      throw .invalidMemoryLimits
    if let some pagesMax := memory.pagesMax then
      unless memory.pagesMin.toNat ≤ pagesMax.toNat &&
          pagesMax.toNat ≤ 65536 do
        throw .invalidMemoryLimits
    if let some exportName := memory.exportName then
      if module.exports.any (·.toString == exportName) then
        throw (.duplicateExport (Name.mkSimple exportName))
  else if !module.dataSegments.isEmpty then
    throw (.dataSegmentWithoutMemory 0)
  if let some memory := module.memory then
    let initialBytes := memory.pagesMin.toNat * 65536
    for (segment, index) in module.dataSegments.toList.zipIdx do
      unless segment.offset.toNat + segment.bytes.size ≤ initialBytes do
        throw (.dataSegmentOutOfBounds index)
  if (firstDuplicateIndexed? module.initializers).isSome then
    throw (.invalidInitializer module.initializers[0]!)
  for initializer in module.initializers do
    let some signature := index.callSignature? (.declaration initializer) |
      throw (.invalidInitializer initializer)
    unless signature.params.isEmpty && signature.results.size == 1 do
      throw (.invalidInitializer initializer)
  for (global, index) in module.globals.toList.zipIdx do
    unless global.kind.valueType == global.init.valueType do
      throw (.invalidGlobalInitializer index)

@[no_expose] def validateModuleShape (module : Module) : Except SymbolicError Unit :=
  validateModuleShapeWithIndex module.checkIndex module

abbrev OperandStack := List AbiKind

def stackMatches (actual expected : OperandStack) : Bool :=
  actual.length == expected.length &&
    (actual.zip expected).all fun (actual, expected) =>
      actual.leanCompatible expected

def stackEquivalent (left right : OperandStack) : Bool :=
  stackMatches left right && stackMatches right left

def popKinds (function : Name) (stack expected : OperandStack) :
    Except SymbolicError OperandStack := do
  if stack.length < expected.length then
    throw (.stackUnderflow function expected)
  let remaining := stack.take (stack.length - expected.length)
  let actual := stack.drop (stack.length - expected.length)
  unless stackMatches actual expected do
    throw (.stackMismatch function expected actual)
  return remaining

structure LabelTarget where
  fvarId : FVarId
  stack? : Option OperandStack

structure CheckContext where
  module : Module
  function : Function
  locals : LocalKinds
  /-- Pre-indexed by whole-function validation; external instruction-checking
  consumers may retain the canonical ordered local list alone. -/
  localIndex? : Option (Std.HashMap Name AbiKind) := none
  labels : List LabelTarget := []
  /-- Omitted by external single-function consumers that prefer the canonical
  array lookup; module validation and binary emission install one shared
  index. -/
  index? : Option CheckIndex := none

def CheckContext.callSignature? (context : CheckContext)
    (target : CallTarget) : Option Signature :=
  match context.index? with
  | some index => index.callSignature? target
  | none => context.module.callSignature? target

def CheckContext.globalKinds (context : CheckContext) : Array AbiKind :=
  match context.index? with
  | some index => index.globalKinds
  | none => context.module.globalKinds

def CheckContext.localKind? (context : CheckContext) (fvarId : FVarId) :
    Option AbiKind :=
  match context.localIndex? with
  | some index => index.get? fvarId.name
  | none => findLocalKind? context.locals fvarId

def CheckContext.findLabel? (context : CheckContext) (fvarId : FVarId) :
    Option LabelTarget :=
  context.labels.find? (·.fvarId.name == fvarId.name)

structure Flow where
  fallthrough : Option OperandStack
  branches : List FVarId := []

private def representativeKind : ValueType → AbiKind
  | .i32 => .uint32
  | .i64 => .uint64
  | .f32 => .float32
  | .f64 => .float

@[no_expose] def checkUnaryPhysical (context : CheckContext)
    (stack? : Option OperandStack) (input : ValueType) (result : AbiKind) :
    Except SymbolicError Flow := do
  let expected := representativeKind input
  let stack? ← stack?.mapM fun stack => do
    if stack.isEmpty then
      throw (.stackUnderflow context.function.name [expected])
    let remaining := stack.take (stack.length - 1)
    let some operand := stack.getLast? |
      throw (.stackUnderflow context.function.name [expected])
    unless operand.valueType == input do
      throw (.stackMismatch context.function.name [expected] [operand])
    return remaining ++ [result]
  return { fallthrough := stack? }

@[no_expose] def checkBinaryPhysical (context : CheckContext)
    (stack? : Option OperandStack) (input : ValueType) (result : AbiKind) :
    Except SymbolicError Flow := do
  let expected := representativeKind input
  let stack? ← stack?.mapM fun stack => do
    if stack.length < 2 then
      throw (.stackUnderflow context.function.name [expected, expected])
    let remaining := stack.take (stack.length - 2)
    let operands := stack.drop (stack.length - 2)
    unless operands.all (·.valueType == input) do
      throw (.stackMismatch context.function.name [expected, expected] operands)
    return remaining ++ [result]
  return { fallthrough := stack? }

def checkLoadPhysical (context : CheckContext)
    (stack? : Option OperandStack) (result : AbiKind) :
    Except SymbolicError Flow := do
  unless context.module.memory.isSome do
    throw (.memoryInstructionWithoutMemory context.function.name)
  let stack? ← stack?.mapM fun stack => do
    if stack.isEmpty then
      throw (.stackUnderflow context.function.name [.uint32])
    let remaining := stack.take (stack.length - 1)
    let some address := stack.getLast? |
      throw (.stackUnderflow context.function.name [.uint32])
    unless address.valueType == .i32 do
      throw (.stackMismatch context.function.name [.uint32] [address])
    return remaining ++ [result]
  return { fallthrough := stack? }

def checkStorePhysical (context : CheckContext)
    (stack? : Option OperandStack) (value : AbiKind) :
    Except SymbolicError Flow := do
  unless context.module.memory.isSome do
    throw (.memoryInstructionWithoutMemory context.function.name)
  let stack? ← stack?.mapM fun stack =>
    popKinds context.function.name stack [.uint32, value]
  return { fallthrough := stack? }

def mergeFallthrough (function : Name) (left right : Option OperandStack) :
    Except SymbolicError (Option OperandStack) := do
  match left, right with
  | none, none => return none
  | some stack, none | none, some stack => return some stack
  | some left, some right =>
      unless stackEquivalent left right do
        throw (.branchMergeMismatch function left right)
      return some left

mutual

def collectLabelsInstruction : Instruction → List FVarId
  | .block label body => label :: collectLabels body
  | .loop label body => label :: collectLabels body
  | .ifElse thenBody elseBody => collectLabels thenBody ++ collectLabels elseBody
  | _ => []

termination_by instruction => sizeOf instruction
decreasing_by all_goals simp_wf <;> omega

def collectLabels (instructions : List Instruction) : List FVarId :=
  instructions.attach.flatMap fun i => collectLabelsInstruction i.val
termination_by sizeOf instructions
decreasing_by exact List.sizeOf_lt_of_mem i.property

end

/-- The label collector visits siblings in order. The membership proofs used
for termination do not appear in this equation. -/
theorem collectLabels_eq_flatMap (instructions : List Instruction) :
    collectLabels instructions = instructions.flatMap collectLabelsInstruction := by
  rw [collectLabels]
  simp

mutual

@[no_expose] def checkInstruction (context : CheckContext) (stack? : Option OperandStack) :
    Instruction → Except SymbolicError Flow
  | .i32Const kind _ => do
      unless kind.valueType == .i32 do
        throw (.invalidConstant context.function.name kind .i32)
      return { fallthrough := stack?.map (· ++ [kind]) }
  | .i64Const kind _ => do
      unless kind.valueType == .i64 do
        throw (.invalidConstant context.function.name kind .i64)
      return { fallthrough := stack?.map (· ++ [kind]) }
  | .f32Const _ =>
      return { fallthrough := stack?.map (· ++ [.float32]) }
  | .f64Const _ =>
      return { fallthrough := stack?.map (· ++ [.float]) }
  | .localGet fvarId => do
      let some kind := context.localKind? fvarId |
        throw (.unknownLocal context.function.name fvarId)
      return { fallthrough := stack?.map (· ++ [kind]) }
  | .localGetObject fvarId => do
      let some kind := context.localKind? fvarId |
        throw (.unknownLocal context.function.name fvarId)
      unless kind == .tobject do
        throw (.invalidLocalRefinement context.function.name fvarId kind)
      return { fallthrough := stack?.map (· ++ [.object]) }
  | .localSet fvarId => do
      let some kind := context.localKind? fvarId |
        throw (.unknownLocal context.function.name fvarId)
      let stack? ← stack?.mapM fun stack => popKinds context.function.name stack [kind]
      return { fallthrough := stack? }
  | .globalGet index kind => do
      let some expected := context.globalKinds[index]? |
        throw (.unknownGlobal context.function.name index)
      unless kind == expected do
        throw (.invalidGlobalKind context.function.name index)
      return { fallthrough := stack?.map (· ++ [kind]) }
  | .globalSet index kind => do
      let some expected := context.globalKinds[index]? |
        throw (.unknownGlobal context.function.name index)
      unless kind == expected do
        throw (.invalidGlobalKind context.function.name index)
      let stack? ← stack?.mapM fun stack => popKinds context.function.name stack [kind]
      return { fallthrough := stack? }
  | .call target => do
      let some signature := context.callSignature? target |
        throw (.unknownCallTarget context.function.name)
      let stack? ← stack?.mapM fun stack => do
        let stack ← popKinds context.function.name stack signature.params.toList
        return stack ++ signature.results.toList
      return { fallthrough := stack? }
  | .i32Eq => do
      let stack? ← stack?.mapM fun stack => do
        if stack.length < 2 then
          throw (.stackUnderflow context.function.name [.uint32, .uint32])
        let remaining := stack.take (stack.length - 2)
        let operands := stack.drop (stack.length - 2)
        let some left := operands[0]? |
          throw (.stackUnderflow context.function.name [.uint32, .uint32])
        let some right := operands[1]? |
          throw (.stackUnderflow context.function.name [.uint32, .uint32])
        unless left.valueType == .i32 && right.valueType == .i32 &&
            left.refines right && right.refines left do
          throw (.stackMismatch context.function.name [right, right] operands)
        return remaining ++ [.uint32]
      return { fallthrough := stack? }
  | .i32Eqz | .i32Clz | .i32Ctz | .i32Popcnt =>
      checkUnaryPhysical context stack? .i32 .uint32
  | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32GtU
  | .i32LeS | .i32LeU | .i32GeS | .i32GeU =>
      checkBinaryPhysical context stack? .i32 .uint32
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU
  | .i32RemS | .i32RemU | .i32And | .i32Or | .i32Xor
  | .i32Shl | .i32ShrS | .i32ShrU | .i32Rotl | .i32Rotr =>
      checkBinaryPhysical context stack? .i32 .uint32
  | .i64Eqz =>
      checkUnaryPhysical context stack? .i64 .uint32
  | .i64Clz | .i64Ctz | .i64Popcnt =>
      checkUnaryPhysical context stack? .i64 .uint64
  | .i64Eq | .i64Ne | .i64LtS | .i64LtU | .i64GtS | .i64GtU
  | .i64LeS | .i64LeU | .i64GeS | .i64GeU =>
      checkBinaryPhysical context stack? .i64 .uint32
  | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU
  | .i64RemS | .i64RemU | .i64And | .i64Or | .i64Xor
  | .i64Shl | .i64ShrS | .i64ShrU | .i64Rotl | .i64Rotr =>
      checkBinaryPhysical context stack? .i64 .uint64
  | .f32Eq | .f32Ne | .f32Lt | .f32Gt | .f32Le | .f32Ge =>
      checkBinaryPhysical context stack? .f32 .uint32
  | .f32Abs | .f32Neg | .f32Ceil | .f32Floor | .f32Trunc
  | .f32Nearest | .f32Sqrt =>
      checkUnaryPhysical context stack? .f32 .float32
  | .f32Add | .f32Sub | .f32Mul | .f32Div | .f32Min | .f32Max
  | .f32Copysign =>
      checkBinaryPhysical context stack? .f32 .float32
  | .f64Eq | .f64Ne | .f64Lt | .f64Gt | .f64Le | .f64Ge =>
      checkBinaryPhysical context stack? .f64 .uint32
  | .f64Abs | .f64Neg | .f64Ceil | .f64Floor | .f64Trunc
  | .f64Nearest | .f64Sqrt =>
      checkUnaryPhysical context stack? .f64 .float
  | .f64Add | .f64Sub | .f64Mul | .f64Div | .f64Min | .f64Max
  | .f64Copysign =>
      checkBinaryPhysical context stack? .f64 .float
  | .i32Store8 value _
  | .i32Store16 value _
  | .i32Store value _ => do
      unless value.valueType == .i32 do
        throw (.invalidConstant context.function.name value .i32)
      checkStorePhysical context stack? value
  | .i64Store8 value _
  | .i64Store16 value _
  | .i64Store32 value _
  | .i64Store value _ => do
      unless value.valueType == .i64 do
        throw (.invalidConstant context.function.name value .i64)
      checkStorePhysical context stack? value
  | .f32Store _ => checkStorePhysical context stack? .float32
  | .f64Store _ => checkStorePhysical context stack? .float
  | .memorySize => do
      unless context.module.memory.isSome do
        throw (.memoryInstructionWithoutMemory context.function.name)
      return { fallthrough := stack?.map (· ++ [.uint32]) }
  | .memoryGrow => do
      unless context.module.memory.isSome do
        throw (.memoryInstructionWithoutMemory context.function.name)
      let stack? ← stack?.mapM fun stack => do
        let stack ← popKinds context.function.name stack [.uint32]
        return stack ++ [.uint32]
      return { fallthrough := stack? }
  | .i32Load result _ => do
      unless result.valueType == .i32 do
        throw (.invalidConstant context.function.name result .i32)
      checkLoadPhysical context stack? result
  | .i32Load8S result _
  | .i32Load8U result _
  | .i32Load16S result _
  | .i32Load16U result _ => do
      unless result.valueType == .i32 do
        throw (.invalidConstant context.function.name result .i32)
      checkLoadPhysical context stack? result
  | .i64Load result _
  | .i64Load8S result _
  | .i64Load8U result _
  | .i64Load16S result _
  | .i64Load16U result _
  | .i64Load32S result _
  | .i64Load32U result _ => do
      unless result.valueType == .i64 do
        throw (.invalidConstant context.function.name result .i64)
      checkLoadPhysical context stack? result
  | .f32Load _ => checkLoadPhysical context stack? .float32
  | .f64Load _ => checkLoadPhysical context stack? .float
  | .i32WrapI64 result => do
      unless result.valueType == .i32 do
        throw (.invalidConstant context.function.name result .i32)
      checkUnaryPhysical context stack? .i64 result
  | .i64ExtendI32S result
  | .i64ExtendI32U result => do
      unless result.valueType == .i64 do
        throw (.invalidConstant context.function.name result .i64)
      checkUnaryPhysical context stack? .i32 result
  | .i32Extend8S result
  | .i32Extend16S result => do
      unless result.valueType == .i32 do
        throw (.invalidConstant context.function.name result .i32)
      checkUnaryPhysical context stack? .i32 result
  | .i64Extend8S result
  | .i64Extend16S result
  | .i64Extend32S result => do
      unless result.valueType == .i64 do
        throw (.invalidConstant context.function.name result .i64)
      checkUnaryPhysical context stack? .i64 result
  | .f32ConvertI32S | .f32ConvertI32U =>
      checkUnaryPhysical context stack? .i32 .float32
  | .f32ConvertI64S | .f32ConvertI64U =>
      checkUnaryPhysical context stack? .i64 .float32
  | .f64ConvertI32S | .f64ConvertI32U =>
      checkUnaryPhysical context stack? .i32 .float
  | .f64ConvertI64S | .f64ConvertI64U =>
      checkUnaryPhysical context stack? .i64 .float
  | .i32TruncF32S result | .i32TruncF32U result
  | .i32TruncSatF32S result | .i32TruncSatF32U result => do
      unless result.valueType == .i32 do
        throw (.invalidConstant context.function.name result .i32)
      checkUnaryPhysical context stack? .f32 result
  | .i32TruncF64S result | .i32TruncF64U result
  | .i32TruncSatF64S result | .i32TruncSatF64U result => do
      unless result.valueType == .i32 do
        throw (.invalidConstant context.function.name result .i32)
      checkUnaryPhysical context stack? .f64 result
  | .i64TruncF32S result | .i64TruncF32U result
  | .i64TruncSatF32S result | .i64TruncSatF32U result => do
      unless result.valueType == .i64 do
        throw (.invalidConstant context.function.name result .i64)
      checkUnaryPhysical context stack? .f32 result
  | .i64TruncF64S result | .i64TruncF64U result
  | .i64TruncSatF64S result | .i64TruncSatF64U result => do
      unless result.valueType == .i64 do
        throw (.invalidConstant context.function.name result .i64)
      checkUnaryPhysical context stack? .f64 result
  | .f32DemoteF64 => checkUnaryPhysical context stack? .f64 .float32
  | .f64PromoteF32 => checkUnaryPhysical context stack? .f32 .float
  | .i32ReinterpretF32 result => do
      unless result.valueType == .i32 do
        throw (.invalidConstant context.function.name result .i32)
      let stack? ← stack?.mapM fun stack => do
        if stack.isEmpty then
          throw (.stackUnderflow context.function.name [.float32])
        let remaining := stack.take (stack.length - 1)
        let some operand := stack.getLast? |
          throw (.stackUnderflow context.function.name [.float32])
        unless operand.valueType == .f32 do
          throw (.stackMismatch context.function.name [.float32] [operand])
        return remaining ++ [result]
      return { fallthrough := stack? }
  | .i64ReinterpretF64 result => do
      unless result.valueType == .i64 do
        throw (.invalidConstant context.function.name result .i64)
      let stack? ← stack?.mapM fun stack => do
        if stack.isEmpty then
          throw (.stackUnderflow context.function.name [.float])
        let remaining := stack.take (stack.length - 1)
        let some operand := stack.getLast? |
          throw (.stackUnderflow context.function.name [.float])
        unless operand.valueType == .f64 do
          throw (.stackMismatch context.function.name [.float] [operand])
        return remaining ++ [result]
      return { fallthrough := stack? }
  | .f32ReinterpretI32 result => do
      unless result.valueType == .f32 do
        throw (.invalidConstant context.function.name result .f32)
      let stack? ← stack?.mapM fun stack => do
        if stack.isEmpty then
          throw (.stackUnderflow context.function.name [.uint32])
        let remaining := stack.take (stack.length - 1)
        let some operand := stack.getLast? |
          throw (.stackUnderflow context.function.name [.uint32])
        unless operand.valueType == .i32 do
          throw (.stackMismatch context.function.name [.uint32] [operand])
        return remaining ++ [result]
      return { fallthrough := stack? }
  | .f64ReinterpretI64 result => do
      unless result.valueType == .f64 do
        throw (.invalidConstant context.function.name result .f64)
      let stack? ← stack?.mapM fun stack => do
        if stack.isEmpty then
          throw (.stackUnderflow context.function.name [.uint64])
        let remaining := stack.take (stack.length - 1)
        let some operand := stack.getLast? |
          throw (.stackUnderflow context.function.name [.uint64])
        unless operand.valueType == .i64 do
          throw (.stackMismatch context.function.name [.uint64] [operand])
        return remaining ++ [result]
      return { fallthrough := stack? }
  | .block label body => do
      let nested := { context with labels := { fvarId := label, stack? } :: context.labels }
      let flow ← checkInstructions nested stack? body
      let caught := flow.branches.any (·.name == label.name)
      let branches := flow.branches.filter (·.name != label.name)
      let normal ←
        match stack?, flow.fallthrough with
        | some expected, some actual =>
            if stackEquivalent actual expected then pure true
            else throw (.stackMismatch context.function.name expected actual)
        | none, some actual => throw (.stackMismatch context.function.name [] actual)
        | _, none => pure false
      let fallthrough := if normal || caught then stack? else none
      return { fallthrough, branches }
  | .loop label body => do
      let nested := { context with labels := { fvarId := label, stack? } :: context.labels }
      let flow ← checkInstructions nested stack? body
      let branches := flow.branches.filter (·.name != label.name)
      let normal ←
        match stack?, flow.fallthrough with
        | some expected, some actual =>
            if stackEquivalent actual expected then pure true
            else throw (.stackMismatch context.function.name expected actual)
        | none, some actual => throw (.stackMismatch context.function.name [] actual)
        | _, none => pure false
      let fallthrough := if normal then stack? else none
      return { fallthrough, branches }
  | .ifElse thenBody elseBody => do
      let branchInput ← stack?.mapM fun stack => do
        popKinds context.function.name stack [.uint32]
      let thenFlow ← checkInstructions context branchInput thenBody
      let elseFlow ← checkInstructions context branchInput elseBody
      let fallthrough ← mergeFallthrough context.function.name
        thenFlow.fallthrough elseFlow.fallthrough
      match branchInput, fallthrough with
      | some expected, some actual =>
          unless stackEquivalent actual expected do
            throw (.stackMismatch context.function.name expected actual)
      | none, some actual =>
          throw (.stackMismatch context.function.name [] actual)
      | _, none => pure ()
      return {
        fallthrough
        branches := thenFlow.branches ++ elseFlow.branches }
  | .br label => do
      let some target := context.findLabel? label |
        throw (.unknownLabel context.function.name label)
      match stack?, target.stack? with
      | some actual, some expected =>
          unless stackEquivalent actual expected do
            throw (.branchStackMismatch context.function.name label expected actual)
      | some actual, none =>
          throw (.branchStackMismatch context.function.name label [] actual)
      | none, _ => pure ()
      return { fallthrough := none, branches := if stack?.isSome then [label] else [] }
  | .ret => do
      if let some actual := stack? then
        let expected := context.function.results.toList
        unless stackMatches actual expected do
          throw (.stackMismatch context.function.name expected actual)
      return { fallthrough := none }
  | .unreachable => return { fallthrough := none }

@[no_expose] def checkInstructions (context : CheckContext) (stack? : Option OperandStack) :
    List Instruction → Except SymbolicError Flow
  | [] => return { fallthrough := stack? }
  | instruction :: rest => do
      let first ← checkInstruction context stack? instruction
      let tail ← checkInstructions context first.fallthrough rest
      return { fallthrough := tail.fallthrough, branches := first.branches ++ tail.branches }

end

/-- Unfolding equation for `checkInstruction` proved by `cases`/`rfl` without
triggering Lean's 177-arm `checkInstruction.match_11.splitter` codegen. -/
theorem checkInstruction_unfold (context : CheckContext) (stack? : Option OperandStack)
    (instruction : Instruction) :
    checkInstruction context stack? instruction =
      match instruction with
      | .i32Const kind _ => do
          unless kind.valueType == .i32 do
            throw (.invalidConstant context.function.name kind .i32)
          return { fallthrough := stack?.map (· ++ [kind]) }
      | .i64Const kind _ => do
          unless kind.valueType == .i64 do
            throw (.invalidConstant context.function.name kind .i64)
          return { fallthrough := stack?.map (· ++ [kind]) }
      | .f32Const _ =>
          return { fallthrough := stack?.map (· ++ [.float32]) }
      | .f64Const _ =>
          return { fallthrough := stack?.map (· ++ [.float]) }
      | .localGet fvarId => do
          let some kind := context.localKind? fvarId |
            throw (.unknownLocal context.function.name fvarId)
          return { fallthrough := stack?.map (· ++ [kind]) }
      | .localGetObject fvarId => do
          let some kind := context.localKind? fvarId |
            throw (.unknownLocal context.function.name fvarId)
          unless kind == .tobject do
            throw (.invalidLocalRefinement context.function.name fvarId kind)
          return { fallthrough := stack?.map (· ++ [.object]) }
      | .localSet fvarId => do
          let some kind := context.localKind? fvarId |
            throw (.unknownLocal context.function.name fvarId)
          let stack? ← stack?.mapM fun stack => popKinds context.function.name stack [kind]
          return { fallthrough := stack? }
      | .globalGet index kind => do
          let some expected := context.globalKinds[index]? |
            throw (.unknownGlobal context.function.name index)
          unless kind == expected do
            throw (.invalidGlobalKind context.function.name index)
          return { fallthrough := stack?.map (· ++ [kind]) }
      | .globalSet index kind => do
          let some expected := context.globalKinds[index]? |
            throw (.unknownGlobal context.function.name index)
          unless kind == expected do
            throw (.invalidGlobalKind context.function.name index)
          let stack? ← stack?.mapM fun stack => popKinds context.function.name stack [kind]
          return { fallthrough := stack? }
      | .call target => do
          let some signature := context.callSignature? target |
            throw (.unknownCallTarget context.function.name)
          let stack? ← stack?.mapM fun stack => do
            let stack ← popKinds context.function.name stack signature.params.toList
            return stack ++ signature.results.toList
          return { fallthrough := stack? }
      | .i32Eq => do
          let stack? ← stack?.mapM fun stack => do
            if stack.length < 2 then
              throw (.stackUnderflow context.function.name [.uint32, .uint32])
            let remaining := stack.take (stack.length - 2)
            let operands := stack.drop (stack.length - 2)
            let some left := operands[0]? |
              throw (.stackUnderflow context.function.name [.uint32, .uint32])
            let some right := operands[1]? |
              throw (.stackUnderflow context.function.name [.uint32, .uint32])
            unless left.valueType == .i32 && right.valueType == .i32 &&
                left.refines right && right.refines left do
              throw (.stackMismatch context.function.name [right, right] operands)
            return remaining ++ [.uint32]
          return { fallthrough := stack? }
      | .i32Eqz | .i32Clz | .i32Ctz | .i32Popcnt =>
          checkUnaryPhysical context stack? .i32 .uint32
      | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32GtU
      | .i32LeS | .i32LeU | .i32GeS | .i32GeU =>
          checkBinaryPhysical context stack? .i32 .uint32
      | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU
      | .i32RemS | .i32RemU | .i32And | .i32Or | .i32Xor
      | .i32Shl | .i32ShrS | .i32ShrU | .i32Rotl | .i32Rotr =>
          checkBinaryPhysical context stack? .i32 .uint32
      | .i64Eqz =>
          checkUnaryPhysical context stack? .i64 .uint32
      | .i64Clz | .i64Ctz | .i64Popcnt =>
          checkUnaryPhysical context stack? .i64 .uint64
      | .i64Eq | .i64Ne | .i64LtS | .i64LtU | .i64GtS | .i64GtU
      | .i64LeS | .i64LeU | .i64GeS | .i64GeU =>
          checkBinaryPhysical context stack? .i64 .uint32
      | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU
      | .i64RemS | .i64RemU | .i64And | .i64Or | .i64Xor
      | .i64Shl | .i64ShrS | .i64ShrU | .i64Rotl | .i64Rotr =>
          checkBinaryPhysical context stack? .i64 .uint64
      | .f32Eq | .f32Ne | .f32Lt | .f32Gt | .f32Le | .f32Ge =>
          checkBinaryPhysical context stack? .f32 .uint32
      | .f32Abs | .f32Neg | .f32Ceil | .f32Floor | .f32Trunc
      | .f32Nearest | .f32Sqrt =>
          checkUnaryPhysical context stack? .f32 .float32
      | .f32Add | .f32Sub | .f32Mul | .f32Div | .f32Min | .f32Max
      | .f32Copysign =>
          checkBinaryPhysical context stack? .f32 .float32
      | .f64Eq | .f64Ne | .f64Lt | .f64Gt | .f64Le | .f64Ge =>
          checkBinaryPhysical context stack? .f64 .uint32
      | .f64Abs | .f64Neg | .f64Ceil | .f64Floor | .f64Trunc
      | .f64Nearest | .f64Sqrt =>
          checkUnaryPhysical context stack? .f64 .float
      | .f64Add | .f64Sub | .f64Mul | .f64Div | .f64Min | .f64Max
      | .f64Copysign =>
          checkBinaryPhysical context stack? .f64 .float
      | .i32Store8 value _
      | .i32Store16 value _
      | .i32Store value _ => do
          unless value.valueType == .i32 do
            throw (.invalidConstant context.function.name value .i32)
          checkStorePhysical context stack? value
      | .i64Store8 value _
      | .i64Store16 value _
      | .i64Store32 value _
      | .i64Store value _ => do
          unless value.valueType == .i64 do
            throw (.invalidConstant context.function.name value .i64)
          checkStorePhysical context stack? value
      | .f32Store _ => checkStorePhysical context stack? .float32
      | .f64Store _ => checkStorePhysical context stack? .float
      | .memorySize => do
          unless context.module.memory.isSome do
            throw (.memoryInstructionWithoutMemory context.function.name)
          return { fallthrough := stack?.map (· ++ [.uint32]) }
      | .memoryGrow => do
          unless context.module.memory.isSome do
            throw (.memoryInstructionWithoutMemory context.function.name)
          let stack? ← stack?.mapM fun stack => do
            let stack ← popKinds context.function.name stack [.uint32]
            return stack ++ [.uint32]
          return { fallthrough := stack? }
      | .i32Load result _ => do
          unless result.valueType == .i32 do
            throw (.invalidConstant context.function.name result .i32)
          checkLoadPhysical context stack? result
      | .i32Load8S result _
      | .i32Load8U result _
      | .i32Load16S result _
      | .i32Load16U result _ => do
          unless result.valueType == .i32 do
            throw (.invalidConstant context.function.name result .i32)
          checkLoadPhysical context stack? result
      | .i64Load result _
      | .i64Load8S result _
      | .i64Load8U result _
      | .i64Load16S result _
      | .i64Load16U result _
      | .i64Load32S result _
      | .i64Load32U result _ => do
          unless result.valueType == .i64 do
            throw (.invalidConstant context.function.name result .i64)
          checkLoadPhysical context stack? result
      | .f32Load _ => checkLoadPhysical context stack? .float32
      | .f64Load _ => checkLoadPhysical context stack? .float
      | .i32WrapI64 result => do
          unless result.valueType == .i32 do
            throw (.invalidConstant context.function.name result .i32)
          checkUnaryPhysical context stack? .i64 result
      | .i64ExtendI32S result
      | .i64ExtendI32U result => do
          unless result.valueType == .i64 do
            throw (.invalidConstant context.function.name result .i64)
          checkUnaryPhysical context stack? .i32 result
      | .i32Extend8S result
      | .i32Extend16S result => do
          unless result.valueType == .i32 do
            throw (.invalidConstant context.function.name result .i32)
          checkUnaryPhysical context stack? .i32 result
      | .i64Extend8S result
      | .i64Extend16S result
      | .i64Extend32S result => do
          unless result.valueType == .i64 do
            throw (.invalidConstant context.function.name result .i64)
          checkUnaryPhysical context stack? .i64 result
      | .f32ConvertI32S | .f32ConvertI32U =>
          checkUnaryPhysical context stack? .i32 .float32
      | .f32ConvertI64S | .f32ConvertI64U =>
          checkUnaryPhysical context stack? .i64 .float32
      | .f64ConvertI32S | .f64ConvertI32U =>
          checkUnaryPhysical context stack? .i32 .float
      | .f64ConvertI64S | .f64ConvertI64U =>
          checkUnaryPhysical context stack? .i64 .float
      | .i32TruncF32S result | .i32TruncF32U result
      | .i32TruncSatF32S result | .i32TruncSatF32U result => do
          unless result.valueType == .i32 do
            throw (.invalidConstant context.function.name result .i32)
          checkUnaryPhysical context stack? .f32 result
      | .i32TruncF64S result | .i32TruncF64U result
      | .i32TruncSatF64S result | .i32TruncSatF64U result => do
          unless result.valueType == .i32 do
            throw (.invalidConstant context.function.name result .i32)
          checkUnaryPhysical context stack? .f64 result
      | .i64TruncF32S result | .i64TruncF32U result
      | .i64TruncSatF32S result | .i64TruncSatF32U result => do
          unless result.valueType == .i64 do
            throw (.invalidConstant context.function.name result .i64)
          checkUnaryPhysical context stack? .f32 result
      | .i64TruncF64S result | .i64TruncF64U result
      | .i64TruncSatF64S result | .i64TruncSatF64U result => do
          unless result.valueType == .i64 do
            throw (.invalidConstant context.function.name result .i64)
          checkUnaryPhysical context stack? .f64 result
      | .f32DemoteF64 => checkUnaryPhysical context stack? .f64 .float32
      | .f64PromoteF32 => checkUnaryPhysical context stack? .f32 .float
      | .i32ReinterpretF32 result => do
          unless result.valueType == .i32 do
            throw (.invalidConstant context.function.name result .i32)
          let stack? ← stack?.mapM fun stack => do
            if stack.isEmpty then
              throw (.stackUnderflow context.function.name [.float32])
            let remaining := stack.take (stack.length - 1)
            let some operand := stack.getLast? |
              throw (.stackUnderflow context.function.name [.float32])
            unless operand.valueType == .f32 do
              throw (.stackMismatch context.function.name [.float32] [operand])
            return remaining ++ [result]
          return { fallthrough := stack? }
      | .i64ReinterpretF64 result => do
          unless result.valueType == .i64 do
            throw (.invalidConstant context.function.name result .i64)
          let stack? ← stack?.mapM fun stack => do
            if stack.isEmpty then
              throw (.stackUnderflow context.function.name [.float])
            let remaining := stack.take (stack.length - 1)
            let some operand := stack.getLast? |
              throw (.stackUnderflow context.function.name [.float])
            unless operand.valueType == .f64 do
              throw (.stackMismatch context.function.name [.float] [operand])
            return remaining ++ [result]
          return { fallthrough := stack? }
      | .f32ReinterpretI32 result => do
          unless result.valueType == .f32 do
            throw (.invalidConstant context.function.name result .f32)
          let stack? ← stack?.mapM fun stack => do
            if stack.isEmpty then
              throw (.stackUnderflow context.function.name [.uint32])
            let remaining := stack.take (stack.length - 1)
            let some operand := stack.getLast? |
              throw (.stackUnderflow context.function.name [.uint32])
            unless operand.valueType == .i32 do
              throw (.stackMismatch context.function.name [.uint32] [operand])
            return remaining ++ [result]
          return { fallthrough := stack? }
      | .f64ReinterpretI64 result => do
          unless result.valueType == .f64 do
            throw (.invalidConstant context.function.name result .f64)
          let stack? ← stack?.mapM fun stack => do
            if stack.isEmpty then
              throw (.stackUnderflow context.function.name [.uint64])
            let remaining := stack.take (stack.length - 1)
            let some operand := stack.getLast? |
              throw (.stackUnderflow context.function.name [.uint64])
            unless operand.valueType == .i64 do
              throw (.stackMismatch context.function.name [.uint64] [operand])
            return remaining ++ [result]
          return { fallthrough := stack? }
      | .block label body => do
          let nested := { context with labels := { fvarId := label, stack? } :: context.labels }
          let flow ← checkInstructions nested stack? body
          let caught := flow.branches.any (·.name == label.name)
          let branches := flow.branches.filter (·.name != label.name)
          let normal ←
            match stack?, flow.fallthrough with
            | some expected, some actual =>
                if stackEquivalent actual expected then pure true
                else throw (.stackMismatch context.function.name expected actual)
            | none, some actual => throw (.stackMismatch context.function.name [] actual)
            | _, none => pure false
          let fallthrough := if normal || caught then stack? else none
          return { fallthrough, branches }
      | .loop label body => do
          let nested := { context with labels := { fvarId := label, stack? } :: context.labels }
          let flow ← checkInstructions nested stack? body
          let branches := flow.branches.filter (·.name != label.name)
          let normal ←
            match stack?, flow.fallthrough with
            | some expected, some actual =>
                if stackEquivalent actual expected then pure true
                else throw (.stackMismatch context.function.name expected actual)
            | none, some actual => throw (.stackMismatch context.function.name [] actual)
            | _, none => pure false
          let fallthrough := if normal then stack? else none
          return { fallthrough, branches }
      | .ifElse thenBody elseBody => do
          let branchInput ← stack?.mapM fun stack => do
            popKinds context.function.name stack [.uint32]
          let thenFlow ← checkInstructions context branchInput thenBody
          let elseFlow ← checkInstructions context branchInput elseBody
          let fallthrough ← mergeFallthrough context.function.name
            thenFlow.fallthrough elseFlow.fallthrough
          match branchInput, fallthrough with
          | some expected, some actual =>
              unless stackEquivalent actual expected do
                throw (.stackMismatch context.function.name expected actual)
          | none, some actual =>
              throw (.stackMismatch context.function.name [] actual)
          | _, none => pure ()
          return {
            fallthrough
            branches := thenFlow.branches ++ elseFlow.branches }
      | .br label => do
          let some target := context.findLabel? label |
            throw (.unknownLabel context.function.name label)
          match stack?, target.stack? with
          | some actual, some expected =>
              unless stackEquivalent actual expected do
                throw (.branchStackMismatch context.function.name label expected actual)
          | some actual, none =>
              throw (.branchStackMismatch context.function.name label [] actual)
          | none, _ => pure ()
          return { fallthrough := none, branches := if stack?.isSome then [label] else [] }
      | .ret => do
          if let some actual := stack? then
            let expected := context.function.results.toList
            unless stackMatches actual expected do
              throw (.stackMismatch context.function.name expected actual)
          return { fallthrough := none }
      | .unreachable => return { fallthrough := none }
    := by
  cases instruction <;> rfl

/-- Instructions without structured control flow or a terminator always leave
some fallthrough when checked from a reachable operand stack. -/
def Instruction.hasSimpleFallthrough : Instruction → Prop
  | .block _ _ | .loop _ _ | .ifElse _ _ | .br _ | .ret | .unreachable => False
  | _ => True

private theorem mapM_flow_shape {ε : Type} (f : OperandStack → Except ε OperandStack)
    (stack? : Option OperandStack) (flow : Flow)
    (h : (do let s' ← stack?.mapM f; return ({ fallthrough := s' } : Flow)) = .ok flow) :
    flow.fallthrough.isSome = stack?.isSome ∧ flow.branches = [] := by
  cases stack? with
  | none =>
      simp only [Option.mapM, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases h; exact ⟨rfl, rfl⟩
  | some s =>
      simp only [Option.mapM_some, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map] at h
      cases hf : f s <;> simp [hf] at h
      cases h; exact ⟨rfl, rfl⟩

private theorem checkUnary_shape {ctx : CheckContext} {stack? : Option OperandStack}
    {i : ValueType} {r : AbiKind} {fl : Flow}
    (h : checkUnaryPhysical ctx stack? i r = .ok fl) :
    fl.fallthrough.isSome = stack?.isSome ∧ fl.branches = [] := by
  unfold checkUnaryPhysical at h; exact mapM_flow_shape _ stack? fl h

private theorem checkBinary_shape {ctx : CheckContext} {stack? : Option OperandStack}
    {i : ValueType} {r : AbiKind} {fl : Flow}
    (h : checkBinaryPhysical ctx stack? i r = .ok fl) :
    fl.fallthrough.isSome = stack?.isSome ∧ fl.branches = [] := by
  unfold checkBinaryPhysical at h; exact mapM_flow_shape _ stack? fl h

private theorem checkLoad_shape {ctx : CheckContext} {stack? : Option OperandStack}
    {r : AbiKind} {fl : Flow}
    (h : checkLoadPhysical ctx stack? r = .ok fl) :
    fl.fallthrough.isSome = stack?.isSome ∧ fl.branches = [] := by
  unfold checkLoadPhysical at h
  cases hm : ctx.module.memory.isSome <;> simp only [hm, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  · cases h
  · exact mapM_flow_shape _ stack? fl h

private theorem checkStore_shape {ctx : CheckContext} {stack? : Option OperandStack}
    {v : AbiKind} {fl : Flow}
    (h : checkStorePhysical ctx stack? v = .ok fl) :
    fl.fallthrough.isSome = stack?.isSome ∧ fl.branches = [] := by
  unfold checkStorePhysical at h
  cases hm : ctx.module.memory.isSome <;> simp only [hm, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  · cases h
  · exact mapM_flow_shape _ stack? fl h

private theorem guard_then {α : Type} {c : Bool} {err : SymbolicError} {k : Except SymbolicError α} {v : α}
    (h : (have __do_jp := fun _ : Unit => k; if c = true then __do_jp () else do let r ← throw err; __do_jp r) = .ok v) :
    k = .ok v := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · cases h
  · exact h

private theorem pure_map_shape {stack? : Option OperandStack} {f : OperandStack → OperandStack} {fl : Flow}
    (h : (pure ({ fallthrough := stack?.map f } : Flow) : Except SymbolicError Flow) = .ok fl) :
    fl.fallthrough.isSome = stack?.isSome ∧ fl.branches = [] := by
  cases h; cases stack? <;> exact ⟨rfl, rfl⟩

private theorem checkInstruction_simple_shape
    (context : CheckContext) (stack? : Option OperandStack) (instruction : Instruction)
    (simple : instruction.hasSimpleFallthrough) (flow : Flow)
    (checked : checkInstruction context stack? instruction = .ok flow) :
    flow.fallthrough.isSome = stack?.isSome ∧ flow.branches = [] := by
  have checked' := (checkInstruction_unfold context stack? instruction) ▸ checked
  clear checked
  cases instruction with
  | block _ _ | loop _ _ | ifElse _ _ | br _ | ret | unreachable =>
    exact False.elim simple
  | f32Const _ | f64Const _ => exact pure_map_shape checked'
  | i32Const _ _ | i64Const _ _ | memorySize => exact pure_map_shape (guard_then checked')
  | localGet fvarId =>
    cases h : context.localKind? fvarId with
    | none => simp [h] at checked'
    | some _ => simp only [h] at checked'; exact pure_map_shape checked'
  | localGetObject fvarId =>
    cases h : context.localKind? fvarId with
    | none => simp [h] at checked'
    | some _ => simp only [h] at checked'; exact pure_map_shape (guard_then checked')
  | localSet fvarId =>
    cases h : context.localKind? fvarId with
    | none => simp [h] at checked'
    | some _ => simp only [h] at checked'; exact mapM_flow_shape _ stack? flow checked'
  | globalGet idx _ =>
    cases h : context.globalKinds[idx]? with
    | none => simp [h] at checked'
    | some _ => simp only [h] at checked'; exact pure_map_shape (guard_then checked')
  | globalSet idx _ =>
    cases h : context.globalKinds[idx]? with
    | none => simp [h] at checked'
    | some _ => simp only [h] at checked'; exact mapM_flow_shape _ stack? flow (guard_then checked')
  | call target =>
    cases h : context.callSignature? target with
    | none => simp [h] at checked'
    | some _ => simp only [h] at checked'; exact mapM_flow_shape _ stack? flow checked'
  | i32Eq => exact mapM_flow_shape _ stack? flow checked'
  | memoryGrow | i32ReinterpretF32 _ | i64ReinterpretF64 _ | f32ReinterpretI32 _ | f64ReinterpretI64 _ =>
    exact mapM_flow_shape _ stack? flow (guard_then checked')
  | i32Eqz | i32Clz | i32Ctz | i32Popcnt | i64Eqz | i64Clz | i64Ctz | i64Popcnt
  | f32Abs | f32Neg | f32Ceil | f32Floor | f32Trunc | f32Nearest | f32Sqrt
  | f64Abs | f64Neg | f64Ceil | f64Floor | f64Trunc | f64Nearest | f64Sqrt
  | f32ConvertI32S | f32ConvertI32U | f32ConvertI64S | f32ConvertI64U
  | f64ConvertI32S | f64ConvertI32U | f64ConvertI64S | f64ConvertI64U
  | f32DemoteF64 | f64PromoteF32 =>
    exact checkUnary_shape checked'
  | i32WrapI64 _ | i64ExtendI32S _ | i64ExtendI32U _ | i32Extend8S _ | i32Extend16S _
  | i64Extend8S _ | i64Extend16S _ | i64Extend32S _
  | i32TruncF32S _ | i32TruncF32U _ | i32TruncSatF32S _ | i32TruncSatF32U _
  | i32TruncF64S _ | i32TruncF64U _ | i32TruncSatF64S _ | i32TruncSatF64U _
  | i64TruncF32S _ | i64TruncF32U _ | i64TruncSatF32S _ | i64TruncSatF32U _
  | i64TruncF64S _ | i64TruncF64U _ | i64TruncSatF64S _ | i64TruncSatF64U _ =>
    exact checkUnary_shape (guard_then checked')
  | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
  | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU
  | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU | i32Rotl | i32Rotr
  | i64Eq | i64Ne | i64LtS | i64LtU | i64GtS | i64GtU | i64LeS | i64LeU | i64GeS | i64GeU
  | i64Add | i64Sub | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU
  | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU | i64Rotl | i64Rotr
  | f32Eq | f32Ne | f32Lt | f32Gt | f32Le | f32Ge
  | f32Add | f32Sub | f32Mul | f32Div | f32Min | f32Max | f32Copysign
  | f64Eq | f64Ne | f64Lt | f64Gt | f64Le | f64Ge
  | f64Add | f64Sub | f64Mul | f64Div | f64Min | f64Max | f64Copysign =>
    exact checkBinary_shape checked'
  | f32Load _ | f64Load _ =>
    exact checkLoad_shape checked'
  | i32Load _ _ | i32Load8S _ _ | i32Load8U _ _ | i32Load16S _ _ | i32Load16U _ _
  | i64Load _ _ | i64Load8S _ _ | i64Load8U _ _ | i64Load16S _ _ | i64Load16U _ _
  | i64Load32S _ _ | i64Load32U _ _ =>
    exact checkLoad_shape (guard_then checked')
  | f32Store _ | f64Store _ =>
    exact checkStore_shape checked'
  | i32Store8 _ _ | i32Store16 _ _ | i32Store _ _
  | i64Store8 _ _ | i64Store16 _ _ | i64Store32 _ _ | i64Store _ _ =>
    exact checkStore_shape (guard_then checked')

/-- The single-instruction checker preserves reachability for ordinary
instructions. This exposes the stack-shape fact needed by proofs that reason
about control-flow fallthrough without duplicating opcode validation. -/
theorem checkInstruction_fallthrough_some_of_simple
    (context : CheckContext) (stack : OperandStack) (instruction : Instruction)
    (simple : instruction.hasSimpleFallthrough)
    (flow : Flow)
    (checked : checkInstruction context (some stack) instruction = .ok flow) :
    flow.fallthrough.isSome = true :=
  (checkInstruction_simple_shape context (some stack) instruction simple flow checked).1

/-- Ordinary instructions preserve the absent fallthrough after a terminator. -/
theorem checkInstruction_fallthrough_none_of_unreachable_simple
    (context : CheckContext) (instruction : Instruction) (flow : Flow)
    (simple : instruction.hasSimpleFallthrough)
    (checked : checkInstruction context none instruction = .ok flow) :
    flow.fallthrough = none := by
  have h := (checkInstruction_simple_shape context none instruction simple flow checked).1
  cases hFall : flow.fallthrough with
  | none => rfl
  | some _ => simp [hFall] at h

/-- No instruction can restore a reachable operand stack after checking has
already entered unreachable code. -/
theorem checkInstruction_fallthrough_none_of_unreachable
    (context : CheckContext) (instruction : Instruction) (flow : Flow)
    (checked : checkInstruction context none instruction = .ok flow) :
    flow.fallthrough = none := by
  by_cases simple : instruction.hasSimpleFallthrough
  · exact checkInstruction_fallthrough_none_of_unreachable_simple
      context instruction flow simple checked
  · cases instruction <;> simp only [Instruction.hasSimpleFallthrough] at simple
    all_goals try contradiction
    case block label body =>
      rw [checkInstruction_unfold] at checked; dsimp only at checked
      cases innerChecked : checkInstructions
          { context with labels := { fvarId := label, stack? := none } :: context.labels }
          none body with
      | error err =>
        simp [innerChecked, bind, Except.bind] at checked
      | ok innerFlow =>
        cases innerFall : innerFlow.fallthrough with
        | none =>
          simp [innerChecked, innerFall, pure, Except.pure,
            bind, Except.bind] at checked
          cases checked
          rfl
        | some output =>
          simp [innerChecked, innerFall, pure, Except.pure,
            bind, Except.bind] at checked
    case loop label body =>
      rw [checkInstruction_unfold] at checked; dsimp only at checked
      cases innerChecked : checkInstructions
          { context with labels := { fvarId := label, stack? := none } :: context.labels }
          none body with
      | error err =>
        simp [innerChecked, bind, Except.bind] at checked
      | ok innerFlow =>
        cases innerFall : innerFlow.fallthrough with
        | none =>
          simp [innerChecked, innerFall, pure, Except.pure,
            bind, Except.bind] at checked
          cases checked
          rfl
        | some output =>
          simp [innerChecked, innerFall, pure, Except.pure,
            bind, Except.bind] at checked
    case ifElse thenBody elseBody =>
      rw [checkInstruction_unfold] at checked; dsimp only at checked
      cases thenChecked : checkInstructions context none thenBody with
      | error err =>
        simp [thenChecked, pure, Except.pure, bind, Except.bind] at checked
      | ok thenFlow =>
        cases elseChecked : checkInstructions context none elseBody with
        | error err =>
          simp [thenChecked, elseChecked, pure, Except.pure,
            bind, Except.bind] at checked
        | ok elseFlow =>
          cases thenFall : thenFlow.fallthrough with
          | none =>
            cases elseFall : elseFlow.fallthrough with
            | none =>
              simp [thenChecked, elseChecked, thenFall, elseFall,
                mergeFallthrough, pure, Except.pure, bind, Except.bind] at checked
              cases checked
              rfl
            | some output =>
              simp [thenChecked, elseChecked, thenFall, elseFall,
                mergeFallthrough, pure, Except.pure, bind, Except.bind] at checked
          | some thenOutput =>
            cases elseFall : elseFlow.fallthrough with
            | none =>
              simp [thenChecked, elseChecked, thenFall, elseFall,
                mergeFallthrough, pure, Except.pure, bind, Except.bind] at checked
            | some elseOutput =>
              cases equivalent : stackEquivalent thenOutput elseOutput with
              | false =>
                simp [thenChecked, elseChecked, thenFall, elseFall,
                  mergeFallthrough, equivalent, pure, Except.pure, bind, Except.bind] at checked
              | true =>
                simp [thenChecked, elseChecked, thenFall, elseFall,
                  mergeFallthrough, equivalent, pure, Except.pure, bind, Except.bind] at checked
    case br label =>
      rw [checkInstruction_unfold] at checked; dsimp only at checked
      cases labelLookup : context.findLabel? label with
      | none => simp [labelLookup] at checked
      | some target =>
        simp [labelLookup, pure, Except.pure] at checked
        cases checked
        rfl
    case ret =>
      rw [checkInstruction_unfold] at checked; dsimp only at checked
      simp [pure, Except.pure] at checked
      cases checked
      rfl
    case unreachable =>
      rw [checkInstruction_unfold] at checked; dsimp only at checked
      simp [pure, Except.pure] at checked
      cases checked
      rfl

/-- Checking an empty instruction list preserves the incoming fallthrough. -/
theorem checkInstructions_nil (context : CheckContext) (stack? : Option OperandStack) :
    checkInstructions context stack? [] = .ok { fallthrough := stack? } := by
  rfl

/-- Check the head before the tail and concatenate their outgoing branches in
source order. The tail still runs with absent fallthrough after a terminator. -/
theorem checkInstructions_cons (context : CheckContext) (stack? : Option OperandStack)
    (instruction : Instruction) (rest : List Instruction) :
    checkInstructions context stack? (instruction :: rest) = (do
      let first ← checkInstruction context stack? instruction
      let tail ← checkInstructions context first.fallthrough rest
      return { fallthrough := tail.fallthrough, branches := first.branches ++ tail.branches }) := by
  rfl

theorem checkInstructions_fallthrough_none_of_unreachable
    (context : CheckContext) (instructions : List Instruction) (flow : Flow)
    (checked : checkInstructions context none instructions = .ok flow) :
    flow.fallthrough = none := by
  induction instructions generalizing flow with
  | nil =>
    rw [checkInstructions_nil] at checked
    cases checked
    rfl
  | cons instruction rest ih =>
    rw [checkInstructions_cons] at checked
    cases first : checkInstruction context none instruction with
    | error err => simp [first, bind, Except.bind] at checked
    | ok firstFlow =>
      have firstFall := checkInstruction_fallthrough_none_of_unreachable
        context instruction firstFlow first
      cases tail : checkInstructions context none rest with
      | error err =>
        simp [first, firstFall, tail, bind, Except.bind] at checked
      | ok tailFlow =>
        simp [first, firstFall, tail, pure, Except.pure, bind, Except.bind] at checked
        have fallEq : tailFlow.fallthrough = flow.fallthrough := by
          cases checked
          rfl
        rw [← fallEq]
        exact ih tailFlow tail

def validationContext (index : CheckIndex) (module : Module) (function : Function) :
    CheckContext :=
  let locals := function.params ++ function.locals
  { module
    function
    locals := locals.toList
    localIndex? := some <| locals.foldl
      (init := Std.HashMap.emptyWithCapacity locals.size)
      fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
    index? := some index }

private def validateFunctionWithIndex (index : CheckIndex)
    (module : Module) (function : Function) : Except SymbolicError Unit := do
  let locals := function.params ++ function.locals
  let fvarIds := locals.map (·.fst)
  if let some duplicate := firstDuplicateIndexed? fvarIds then
    throw (.duplicateLocal function.name duplicate)
  let labels := collectLabels function.body
  if let some duplicate := firstDuplicateIndexed? labels.toArray then
    throw (.duplicateLabel function.name duplicate)
  let context := validationContext index module function
  let flow ← checkInstructions context (some []) function.body
  if let some label := flow.branches.head? then
    throw (.escapingBranch function.name label)
  if let some actual := flow.fallthrough then
    let expected := function.results.toList
    unless stackMatches actual expected do
      throw (.stackMismatch function.name expected actual)

@[no_expose] def validateFunction (module : Module) (function : Function) : Except SymbolicError Unit :=
  validateFunctionWithIndex module.checkIndex module function

/-- The exact validation components used by `validateFunction` suffice to
reconstruct its success result. -/
theorem validateFunction_ok_of_nodup
    (module : Module) (function : Function)
    (localsUnique : ((function.params ++ function.locals).map (·.fst)).toList.Nodup)
    (labelsUnique : (collectLabels function.body).Nodup)
    (flow : Flow)
    (checked : checkInstructions (validationContext module.checkIndex module function)
      (some []) function.body = .ok flow)
    (noEscapingBranch : flow.branches.head? = none)
    (resultStackValid : ∀ actual, flow.fallthrough = some actual →
      stackMatches actual function.results.toList = true) :
    validateFunction module function = .ok () := by
  have noLocalDuplicate :
      firstDuplicateIndexed? (function.params.map (·.fst) ++ function.locals.map (·.fst)) = none := by
    apply firstDuplicateIndexed?_none_of_nodup
    simpa [Array.map_append] using localsUnique
  have noLabelDuplicate : firstDuplicateIndexed? (collectLabels function.body).toArray = none := by
    apply firstDuplicateIndexed?_none_of_nodup
    simpa using labelsUnique
  unfold validateFunction validateFunctionWithIndex
  simp only [Bind.bind, Except.bind]
  simp [noLocalDuplicate, noLabelDuplicate, checked, noEscapingBranch]
  cases fallthrough : flow.fallthrough with
  | none => rfl
  | some actual =>
      have stackValid := resultStackValid actual fallthrough
      simp [stackValid]
      rfl

/-- A validated function has distinct local names, which is the condition
needed for its checker local-index lookup to agree with every declaration. -/
theorem localNamesNodup_of_validateFunction
    (module : Module) (function : Function)
    (validated : validateFunction module function = .ok ()) :
    ((function.params ++ function.locals).toList.map (fun entry => entry.1.name)).Nodup := by
  have valid : validateFunctionWithIndex module.checkIndex module function = .ok () := by
    simpa only [validateFunction] using validated
  unfold validateFunctionWithIndex at valid
  simp only [Bind.bind, Except.bind] at valid
  let ids := function.params.map (·.fst) ++ function.locals.map (·.fst)
  cases duplicate : firstDuplicateIndexed? ids with
  | some _ => simp [duplicate, ids] at valid
  | none =>
      have idsUnique : ids.toList.Nodup := firstDuplicateIndexed?_none_nodup ids duplicate
      have namesUnique : (ids.toList.map (·.name)).Nodup :=
        fvarNames_nodup_of_nodup ids.toList idsUnique
      simpa [ids, Array.toList_append, Array.toList_map, List.map_append,
        List.map_map, Function.comp_def] using namesUnique

/-- Successful function validation exposes the body checker result under the
same context used by `validateFunction`. -/
theorem checkInstructions_ok_of_validateFunction
    (module : Module) (function : Function)
    (validated : validateFunction module function = .ok ()) :
    ∃ flow, checkInstructions (validationContext module.checkIndex module function)
      (some []) function.body = .ok flow := by
  have valid : validateFunctionWithIndex module.checkIndex module function = .ok () := by
    simpa only [validateFunction] using validated
  unfold validateFunctionWithIndex at valid
  simp only [Bind.bind, Except.bind] at valid
  cases localDuplicate : firstDuplicateIndexed?
      (function.params.map (·.fst) ++ function.locals.map (·.fst)) with
  | some duplicate => simp [localDuplicate] at valid
  | none =>
      cases labelDuplicate : firstDuplicateIndexed? (collectLabels function.body).toArray with
      | some duplicate => simp [localDuplicate, labelDuplicate] at valid
      | none =>
          cases bodyChecked : checkInstructions
              (validationContext module.checkIndex module function) (some []) function.body with
          | error error => simp [localDuplicate, labelDuplicate, bodyChecked] at valid
          | ok flow => exact ⟨flow, rfl⟩

private theorem listFoldlM_ok_of_mem {α : Type} (items : List α)
    (run : α → Except SymbolicError Unit)
    (finished : items.foldlM (fun _ item => run item) PUnit.unit = .ok PUnit.unit)
    {item : α} (member : item ∈ items) :
    run item = .ok () := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with same | member
      · subst item
        cases headResult : run head with
        | error error =>
            simp [List.foldlM_cons, headResult, Bind.bind, Except.bind] at finished
        | ok result => cases result; rfl
      · cases headResult : run head with
        | error error =>
            simp [List.foldlM_cons, headResult, Bind.bind, Except.bind] at finished
        | ok result =>
            cases result
            have tailFinished :
                tail.foldlM (fun _ item => run item) PUnit.unit = .ok PUnit.unit := by
              simpa [List.foldlM_cons, headResult, Bind.bind, Except.bind] using finished
            exact ih tailFinished member

/-- Validate all module identities and every function's semantic operand stack. -/
@[no_expose] def validateModule (module : Module) : Except SymbolicError Unit := do
  let index := module.checkIndex
  validateModuleShapeWithIndex index module
  validateLazyCacheInitializers module
  module.functions.forM (validateFunctionWithIndex index module)

/-- A validated module validates each function under the module's shared
index. -/
theorem validateFunction_ok_of_validateModule
    (module : Module) (function : Function)
    (validated : validateModule module = .ok ())
    (member : function ∈ module.functions.toList) :
    validateFunction module function = .ok () := by
  unfold validateModule at validated
  simp only [Bind.bind, Except.bind] at validated
  cases shape : validateModuleShapeWithIndex module.checkIndex module with
  | error error => simp [shape] at validated
  | ok _ =>
      cases initializers : validateLazyCacheInitializers module with
      | error error => simp [shape, initializers] at validated
      | ok _ =>
          have allFunctions :
              module.functions.forM (validateFunctionWithIndex module.checkIndex module) = .ok () := by
            simpa [shape, initializers] using validated
          have listFunctions :
              module.functions.toList.foldlM
                (fun _ function => validateFunction module function) PUnit.unit = .ok PUnit.unit := by
            simpa [validateFunction, Array.forM, Array.foldlM_toList] using allFunctions
          exact listFoldlM_ok_of_mem _ _ listFunctions member

/-- Successful symbolic validation exposes the complete public lazy-cache
initializer summary.  Consumers need not unfold the validator's private
indexed module-shape loop. -/
theorem lazyCacheInitializersValid_of_validateModule
    {module : Module}
    (validated : validateModule module = .ok ()) :
    module.lazyCacheInitializersValid = true := by
  unfold validateModule at validated
  simp only [Bind.bind, Except.bind] at validated
  cases shape : validateModuleShapeWithIndex module.checkIndex module with
  | error error => simp [shape] at validated
  | ok value =>
      simp only [shape] at validated
      cases initializers : validateLazyCacheInitializers module with
      | error error => simp [initializers] at validated
      | ok value =>
          unfold validateLazyCacheInitializers at initializers
          split at initializers <;> simp_all

/-- Validated initializer names are unique in their authoritative source
order. -/
theorem initializerNamesUnique_of_validateModule
    {module : Module}
    (validated : validateModule module = .ok ()) :
    listAllUnique module.initializers.toList = true := by
  have valid := lazyCacheInitializersValid_of_validateModule validated
  simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at valid
  exact valid.1

/-- Every validated initializer has a public declaration signature with one
result.  This is the proof-facing accessor used by lazy-cache layout
refinement; callers never inspect the validator's private `CheckIndex`. -/
theorem initializerResultKind_of_validateModule
    {module : Module}
    (validated : validateModule module = .ok ())
    {declaration : Name}
    (member : declaration ∈ module.initializers.toList) :
    ∃ kind,
      (module.callSignature? (.declaration declaration)).bind
          (·.results[0]?) = some kind := by
  have valid := lazyCacheInitializersValid_of_validateModule validated
  simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at valid
  have allValid := valid.2
  have declarationValid :=
    (Array.all_eq_true'.mp allValid) declaration (by simpa using member)
  cases signatureEq : module.callSignature? (.declaration declaration) with
  | none => simp [signatureEq] at declarationValid
  | some signature =>
      have signatureValid :
          signature.params = #[] ∧ signature.results.size = 1 := by
        simpa [signatureEq] using declarationValid
      have resultSize : signature.results.size = 1 := by
        exact signatureValid.2
      have resultPresent : 0 < signature.results.size := by omega
      exact ⟨signature.results[0], by simp [resultPresent]⟩

/-- For a valid module the linker's count is the number of lazy-cache globals. -/
theorem Module.cacheGlobalKinds_size_of_validateModule
    {module : Module}
    (validated : validateModule module = .ok ()) :
    module.cacheGlobalKinds.size = module.cacheGlobalCount := by
  have step : ∀ (names : List Lean.Name) (kinds : Array AbiKind),
      (∀ name ∈ names, name ∈ module.initializers.toList) →
      (names.foldl (fun kinds name =>
        match module.callSignature? (.declaration name) with
        | some signature =>
            match signature.results[0]? with
            | some result => (kinds.push .uint32).push result
            | none => kinds
        | none => kinds) kinds).size = kinds.size + 2 * names.length := by
    intro names
    induction names with
    | nil => intro kinds _; simp
    | cons name names ih =>
      intro kinds inside
      obtain ⟨kind, found⟩ :=
        initializerResultKind_of_validateModule validated (inside name (by simp))
      rw [List.foldl_cons, ih _ fun other mem => inside other (by simp [mem])]
      cases signatureEq : module.callSignature? (.declaration name) with
      | none => simp [signatureEq] at found
      | some signature =>
        have result : signature.results[0]? = some kind := by
          simpa [signatureEq] using found
        simp only [result, Array.size_push, List.length_cons]
        omega
  unfold Module.cacheGlobalKinds Module.cacheGlobalCount
  rw [← Array.foldl_toList, step _ _ fun _ mem => mem]
  simp

/-! ### The module inputs to indexed function validation -/

section
variable {left right : Module}

private def under (idx : CheckIndex) (m : Module) (f : Function)
    (ls : List LabelTarget) : CheckContext :=
  {validationContext idx m f with labels := ls}

set_option maxHeartbeats 3000000 in
private theorem checkIndexed_eq (idx : CheckIndex) (f : Function) (updated : List Instruction)
    (memory : left.memory = right.memory) (ls : List LabelTarget)
    (stack : Option OperandStack) (code : List Instruction) :
    checkInstructions (under idx left f ls) stack code =
      checkInstructions (under idx right {f with body := updated} ls) stack code := by
  cases code with
  | nil => rfl
  | cons op rest =>
    have tail := fun stk => checkIndexed_eq idx f updated memory ls stk rest
    have one : checkInstruction (under idx left f ls) stack op =
        checkInstruction (under idx right {f with body := updated} ls) stack op := by
      cases op
      case block label body =>
        have nested := checkIndexed_eq idx f updated memory (⟨label,stack⟩ :: ls) stack body
        rw [checkInstruction_unfold, checkInstruction_unfold]
        dsimp only [under] at nested ⊢
        rw [nested]
        rfl
      case loop label body =>
        have nested := checkIndexed_eq idx f updated memory (⟨label,stack⟩ :: ls) stack body
        rw [checkInstruction_unfold, checkInstruction_unfold]
        dsimp only [under] at nested ⊢
        rw [nested]
        rfl
      case ifElse a b =>
        have thn := fun stk => checkIndexed_eq idx f updated memory ls stk a
        have els := fun stk => checkIndexed_eq idx f updated memory ls stk b
        rw [checkInstruction_unfold, checkInstruction_unfold]
        dsimp only
        simp only [thn, els]
        rfl
      all_goals
        first
        | rfl
        | (cases left; cases right; cases memory; rfl)
    simp only [checkInstructions_cons, one, tail]
termination_by sizeOf code
decreasing_by all_goals simp_wf; omega

/-- Replacing other function bodies cannot affect the indexed validator
when the lookup tables and memory are preserved. Includes error results. -/
theorem validateFunction_context_eq (f : Function)
    (index : left.checkIndex = right.checkIndex) (memory : left.memory = right.memory) :
    validateFunction left f = validateFunction right f := by
  have same := checkIndexed_eq right.checkIndex f f.body memory [] (some []) f.body
  unfold validateFunction validateFunctionWithIndex
  rw [index]
  change checkInstructions (validationContext right.checkIndex left f) (some []) f.body =
    checkInstructions (validationContext right.checkIndex right f) (some []) f.body at same
  simp only [same]

end

/-! ### Reachable branches in the validator flow -/

theorem checkInstruction_branches_nil_of_simple
    (context : CheckContext) (stack : Option OperandStack) (instruction : Instruction)
    (simple : instruction.hasSimpleFallthrough) (flow : Flow)
    (checked : checkInstruction context stack instruction = .ok flow) :
    flow.branches = [] :=
  (checkInstruction_simple_shape context stack instruction simple flow checked).2

mutual

/-- Successful checks from an absent stack have no reachable branch entries,
including when the instruction checks nested structured bodies. -/
theorem checkInstruction_branches_nil_of_unreachable
    : ∀ (context : CheckContext) (instruction : Instruction) (flow : Flow),
      checkInstruction context none instruction = .ok flow → flow.branches = [] := by
  intro context instruction flow checked
  by_cases simple : instruction.hasSimpleFallthrough
  · exact checkInstruction_branches_nil_of_simple context none instruction simple flow checked
  cases instruction
  case block label body =>
    rw [checkInstruction_unfold] at checked; dsimp only at checked
    let nested := { context with labels := { fvarId := label, stack? := none } :: context.labels }
    cases inner : checkInstructions nested none body with
    | error err => simp [nested, inner,
        bind, Except.bind] at checked
    | ok innerFlow =>
      have innerFall := checkInstructions_fallthrough_none_of_unreachable
        nested body innerFlow inner
      have innerBranches := checkInstructions_branches_nil_of_unreachable
        nested body innerFlow inner
      simp [nested, inner, innerFall, innerBranches,
        pure, Except.pure, bind, Except.bind] at checked
      cases checked
      rfl
  case loop label body =>
    rw [checkInstruction_unfold] at checked; dsimp only at checked
    let nested := { context with labels := { fvarId := label, stack? := none } :: context.labels }
    cases inner : checkInstructions nested none body with
    | error err => simp [nested, inner,
        bind, Except.bind] at checked
    | ok innerFlow =>
      have innerFall := checkInstructions_fallthrough_none_of_unreachable
        nested body innerFlow inner
      have innerBranches := checkInstructions_branches_nil_of_unreachable
        nested body innerFlow inner
      simp [nested, inner, innerFall, innerBranches,
        pure, Except.pure, bind, Except.bind] at checked
      cases checked
      rfl
  case ifElse thenBody elseBody =>
    rw [checkInstruction_unfold] at checked; dsimp only at checked
    cases thenCheck : checkInstructions context none thenBody with
    | error err => simp [thenCheck, pure, Except.pure,
        bind, Except.bind] at checked
    | ok thenFlow =>
      have thenFall := checkInstructions_fallthrough_none_of_unreachable
        context thenBody thenFlow thenCheck
      have thenBranches := checkInstructions_branches_nil_of_unreachable
        context thenBody thenFlow thenCheck
      cases elseCheck : checkInstructions context none elseBody with
      | error err => simp [thenCheck,
          elseCheck, pure, Except.pure, bind, Except.bind] at checked
      | ok elseFlow =>
        have elseFall := checkInstructions_fallthrough_none_of_unreachable
          context elseBody elseFlow elseCheck
        have elseBranches := checkInstructions_branches_nil_of_unreachable
          context elseBody elseFlow elseCheck
        simp [thenCheck, thenFall, thenBranches,
          elseCheck, elseFall, elseBranches, mergeFallthrough, pure,
          Except.pure, bind, Except.bind] at checked
        cases checked
        rfl
  case br label =>
    rw [checkInstruction_unfold] at checked; dsimp only at checked
    cases labelLookup : context.findLabel? label with
    | none => simp [labelLookup] at checked
    | some target =>
      simp [labelLookup, pure, Except.pure] at checked
      cases checked
      rfl
  case ret =>
    rw [checkInstruction_unfold] at checked; dsimp only at checked
    simp [pure, Except.pure] at checked
    cases checked
    rfl
  case unreachable =>
    rw [checkInstruction_unfold] at checked; dsimp only at checked
    simp [pure, Except.pure] at checked
    cases checked
    rfl
  all_goals exact False.elim (simple trivial)
termination_by context instruction flow _checked => sizeOf instruction
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem checkInstructions_branches_nil_of_unreachable
    : ∀ (context : CheckContext) (instructions : List Instruction) (flow : Flow),
      checkInstructions context none instructions = .ok flow → flow.branches = [] := by
  intro context instructions flow checked
  cases instructions with
  | nil =>
    rw [checkInstructions_nil] at checked
    cases checked
    rfl
  | cons instruction rest =>
    rw [checkInstructions_cons] at checked
    cases first : checkInstruction context none instruction with
    | error err => simp [first, bind, Except.bind] at checked
    | ok firstFlow =>
      have firstFall := checkInstruction_fallthrough_none_of_unreachable
        context instruction firstFlow first
      have firstBranches := checkInstruction_branches_nil_of_unreachable
        context instruction firstFlow first
      cases tail : checkInstructions context none rest with
      | error err =>
        simp [first, firstFall, tail,
          bind, Except.bind] at checked
      | ok tailFlow =>
        have tailBranches := checkInstructions_branches_nil_of_unreachable
          context rest tailFlow tail
        simp [first, firstFall, firstBranches, tail, tailBranches, pure,
          Except.pure, bind, Except.bind] at checked
        cases checked
        rfl
termination_by context instructions flow _checked => sizeOf instructions
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

end



private theorem validator_bind_ok {α β : Type} {act : Except SymbolicError α}
    {k : α → Except SymbolicError β} {b : β}
    (ok : (act >>= k) = .ok b) : ∃ a, act = .ok a ∧ k a = .ok b := by
  cases act with
  | error => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

/-- Appending outer labels preserves existing successful checks. A
branch must have found its original target in the old prefix. -/
theorem checkInstructions_append_labels
    {context : CheckContext} {stack : Option OperandStack} {code : List Instruction}
    {flow : Flow} (ok : checkInstructions context stack code = .ok flow)
    (extra : List LabelTarget) :
    checkInstructions {context with labels := context.labels ++ extra} stack code =
      .ok flow := by
  cases code with
  | nil => exact ok
  | cons op rest =>
    rw [checkInstructions_cons] at ok ⊢
    obtain ⟨f,first,after⟩ := validator_bind_ok ok
    obtain ⟨g,last,result⟩ := validator_bind_ok after
    have one : checkInstruction {context with labels := context.labels ++ extra}
        stack op = .ok f := by
      cases op
      case br x =>
        rw [checkInstruction_unfold] at first ⊢
        dsimp only at first ⊢
        cases found : context.findLabel? x with
        | none => simp [found] at first
        | some target =>
          have kept : ({context with labels := context.labels ++ extra} : CheckContext).findLabel? x =
              some target := by
            unfold CheckContext.findLabel? at found ⊢
            simp [List.find?_append, found]
          simp only [found, kept] at first ⊢
          exact first
      case block label body | loop label body =>
        rw [checkInstruction_unfold] at first ⊢
        dsimp only at first ⊢
        obtain ⟨inner,done,more⟩ := validator_bind_ok first
        have carried := checkInstructions_append_labels done extra
        change checkInstructions {context with
          labels := ⟨label,stack⟩ :: (context.labels ++ extra)} stack body =
            .ok inner at carried
        simp only [carried, bind, Except.bind]
        exact more
      case ifElse a b =>
        rw [checkInstruction_unfold] at first ⊢
        dsimp only at first ⊢
        obtain ⟨stk,input,checked⟩ := validator_bind_ok first
        obtain ⟨lhs,hleft,checked⟩ := validator_bind_ok checked
        obtain ⟨rhs,hright,done⟩ := validator_bind_ok checked
        have l := checkInstructions_append_labels hleft extra
        have r := checkInstructions_append_labels hright extra
        simp only [input,l,r,bind,Except.bind]
        exact done
      all_goals exact first
    have more := checkInstructions_append_labels last extra
    rw [one]
    simp only [bind, Except.bind, more]
    exact result
termination_by sizeOf code
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

/-- The checker never consults the original function body while
validating its replacement in the same indexed context. -/
theorem checkInstructions_change_body (index : CheckIndex) (m : Module) (f : Function)
    (updated code : List Instruction) (stack : Option OperandStack) :
    checkInstructions (validationContext index m f) stack code =
      checkInstructions (validationContext index m {f with body := updated}) stack code :=
  checkIndexed_eq index f updated (left := m) (right := m) rfl [] stack code

/-- The validator supplies all the invariants needed to validate a
body transformation that preserves the function header. -/
theorem validateFunction_facts {m : Module} {f : Function}
    (valid : validateFunction m f = .ok ()) :
    ((f.params ++ f.locals).map (·.fst)).toList.Nodup ∧
    (collectLabels f.body).Nodup ∧
    ∃ flow, checkInstructions (validationContext m.checkIndex m f) (some []) f.body =
        .ok flow ∧ flow.branches = [] ∧ ∀ stack, flow.fallthrough = some stack →
          stackMatches stack f.results.toList = true := by
  obtain ⟨flow, checked⟩ := checkInstructions_ok_of_validateFunction m f valid
  unfold validateFunction validateFunctionWithIndex at valid
  cases ids : firstDuplicateIndexed? ((f.params ++ f.locals).map (·.fst)) with
  | some x => simp only [ids, bind, Except.bind] at valid; cases valid
  | none =>
    refine ⟨firstDuplicateIndexed?_none_nodup _ ids,?_⟩
    cases labels : firstDuplicateIndexed? (collectLabels f.body).toArray with
    | some x => simp only [ids, labels, bind, Except.bind] at valid; cases valid
    | none =>
      refine ⟨by simpa using firstDuplicateIndexed?_none_nodup _ labels,flow,checked,?_⟩
      simp only [ids, labels, checked, bind, Except.bind] at valid
      cases branches : flow.branches with
      | cons x xs => simp [branches] at valid
      | nil =>
        refine ⟨rfl,?_⟩
        intro stack fall
        cases matchStack : stackMatches stack f.results.toList with
        | false => simp [branches, fall, matchStack] at valid
        | true => rfl


/-! ### Indexed name resolution on validated modules -/

private abbrev LocalTable := Std.HashMap Name AbiKind
private def putLocal (t : LocalTable) (p : FVarId × AbiKind) := t.insert p.1.name p.2

private theorem putLocal_away (xs : LocalKinds) (t : LocalTable) (n : Name)
    (absent : n ∉ xs.map (·.1.name)) :
    (xs.foldl putLocal t).get? n = t.get? n := by
  induction xs generalizing t with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    rw [List.foldl_cons, ih _ absent.2]
    unfold putLocal
    rw [Std.HashMap.get?_insert]
    simp [Ne.symm absent.1]

private theorem putLocal_mem (xs : LocalKinds) (t : LocalTable) (entry : FVarId × AbiKind)
    (unique : (xs.map (·.1.name)).Nodup) (member : entry ∈ xs) :
    (xs.foldl putLocal t).get? entry.1.name = some entry.2 := by
  induction xs generalizing t with
  | nil => cases member
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.foldl_cons]
    rcases List.mem_cons.mp member with rfl | more
    · rw [putLocal_away _ _ _ unique.1]
      unfold putLocal
      rw [Std.HashMap.get?_insert]
      simp
    · exact ih _ unique.2 more

/-- The local index resolves every parameter and local in a validated
function, independently of the enclosing label stack. -/
theorem validationContext_localKind_of_nodup (index : CheckIndex) (m : Module)
    (f : Function) (labels : List LabelTarget)
    (unique : ((f.params ++ f.locals).toList.map (·.1.name)).Nodup)
    (entry : FVarId × AbiKind) (member : entry ∈ (f.params ++ f.locals).toList) :
    ({validationContext index m f with labels}).localKind? entry.1 = some entry.2 := by
  have found := putLocal_mem _ (Std.HashMap.emptyWithCapacity (f.params ++ f.locals).size)
    entry unique member
  rw [Array.foldl_toList] at found
  exact found

private theorem shape_throw {α β : Type} (e : SymbolicError) (k : α → Except SymbolicError β) :
    ((throw e : Except SymbolicError α) >>= k) = .error e := rfl

set_option maxHeartbeats 1000000 in
private theorem declarationNames_nodup {m : Module} (ok : validateModule m = .ok ()) :
    ((m.imports.filterMap (·.declaration?)) ++ (m.functions.map (·.name))).toList.Nodup := by
  apply firstDuplicateIndexed?_none_nodup
  unfold validateModule at ok
  obtain ⟨_,shape,_⟩ := validator_bind_ok ok
  cases dup : firstDuplicateIndexed?
      (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) with
  | none => rfl
  | some name =>
    simp only [validateModuleShapeWithIndex, dup, shape_throw] at shape
    repeat' first
      | contradiction
      | obtain ⟨_,_,shape⟩ := validator_bind_ok shape
      | split at shape

private abbrev CallTable := Std.HashMap Name Signature

private def addExternal (t : CallTable) (i : Import) : CallTable :=
  match i.declaration? with
  | some n => insertDeclarationCall t n i.signature
  | none => t

private def addFunction (t : CallTable) (f : Function) : CallTable :=
  insertDeclarationCall t f.name f.signature

private theorem freshCall (t : CallTable) (n k : Name) (s : Signature)
    (fresh : n ∉ t) (ne : k ≠ n) : n ∉ insertDeclarationCall t k s := by
  unfold insertDeclarationCall
  split
  · exact fresh
  · simp [fresh, ne]

private theorem external_fresh (imports : List Import) (t : CallTable) (n : Name)
    (fresh : n ∉ t) (absent : n ∉ imports.filterMap (·.declaration?)) :
    n ∉ imports.foldl addExternal t := by
  induction imports generalizing t with
  | nil => exact fresh
  | cons i is ih =>
    rw [List.foldl_cons]
    apply ih
    · unfold addExternal
      split
      case h_1 k someName =>
        apply freshCall _ _ _ _ fresh
        intro eq
        subst k
        exact absent (List.mem_filterMap.mpr ⟨i, by simp, someName⟩)
      · exact fresh
    · intro mem
      obtain ⟨j,member,hit⟩ := List.mem_filterMap.mp mem
      exact absent (List.mem_filterMap.mpr ⟨j,List.mem_cons_of_mem _ member,hit⟩)

private theorem functions_keep (fs : List Function) (t : CallTable) (n : Name)
    (miss : n ∉ fs.map (·.name)) :
    (fs.foldl addFunction t).get? n = t.get? n := by
  induction fs generalizing t with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    rw [List.foldl_cons, ih _ miss.2]
    unfold addFunction insertDeclarationCall
    split
    · rfl
    · rw [Std.HashMap.get?_insert]
      simp [Ne.symm miss.1]

private theorem functions_find (fs : List Function) (t : CallTable) (f : Function)
    (fresh : f.name ∉ t) (unique : (fs.map (·.name)).Nodup) (mem : f ∈ fs) :
    (fs.foldl addFunction t).get? f.name = some f.signature := by
  induction fs generalizing t with
  | nil => cases mem
  | cons g gs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl | member
    · rw [functions_keep _ _ _ unique.1]
      unfold addFunction insertDeclarationCall
      rw [if_neg (by simpa using fresh), Std.HashMap.get?_insert]
      simp
    · apply ih _ _ unique.2 member
      apply freshCall _ _ _ _ fresh
      intro same
      exact unique.1 (List.mem_map.mpr ⟨_, member, same.symm⟩)

/-- Every validated function sees its own signature at a self-call,
including in the presence of unrelated runtime and foreign imports. -/
theorem checkIndex_self_of_validateModule (m : Module) (f : Function)
    (ok : validateModule m = .ok ()) (member : f ∈ m.functions.toList) :
    m.checkIndex.callSignature? (.declaration f.name) = some f.signature := by
  have unique := declarationNames_nodup ok
  rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at unique
  have absent : f.name ∉ m.imports.toList.filterMap (·.declaration?) := by
    intro mem
    exact unique.2.2 _ mem _ (List.mem_map.mpr ⟨_,member,rfl⟩) rfl
  let start : CallTable := Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size)
  have fresh := external_fresh m.imports.toList start _ (by simp [start]) absent
  have found := functions_find _ _ _ fresh unique.2.1 member
  rw [Array.foldl_toList, Array.foldl_toList] at found
  exact found


/-! ### Reconstruction under a body-only transformation -/

private theorem forM_ok_of_all (xs : Array Function) (check : Function → Except SymbolicError Unit)
    (all : ∀ f ∈ xs.toList, check f = .ok ()) : xs.forM check = .ok () := by
  simp only [Array.forM, ← Array.foldlM_toList]
  generalize xs.toList = fs at all ⊢
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have first := all f (by simp)
    have rest := ih (fun g mem => all g (List.mem_cons_of_mem _ mem))
    simp only [List.foldlM_cons, first, bind, Except.bind, rest]

private theorem sameModuleShape (m : Module) (fs : Array Function)
    (names : fs.map (·.name) = m.functions.map (·.name))
    (runtime : collectRuntimeOps fs = collectRuntimeOps m.functions)
    (index : {m with functions := fs}.checkIndex = m.checkIndex) :
    validateModuleShape {m with functions := fs} = validateModuleShape m := by
  unfold validateModuleShape
  rw [index]
  simp (config := {zeta := false}) only [validateModuleShapeWithIndex, names, runtime]
  rfl

/-- Revalidate transformed functions against the original shared context.
Name order, the runtime import order, the checker index and initializer
checks account for every module-level dependency on the function table. -/
theorem validateModule_replaceFunctions (m : Module) (fs : Array Function)
    (valid : validateModule m = .ok ())
    (names : fs.map (·.name) = m.functions.map (·.name))
    (runtime : collectRuntimeOps fs = collectRuntimeOps m.functions)
    (index : {m with functions := fs}.checkIndex = m.checkIndex)
    (cache : {m with functions := fs}.lazyCacheInitializersValid = m.lazyCacheInitializersValid)
    (checked : ∀ f ∈ fs.toList, validateFunction m f = .ok ()) :
    validateModule {m with functions := fs} = .ok () := by
  let output := {m with functions := fs}
  have shape : validateModuleShape output = .ok () := by
    rw [sameModuleShape m fs names runtime index]
    obtain ⟨u,ok,_⟩ := validator_bind_ok valid
    cases u
    exact ok
  have lazyOk : validateLazyCacheInitializers output = .ok () := by
    have yes : output.lazyCacheInitializersValid = true :=
      cache.trans (lazyCacheInitializersValid_of_validateModule valid)
    simp [validateLazyCacheInitializers, yes]
    rfl
  have all : output.functions.forM (validateFunction output) = .ok () := by
    apply forM_ok_of_all
    intro f member
    rw [validateFunction_context_eq f (left := output) (right := m) index rfl]
    exact checked _ member
  change (do validateModuleShape output
             validateLazyCacheInitializers output
             output.functions.forM (validateFunction output)) = .ok ()
  rw [shape, lazyOk, all]
  rfl


end Fir.Wasm

module

public import Fir.Wasm.Emit.ResidentLinker
meta import Fir.Wasm.Emit.ResidentLinker

@[expose] public section

namespace Fir.Wasm.Emit.ResidentPanicReport

open Fir.Wasm
open Fir.Wasm.Concrete
open Lean

/-!
# Panic report range

An optional range of exported memory in which a module with no imports records
panic messages for its host. The range starts with two little-endian 32-bit
words, both initially zero: the number of committed payload bytes and an
overflow flag. The payload is a sequence of records in append order, each a
little-endian 32-bit byte count followed by that many message bytes.

The first message that does not fit sets the overflow flag. That message and
every later one are skipped until reset, so the payload is always a complete
prefix of the messages reported since the last reset.

Enabling reports takes three steps around the ordinary linker, which stays
unaware of them:

* `installFunctions` adds append and reset to the module before linking. It
  also replaces a `panicCore` import by a function that reports and returns
  the default, so the linker's trapping fallback has nothing left to install;
* `installBounds` replaces the linked silent array operations by the same
  bodies with a report call in the out-of-bounds arm;
* `reserveRange` runs last. It sizes the initial memory and makes the end of
  the range a permanent lower bound on the heap frontier. The linker itself
  requires one-page `ResidentRuntime.residentMemory`, hence the memory cannot
  be enlarged earlier.

`link` performs the whole sequence. All steps are driven by one `Descriptor`.
Its JSON form configures the host reader,
`integration/talos/artifact/panic-report-reader.mjs`.
-/

/-- Version of the header, record format and overflow rule described above. -/
def version : String := "fir.panic-report/v1"

def memoryExport : String := "memory"
def appendName : Name := `fir_panic_report_append
def appendBoundsName : Name := `fir_panic_report_append_bounds
def resetName : Name := `fir_panic_report_reset

def usedOffset : Nat := 0
def overflowOffset : Nat := 4
def reportHeaderBytes : Nat := 8
def recordHeaderBytes : Nat := 4

structure Config where
  /-- Low memory reserved by linked providers, for example 65,536 bytes for the
  C math provider in `integration/wasm-runtime`. -/
  reservedPrefix : Nat := 0
  /-- Payload bytes, including four for each record's byte count. Rounded up to
  the heap alignment. -/
  capacity : Nat
  deriving Repr

/-- An aligned byte range `[start, start + byteLength)`, header included. -/
structure Descriptor where
  start : Nat
  byteLength : Nat
  deriving BEq, Repr

def Descriptor.finish (descriptor : Descriptor) : Nat :=
  descriptor.start + descriptor.byteLength

def Descriptor.capacity (descriptor : Descriptor) : Nat :=
  descriptor.byteLength - reportHeaderBytes

def Descriptor.toJson (descriptor : Descriptor) : Json := Json.mkObj [
  ("version", version),
  ("memoryExport", memoryExport),
  ("start", descriptor.start),
  ("byteLength", descriptor.byteLength),
  ("resetExport", resetName.toString)]

inductive Error where
  | invalidInput (error : SymbolicError)
  | rangeTooLarge (finish : Nat)
  | reservedDeclaration (name : Name)
  | incompatibleMemory
  | dataSegmentOverlap (index : Nat)
  | missingFunctions
  | unrecognizedAllocator
  | pendingCacheSets
  | incompatiblePanic
  | trappingPanic
  | silentBounds (name : Name)
  | linker (error : Source.CompileError)
  | invalidOutput (error : SymbolicError)
  deriving Repr

private def u32 (value : Nat) : UInt32 := UInt32.ofNat value

private def alignUp (value : Nat) : Nat :=
  (value + target.heapAlignment - 1) / target.heapAlignment * target.heapAlignment

private def pageBytes : Nat := 65536

private def segmentEnd (segment : DataSegment) : Nat :=
  segment.offset.toNat + segment.bytes.size

/--
Place the range after the provider prefix, every static data segment and the
allocator's free-list table, which ends at `heapBase`. The arithmetic is exact;
the only possible failure is a range that wasm32 addresses cannot represent.
-/
@[no_expose] def place (config : Config) (dataSegments : Array DataSegment) :
    Except Error Descriptor := do
  let low := dataSegments.foldl (fun low segment => max low (segmentEnd segment))
    (max heapBase config.reservedPrefix)
  let descriptor : Descriptor := {
    start := alignUp low
    byteLength := alignUp (reportHeaderBytes + config.capacity) }
  unless descriptor.finish < UInt32.size do
    throw (.rangeTooLarge descriptor.finish)
  return descriptor

private def messageParam : FVarId := ⟨`message⟩
private def usedLocal : FVarId := ⟨`used⟩
private def remainingLocal : FVarId := ⟨`remaining⟩
private def lengthLocal : FVarId := ⟨`length⟩
private def recordLocal : FVarId := ⟨`record⟩
private def indexLocal : FVarId := ⟨`index⟩
private def copyLoop : FVarId := ⟨`copyLoop⟩

private def requireField (offset : Nat) (expected : UInt32) : List Instruction := [
  .localGet messageParam,
  .i32Load .uint32 (u32 offset),
  .i32Const .uint32 expected,
  .i32Ne,
  .ifElse [.unreachable] []]

private def appendLocals : Array (FVarId × AbiKind) := #[
  (usedLocal, .uint32), (remainingLocal, .uint32), (recordLocal, .uint32)]

/--
Write one record of `length` bytes and return, or set the overflow flag and
return. `copy` stores the bytes at `recordLocal + recordHeaderBytes`. Room is
checked by subtraction before any write, and the used count is stored last, so
a trap at any point leaves the records committed earlier readable.
-/
private def appendRecord (descriptor : Descriptor) (length : Instruction)
    (copy : List Instruction) : List Instruction := [
    header,
    .i32Load .uint32 (u32 overflowOffset),
    .ifElse [.ret] [],
    header,
    .i32Load .uint32 (u32 usedOffset),
    .localSet usedLocal,
    .i32Const .uint32 (u32 descriptor.capacity),
    .localGet usedLocal,
    .i32Sub,
    .localSet remainingLocal] ++
  overflowWhen [
    .localGet remainingLocal,
    .i32Const .uint32 (u32 recordHeaderBytes),
    .i32LtU] ++
  overflowWhen [
    .localGet remainingLocal,
    .i32Const .uint32 (u32 recordHeaderBytes),
    .i32Sub,
    length,
    .i32LtU] ++ [
    .localGet usedLocal,
    .i32Const .uint32 (u32 (descriptor.start + reportHeaderBytes)),
    .i32Add,
    .localSet recordLocal] ++ copy ++ [
    .localGet recordLocal,
    length,
    .i32Store .uint32 0,
    header,
    .localGet usedLocal,
    .i32Const .uint32 (u32 recordHeaderBytes),
    .i32Add,
    length,
    .i32Add,
    .i32Store .uint32 (u32 usedOffset),
    .ret]
where
  header : Instruction := .i32Const .uint32 (u32 descriptor.start)
  overflowWhen (condition : List Instruction) : List Instruction :=
    condition ++ [.ifElse [
      header,
      .i32Const .uint32 1,
      .i32Store .uint32 (u32 overflowOffset),
      .ret] []]

/--
Record the bytes of one live String object. The caller keeps ownership and
releases the message afterwards. The String layout has no final NUL; interior
zero bytes are copied.
-/
@[no_expose] def appendFunction (descriptor : Descriptor) : Function := {
  name := appendName
  params := #[(messageParam, .object)]
  results := #[]
  locals := appendLocals ++ #[(lengthLocal, .uint32), (indexLocal, .uint32)]
  body :=
    requireField headerKindOffset ObjectKind.string.code ++
    requireField headerAux0Offset stringUtf8Marker ++ [
      .localGet messageParam,
      .i32Load .uint32 (u32 headerAux1Offset),
      .localSet lengthLocal] ++
    appendRecord descriptor (.localGet lengthLocal) [
      .i32Const .uint32 0,
      .localSet indexLocal,
      .loop copyLoop [
        .localGet indexLocal,
        .localGet lengthLocal,
        .i32LtU,
        .ifElse [
          .localGet recordLocal,
          .localGet indexLocal,
          .i32Add,
          .localGet messageParam,
          .localGet indexLocal,
          .i32Add,
          .i32Load8U .uint32 (u32 headerBytes),
          .i32Store8 .uint32 (u32 recordHeaderBytes),
          .localGet indexLocal,
          .i32Const .uint32 1,
          .i32Add,
          .localSet indexLocal,
          .br copyLoop] []]] }

/-- What Lean's runtime reports when `a[i]!` or `a.set! i v` is out of bounds. -/
def boundsMessage : String := "Error: index out of bounds"

/-- Store constant bytes after a record's byte count, eight at a time. -/
private def storeConstant (offset : Nat) : List UInt8 → List Instruction
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      let word := [b7, b6, b5, b4, b3, b2, b1, b0].foldl
        (fun (word : UInt64) byte => word <<< 8 ||| byte.toUInt64) 0
      [.localGet recordLocal, .i64Const .uint64 word,
        .i64Store .uint64 (u32 offset)] ++ storeConstant (offset + 8) rest
  | byte :: rest =>
      [.localGet recordLocal, .i32Const .uint32 byte.toUInt32,
        .i32Store8 .uint32 (u32 offset)] ++ storeConstant (offset + 1) rest
  | [] => []

/-- Record `boundsMessage` without a String object. -/
@[no_expose] def appendBoundsFunction (descriptor : Descriptor) : Function :=
  let bytes := boundsMessage.toUTF8.toList
  { name := appendBoundsName
    params := #[]
    results := #[]
    locals := appendLocals
    body := appendRecord descriptor (.i32Const .uint32 (u32 bytes.length))
      (storeConstant recordHeaderBytes bytes) }

/-- Discard every record and clear the overflow flag. -/
@[no_expose] def resetFunction (descriptor : Descriptor) : Function := {
  name := resetName
  params := #[]
  results := #[]
  locals := #[]
  body := [
    .i32Const .uint32 (u32 descriptor.start),
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 usedOffset),
    .i32Const .uint32 (u32 descriptor.start),
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 overflowOffset),
    .ret] }

private def panicDefaultParam : FVarId := ⟨`panicDefault⟩
private def panicMessageParam : FVarId := ⟨`panicMessage⟩

/-- Whether an import denotes `panicCore`, either by its Lean name or by
carrying the `lean_panic_fn_borrowed` C extern attribute recorded in
`externalTypes?.isPanicCore`. -/
def isPanicImport (import_ : Import) : Bool :=
  import_.declaration? == some `panicCore ||
    (import_.declaration?.isSome &&
      (import_.externalTypes?.map (·.isPanicCore)).getD false)

/-- Decode the `(defaultKind, messageKind)` pair of a reporting panic
signature `(.erased, defaultKind, messageKind) → (defaultKind)` where both
payload lanes are object-family words (`object`, `tobject`, or `tagged`). -/
def panicSignature? (signature : Signature) : Option (AbiKind × AbiKind) :=
  match signature.params.toList, signature.results.toList with
  | [.erased, defaultKind, messageKind], [resultKind] =>
      if defaultKind.isObjectLike && messageKind.isObjectLike &&
          resultKind == defaultKind then
        some (defaultKind, messageKind)
      else
        none
  | _, _ => none

/--
The reporting `panicCore ◾ default msg`, in the order of Lean's
`lean_panic_fn_borrowed`: retain the borrowed default, record the message,
release it, return the default. Retaining first keeps the default live even if
it is the message object. The ordinary linker closes the two reference-count
operations. Each panic import keeps its own declaration name and object-family
signature, so calls need no rewriting and any `lean_panic_fn_borrowed` alias is
handled identically to `panicCore`.
-/
@[no_expose] def panicFunctionFor (name : Name) (defaultKind messageKind : AbiKind) :
    Function := {
  name
  params := #[
    (⟨`panicErased⟩, .erased),
    (panicDefaultParam, defaultKind),
    (panicMessageParam, messageKind)]
  results := #[defaultKind]
  locals := #[]
  body := [
    .localGet panicDefaultParam,
    .call (.runtime (.inc 1 true)),
    .localGet panicMessageParam,
    .call (.declaration appendName),
    .localGet panicMessageParam,
    .call (.runtime (.dec 1 false none)),
    .localGet panicDefaultParam,
    .ret] }

@[no_expose] def panicFunction : Function :=
  panicFunctionFor `panicCore .tobject .object

/-- Fail-closed trapping stub for an unreachable or ill-typed non-`panicCore`
import carrying `lean_panic_fn_borrowed`. Replacing it before resident
linking prevents primitive installers from mis-linking the alias by name while
preserving compilation coverage for unreachable declarations. -/
private def panicStubFor (name : Name) (signature : Signature) : Function := {
  name
  params := signature.params.mapIdx fun i kind => (⟨Name.mkSimple s!"panicArg{i}"⟩, kind)
  results := signature.results
  locals := #[]
  body := [.unreachable] }

/-- Build the reporting function (or fail-closed stub for an ill-typed
non-`panicCore` alias) for one panic import. -/
private def buildPanicFunction (import_ : Import) : Except Error Function := do
  let some name := import_.declaration? | throw .incompatiblePanic
  if name == ResidentAllocator.rewindName then
    throw (.reservedDeclaration name)
  if import_.signature.params.isEmpty then
    throw .incompatiblePanic
  if name == panicFunction.name then
    unless import_.signature == {
        params := panicFunction.params.map (·.2), results := panicFunction.results } do
      throw .incompatiblePanic
    return panicFunction
  match panicSignature? import_.signature with
  | some (defaultKind, messageKind) =>
      return panicFunctionFor name defaultKind messageKind
  | none =>
      return panicStubFor name import_.signature

/-- Replace every `panicCore` import (whether named `panicCore` or carrying
`lean_panic_fn_borrowed`) before `ResidentLinker.linkModule` runs, so no
resident primitive installer can mis-link a panic alias by name. -/
private def installPanic (module : Module) : Except Error Module := do
  let panicImports := module.imports.filter isPanicImport
  if panicImports.isEmpty then
    return module
  let added ← panicImports.mapM buildPanicFunction
  let functions := module.functions ++ added
  let runtimeOperations := Fir.Wasm.collectRuntimeOpsFrom module.runtimeOperations added
  let externalImports := module.imports.filter fun import_ =>
    import_.operation?.isNone && !isPanicImport import_
  return {
    module with
    functions
    runtimeOperations
    imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports }

theorem isPanicImport_runtimeImport (idx : Nat) (op : RuntimeOp) :
    isPanicImport (Fir.Wasm.runtimeImport idx op) = false := by
  simp [isPanicImport, Fir.Wasm.runtimeImport, Import.declaration?]

theorem isPanicImport_of_nonPanic {imp : Import}
    (hDecl : imp.declaration? ≠ some panicFunction.name)
    (hExt : ∀ types, imp.externalTypes? = some types → types.isPanicCore = false) :
    isPanicImport imp = false := by
  unfold isPanicImport
  have h1 : (imp.declaration? == some `panicCore) = false := beq_false_of_ne hDecl
  rw [h1, Bool.false_or]
  cases hT : imp.externalTypes? with
  | none => simp
  | some types => simp [hExt types hT]

private theorem array_mapM_mem_of_mem {α β ε : Type} {f : α → Except ε β}
    {xs : Array α} {ys : Array β} (hOk : xs.mapM f = .ok ys) :
    (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y) ∧
    (∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y) := by
  have hL : xs.toList.mapM f = .ok ys.toList := by
    have := Array.toList_mapM (f := f) (xs := xs)
    rw [hOk] at this
    simpa [Functor.map, Except.map] using this.symm
  have go : ∀ (l : List α) (r : List β), l.mapM f = .ok r →
      (∀ y ∈ r, ∃ x ∈ l, f x = .ok y) ∧ (∀ x ∈ l, ∃ y ∈ r, f x = .ok y) := by
    intro l
    induction l with
    | nil =>
        intro r hr
        simp [List.mapM] at hr
        cases hr
        exact ⟨by simp, by simp⟩
    | cons a as ih =>
        intro r hr
        simp only [List.mapM_cons, bind, Except.bind] at hr
        cases hFa : f a with
        | error e => simp [hFa] at hr
        | ok b =>
            simp only [hFa] at hr
            cases hRest : as.mapM f with
            | error e => simp [hRest] at hr
            | ok bs =>
                simp only [hRest, pure, Except.pure, Except.ok.injEq] at hr
                cases hr
                obtain ⟨hBack, hFwd⟩ := ih bs hRest
                refine ⟨fun y hy => ?_, fun x hx => ?_⟩
                · rcases List.mem_cons.mp hy with rfl | hy'
                  · exact ⟨a, List.mem_cons_self, hFa⟩
                  · obtain ⟨x, hx, hfx⟩ := hBack y hy'
                    exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
                · rcases List.mem_cons.mp hx with rfl | hx'
                  · exact ⟨b, List.mem_cons_self, hFa⟩
                  · obtain ⟨y, hy, hfx⟩ := hFwd x hx'
                    exact ⟨y, List.mem_cons_of_mem _ hy, hfx⟩
  obtain ⟨hB, hF⟩ := go xs.toList ys.toList hL
  exact ⟨fun y hy => by
      obtain ⟨x, hx, hfx⟩ := hB y (Array.mem_toList_iff.mpr hy)
      exact ⟨x, Array.mem_toList_iff.mp hx, hfx⟩,
    fun x hx => by
      obtain ⟨y, hy, hfx⟩ := hF x (Array.mem_toList_iff.mpr hx)
      exact ⟨y, Array.mem_toList_iff.mp hy, hfx⟩⟩

private theorem buildPanicFunction_facts {imp : Import} {f : Function}
    (ok : buildPanicFunction imp = .ok f) :
    ∃ name, imp.declaration? = some name ∧ f.name = name ∧
      f.name ≠ ResidentAllocator.rewindName ∧ imp.signature.params.isEmpty = false ∧
      ((f = panicFunction ∧ name = panicFunction.name ∧ imp.signature = panicFunction.signature) ∨
        (∃ dk mk, f = panicFunctionFor name dk mk ∧ name ≠ panicFunction.name ∧
          panicSignature? imp.signature = some (dk, mk)) ∨
        (f = panicStubFor name imp.signature ∧ name ≠ panicFunction.name)) := by
  unfold buildPanicFunction at ok
  cases hDecl : imp.declaration? with
  | none => simp [hDecl, throw, throwThe, MonadExceptOf.throw] at ok
  | some name =>
      simp only [hDecl] at ok
      by_cases hRew : name = ResidentAllocator.rewindName
      · simp [hRew, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
      · simp only [beq_false_of_ne hRew, Bool.false_eq_true, ↓reduceIte] at ok
        cases hEmp : imp.signature.params.isEmpty with
        | true => simp [hEmp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
        | false =>
          simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at ok
          by_cases hPan : name = panicFunction.name
          · simp only [beq_iff_eq.mpr hPan, ↓reduceIte] at ok
            cases hSig : (imp.signature == {
                params := panicFunction.params.map (·.2), results := panicFunction.results }) with
            | false =>
                simp [hSig, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
            | true =>
                simp only [hSig, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
                cases ok
                refine ⟨name, rfl, hPan.symm, hPan ▸ hRew, rfl, .inl ⟨rfl, hPan, ?_⟩⟩
                cases hS : imp.signature with
                | mk ps rs =>
                    rw [hS] at hSig
                    have hB : (ps == panicFunction.params.map (·.2)) = true ∧
                        (rs == panicFunction.results) = true :=
                      Bool.and_eq_true _ _ |>.mp hSig
                    have hPs : ps = panicFunction.params.map (·.2) := eq_of_beq hB.1
                    have hRs : rs = panicFunction.results := eq_of_beq hB.2
                    simp [Function.signature, hPs, hRs]
          · simp only [beq_false_of_ne hPan, Bool.false_eq_true, ↓reduceIte] at ok
            cases hPS : panicSignature? imp.signature with
            | some p =>
                simp only [hPS, pure, Except.pure, Except.ok.injEq] at ok
                cases ok
                exact ⟨name, rfl, rfl, hRew, rfl, .inr (.inl ⟨p.1, p.2, rfl, hPan, rfl⟩)⟩
            | none =>
                simp only [hPS, pure, Except.pure, Except.ok.injEq] at ok
                cases ok
                exact ⟨name, rfl, rfl, hRew, rfl, .inr (.inr ⟨rfl, hPan⟩)⟩

private theorem installPanic_of_no_panic {m : Module}
    (hNo : ∀ imp ∈ m.imports, isPanicImport imp = false) :
    installPanic m = .ok m := by
  unfold installPanic
  have hEmp : m.imports.filter isPanicImport = #[] := by
    apply Array.eq_empty_of_size_eq_zero
    cases hSz : (m.imports.filter isPanicImport).size with
    | zero => rfl
    | succ n =>
        have hMem : (m.imports.filter isPanicImport)[0]'(by omega) ∈ m.imports.filter isPanicImport :=
          Array.getElem_mem (by omega)
        obtain ⟨hIn, hTrue⟩ := Array.mem_filter.mp hMem
        rw [hNo _ hIn] at hTrue
        cases hTrue
  simp [hEmp, pure, Except.pure]

private theorem installPanic_nonPanic_imports {m out : Module}
    (ok : installPanic m = .ok out) :
    ∀ imp ∈ out.imports, isPanicImport imp = false := by
  unfold installPanic at ok
  by_cases hEmp : (m.imports.filter isPanicImport).isEmpty = true
  · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    intro imp hMem
    cases hP : isPanicImport imp with
    | false => rfl
    | true =>
        have hInF : imp ∈ m.imports.filter isPanicImport := Array.mem_filter.mpr ⟨hMem, hP⟩
        have hPos : 0 < (m.imports.filter isPanicImport).size :=
          Array.size_pos_of_mem hInF
        have hSz0 : (m.imports.filter isPanicImport).size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmp
        omega
  · simp only [hEmp, bind, Except.bind] at ok
    cases hMap : (m.imports.filter isPanicImport).mapM buildPanicFunction with
    | error e => simp [hMap] at ok
    | ok added =>
        simp only [hMap, pure, Except.pure] at ok
        cases ok
        intro imp hMem
        rcases Array.mem_append.mp hMem with hRt | hExt
        · obtain ⟨i, _, rfl⟩ := Array.mem_mapIdx.mp hRt
          exact isPanicImport_runtimeImport _ _
        · have hNot := (Bool.and_eq_true _ _ |>.mp (Array.mem_filter.mp hExt).2).2
          simpa using hNot

private theorem installPanic_preserves_nonPanic_import {m out : Module} {imp : Import}
    (ok : installPanic m = .ok out)
    (hMem : imp ∈ m.imports) (hOp : imp.operation?.isNone = true)
    (hNotPanic : isPanicImport imp = false) :
    imp ∈ out.imports := by
  unfold installPanic at ok
  by_cases hEmp : (m.imports.filter isPanicImport).isEmpty = true
  · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    cases ok; exact hMem
  · simp only [hEmp, bind, Except.bind] at ok
    cases hMap : (m.imports.filter isPanicImport).mapM buildPanicFunction with
    | error e => simp [hMap] at ok
    | ok added =>
        simp only [hMap, pure, Except.pure] at ok
        cases ok
        exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hMem, by simp [hOp, hNotPanic]⟩)

private theorem installPanic_import_mem_of_nonRuntime {m out : Module} {imp : Import}
    (ok : installPanic m = .ok out)
    (hMem : imp ∈ out.imports) (hOp : imp.operation?.isNone = true) :
    imp ∈ m.imports ∧ isPanicImport imp = false := by
  have hNP := installPanic_nonPanic_imports ok imp hMem
  unfold installPanic at ok
  by_cases hEmp : (m.imports.filter isPanicImport).isEmpty = true
  · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    cases ok; exact ⟨hMem, hNP⟩
  · simp only [hEmp, bind, Except.bind] at ok
    cases hMap : (m.imports.filter isPanicImport).mapM buildPanicFunction with
    | error e => simp [hMap] at ok
    | ok added =>
        simp only [hMap, pure, Except.pure] at ok
        cases ok
        rcases Array.mem_append.mp hMem with hRt | hExt
        · obtain ⟨i, _, rfl⟩ := Array.mem_mapIdx.mp hRt
          simp [Fir.Wasm.runtimeImport, Import.operation?] at hOp
        · exact ⟨(Array.mem_filter.mp hExt).1, hNP⟩

private theorem installPanic_facts {m out : Module} (ok : installPanic m = .ok out) :
    out.exports = m.exports ∧ out.initializers = m.initializers ∧
    out.globals = m.globals ∧ out.dataSegments = m.dataSegments ∧
    out.memory = m.memory ∧ out.closureDispatch = m.closureDispatch ∧
    out.closureDescriptors = m.closureDescriptors ∧
    ∃ added : Array Function,
      out.functions = m.functions ++ added ∧
      (out.runtimeOperations = m.runtimeOperations ∨
        out.runtimeOperations = Fir.Wasm.collectRuntimeOpsFrom m.runtimeOperations added) ∧
      (∀ f ∈ added, ∃ imp ∈ m.imports, isPanicImport imp = true ∧
        buildPanicFunction imp = .ok f) := by
  unfold installPanic at ok
  by_cases hEmp : (m.imports.filter isPanicImport).isEmpty = true
  · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    cases ok
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, #[], by simp, .inl rfl, by simp⟩
  · simp only [hEmp, bind, Except.bind] at ok
    cases hMap : (m.imports.filter isPanicImport).mapM buildPanicFunction with
    | error e => simp [hMap] at ok
    | ok added =>
        simp only [hMap, pure, Except.pure] at ok
        cases ok
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, added, rfl, .inr rfl, fun f hf => ?_⟩
        obtain ⟨imp, hInF, hBuild⟩ := (array_mapM_mem_of_mem hMap).1 f hf
        obtain ⟨hInM, hP⟩ := Array.mem_filter.mp hInF
        exact ⟨imp, hInM, hP, hBuild⟩

private theorem installPanic_panicCore_mem {m out : Module} {imp : Import}
    (ok : installPanic m = .ok out) (hMem : imp ∈ m.imports)
    (hDecl : imp.declaration? = some panicFunction.name) :
    imp.signature = panicFunction.signature ∧ panicFunction ∈ out.functions := by
  have hIsP : isPanicImport imp = true := by
    simp [isPanicImport, panicFunction, panicFunctionFor, hDecl]
  have hInF : imp ∈ m.imports.filter isPanicImport := Array.mem_filter.mpr ⟨hMem, hIsP⟩
  have hNotEmp : (m.imports.filter isPanicImport).isEmpty = false := by
    have hPos := Array.size_pos_of_mem hInF
    cases hE : (m.imports.filter isPanicImport).isEmpty with
    | false => rfl
    | true =>
        have hSz0 := Array.isEmpty_iff_size_eq_zero.mp hE
        omega
  unfold installPanic at ok
  simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at ok
  cases hMap : (m.imports.filter isPanicImport).mapM buildPanicFunction with
  | error e => simp [hMap] at ok
  | ok added =>
      simp only [hMap, pure, Except.pure, Except.ok.injEq] at ok
      cases ok
      obtain ⟨f, hFMem, hBuild⟩ := (array_mapM_mem_of_mem hMap).2 imp hInF
      obtain ⟨name, hD2, _, _, _, hCases⟩ := buildPanicFunction_facts hBuild
      have hNm : name = panicFunction.name := Option.some.inj (hD2.symm.trans hDecl)
      rcases hCases with ⟨rfl, _, hSig⟩ | ⟨_, _, _, hNe, _⟩ | ⟨_, hNe⟩
      · exact ⟨hSig, Array.mem_append_right _ hFMem⟩
      · exact absurd hNm hNe
      · exact absurd hNm hNe

private def validateInput (module : Module) : Except Error Unit :=
  (Fir.Wasm.validateModule module).mapError .invalidInput

private def validateOutput (module : Module) : Except Error Module :=
  (Fir.Wasm.validateModule module).mapError .invalidOutput |>.map fun _ => module

private theorem throw_eq_error {α : Type} (error : Error) :
    (throw error : Except Error α) = .error error := rfl

/--
Choose the range, add the append and reset functions and make `panicCore`
report. Only reset becomes an export; a linker policy with explicit public
exports must list `resetName`.
-/
@[no_expose] def installFunctions (config : Config) (module : Module) :
    Except Error (Module × Descriptor) := do
  validateInput module
  unless module.memory.all (· == ResidentRuntime.residentMemory) do
    throw .incompatibleMemory
  for name in [appendName, appendBoundsName, resetName] do
    if module.imports.any (·.declaration? == some name) ||
        module.functions.any (·.name == name) then
      throw (.reservedDeclaration name)
  let descriptor ← place config module.dataSegments
  let module ← installPanic module
  let result ← validateOutput {
    module with
    functions := module.functions ++
      #[appendFunction descriptor, resetFunction descriptor]
    exports := module.exports.push resetName
    memory := some ResidentRuntime.residentMemory }
  return (result, descriptor)

/--
Make the linked array operations report a failed bounds check. Their bodies
come from the same definition as the silent ones and differ only by the call.
The function that records the message is added last, so every other function
keeps its index.
-/
def installBounds (descriptor : Descriptor) (module : Module) : Module :=
  let forms := ResidentArray.boundsFunctions.zip
    (ResidentArray.boundsFunctions (some appendBoundsName))
  let functions := module.functions.map fun function =>
    match forms.find? (·.1 == function) with
    | some (_, reporting) => reporting
    | none => function
  if functions == module.functions then module
  else { module with functions := functions.push (appendBoundsFunction descriptor) }

/-- Installing panic-report bounds does not change function imports. -/
theorem installBounds_preservesImports (descriptor : Descriptor) (module : Module) :
    (installBounds descriptor module).imports = module.imports := by
  unfold installBounds
  dsimp only [installBounds]
  split <;> rfl

/-- The allocator globals that bound the heap from below. -/
private structure AllocatorGlobals where
  frontier : Nat
  persistentFloor : Option Nat

/--
Recognize the linked allocator by its exact functions. Pruning may have
removed any function other than allocation; an unknown rewind is an error,
because its lower bound would be unknown too.
-/
private def allocatorGlobals? (module : Module) : Option AllocatorGlobals := do
  let find? (name : Name) := module.functions.find? (·.name == name)
  let indices := (List.range module.globals.size).map (module.cacheGlobalKinds.size + ·)
  let allocate ← find? ResidentAllocator.allocateName
  let frontier ← indices.find? fun index => ResidentAllocator.allocateFunction index == allocate
  let same (function : Function) := (find? function.name).all (· == function)
  guard <| same (ResidentAllocator.frontierFunction frontier)
  guard <| same (ResidentAllocator.setFrontierFunction frontier)
  if same (ResidentAllocator.rewindFunction frontier) then
    return { frontier, persistentFloor := none }
  let floor ← indices.find? fun index =>
    same (ResidentAllocator.cacheAwareRewindFunction frontier index)
  return { frontier, persistentFloor := some floor }

private def heapStartGlobal : GlobalDecl :=
  { kind := .uint32, init := .i32 (u32 heapBase) }

/-- The plain rewind, trapping on any address below the end of the range. -/
private def boundedRewind (descriptor : Descriptor) (function : Function) : Function :=
  match function.params[0]? with
  | some (address, _) => {
      function with
      body := [
        .localGet address,
        .i32Const .uint32 (u32 descriptor.finish),
        .i32LtU,
        .ifElse [.unreachable] []] ++ function.body }
  | none => function

/--
Reserve the range in a fully linked module. The frontier starts at the end of
the range, before any initializer or host allocation can run. Allocation and
`fir_heap_set_frontier` never lower it. Plain rewind rejects a lower address.
Cache-aware rewind clamps to its persistent-floor global, which starts at the
same address and only grows. The cache step must already have run, since it
replaces the rewind function. A module that still contains the trapping
`panicCore` or a silent array operation is rejected.
-/
@[no_expose] def reserveRange (descriptor : Descriptor) (module : Module) :
    Except Error Module := do
  validateInput module
  if module.runtimeOperations.any (fun operation => operation matches .cacheSet ..) then
    throw .pendingCacheSets
  unless module.memory == some ResidentRuntime.residentMemory do
    throw .incompatibleMemory
  for (segment, index) in module.dataSegments.toList.zipIdx do
    unless segmentEnd segment ≤ descriptor.start do
      throw (.dataSegmentOverlap index)
  let expected := #[appendFunction descriptor, appendBoundsFunction descriptor,
    resetFunction descriptor]
  unless module.exports.contains resetName && expected.all fun function =>
      module.functions.all fun candidate =>
        candidate.name != function.name || candidate == function do
    throw .missingFunctions
  if ResidentFallback.helperNames.any fun name =>
      module.functions.any (·.name == name) then
    throw .trappingPanic
  let reporting := ResidentArray.boundsFunctions (some appendBoundsName)
  for function in module.functions do
    if reporting.any (·.name == function.name) && !reporting.contains function then
      throw (.silentBounds function.name)
  let some globals := allocatorGlobals? module | throw .unrecognizedAllocator
  let mut declarations := module.globals
  for index in [globals.frontier] ++ globals.persistentFloor.toList do
    let position := index - module.cacheGlobalKinds.size
    unless declarations[position]? == some heapStartGlobal do
      throw .unrecognizedAllocator
    declarations := declarations.set! position
      { heapStartGlobal with init := .i32 (u32 descriptor.finish) }
  let pagesMin := (descriptor.finish + pageBytes - 1) / pageBytes
  validateOutput {
    module with
    functions := module.functions.map fun function =>
      if function.name == ResidentAllocator.rewindName &&
          globals.persistentFloor.isNone then
        boundedRewind descriptor function
      else function
    globals := declarations
    memory := some { ResidentRuntime.residentMemory with pagesMin := u32 pagesMin } }

private theorem validateOutput_preservesImports (module final : Module)
    (success : validateOutput module = .ok final) : final.imports = module.imports := by
  cases valid : Fir.Wasm.validateModule module with
  | error error => simp [validateOutput, valid, Except.map, Except.mapError] at success
  | ok _ =>
    simp [validateOutput, valid, Except.map, Except.mapError] at success
    cases success
    rfl

/-- Reserving the resident range changes functions, globals and memory only. -/
theorem reserveRange_preservesImports
    (descriptor : Descriptor) (module final : Module)
    (success : reserveRange descriptor module = .ok final) :
    final.imports = module.imports := by
  unfold reserveRange at success
  simp only [Bind.bind, Except.bind] at success
  repeat' first
    | split at success
    | simp_all [Bind.bind, Except.bind, throw_eq_error]
  all_goals
    simpa using validateOutput_preservesImports _ final success

/-- The final `installBounds` and `reserveRange` stages preserve the import
vector of the already linked module. -/
theorem finalize_preservesImports
    (descriptor : Descriptor) (linked final : Module)
    (success : reserveRange descriptor (installBounds descriptor linked) = .ok final) :
    final.imports = linked.imports := by
  rw [reserveRange_preservesImports descriptor _ final success]
  exact installBounds_preservesImports descriptor linked

/--
Link a module with reports enabled. Omitting this function and calling
`ResidentLinker.linkModule` directly gives the module without reports, where a
panic traps. A policy must use `.fallbacksAvailable`: the strict `.fallbacks`
step requires the `panicCore` import that this function has replaced.
-/
def link (config : Config) (policy : ResidentLinker.Policy) (module : Module) :
    Except Error (Module × Descriptor) := do
  let (module, descriptor) ← installFunctions config module
  let policy := { policy with publicExports := policy.publicExports.map (·.push resetName) }
  let module ← (ResidentLinker.linkModule policy module).mapError .linker
  let module := installBounds descriptor module
  return (← reserveRange descriptor module, descriptor)

private def segment (offset size : Nat) : DataSegment :=
  { offset := u32 offset, bytes := Array.replicate size 0 }

private def placed (config : Config) (segments : Array DataSegment := #[]) :
    Option (Nat × Nat) :=
  match place config segments with
  | .ok descriptor => some (descriptor.start, descriptor.finish)
  | .error _ => none

#guard storeConstant 4 "012345678".toUTF8.toList == [
  .localGet recordLocal, .i64Const .uint64 0x3736353433323130, .i64Store .uint64 4,
  .localGet recordLocal, .i32Const .uint32 0x38, .i32Store8 .uint32 12]
#guard ResidentRuntime.residentMemory.exportName == some memoryExport
#guard ResidentAllocator.freeListBucketCount * 4 == heapBase
#guard placed { capacity := 0 } == some (1024, 1032)
#guard placed { capacity := 61 } == some (1024, 1096)
#guard placed { reservedPrefix := 65536, capacity := 8 } == some (65536, 65552)
#guard placed { reservedPrefix := 2001, capacity := 0 } == some (2008, 2016)
#guard placed { reservedPrefix := 2001, capacity := 0 } #[segment 3000 5, segment 0 4] ==
  some (3008, 3016)
#guard placed { capacity := 2 ^ 32 - 1024 - 16 } == some (1024, 2 ^ 32 - 8)
#guard placed { capacity := 2 ^ 32 - 1024 - 8 } == none
#guard placed { reservedPrefix := 2 ^ 32, capacity := 0 } == none

private def example? (config : Config) (module : Module) :
    Except Error (Module × Descriptor) := do
  let (module, descriptor) ← installFunctions config module
  return (← reserveRange descriptor module, descriptor)

private def allocatorModule : Module := ResidentAllocator.allocatorModule

#guard match example? { reservedPrefix := 65536, capacity := 65536 } allocatorModule with
  | .ok (module, descriptor) =>
      descriptor == { start := 65536, byteLength := 65544 } &&
      module.memory == some { ResidentRuntime.residentMemory with pagesMin := 3 } &&
      module.globals == #[{ kind := .uint32, init := .i32 131080 }] &&
      module.exports == allocatorModule.exports.push resetName &&
      (Fir.Wasm.Emit.encode module).isOk
  | .error _ => false

#guard example? { capacity := 8 } { allocatorModule with functions := #[], exports := #[] }
  matches .error .unrecognizedAllocator
#guard example? { capacity := 8 } {
    allocatorModule with
    globals := #[{ kind := .uint32, init := .i32 2048 }] }
  matches .error .unrecognizedAllocator
#guard (do
    let (module, _) ← installFunctions { capacity := 8 } allocatorModule
    installFunctions { capacity := 8 } module) matches .error (.reservedDeclaration _)
#guard (do
    let (module, descriptor) ← installFunctions { capacity := 8 } allocatorModule
    reserveRange descriptor { module with dataSegments := #[segment 1020 5] })
  matches .error (.dataSegmentOverlap 0)
#guard (do
    let (module, _) ← installFunctions { capacity := 8 } allocatorModule
    reserveRange { start := 1024, byteLength := 24 } module)
  matches .error .missingFunctions

private def panicModule : Module := {
  ResidentFallback.exampleModule with
  functions := #[{
    panicFunction with
    name := `caller
    body := panicFunction.params.toList.map (.localGet ·.1) ++
      [.call (.declaration `panicCore), .ret] }]
  exports := #[`caller] }

private def panicPolicy : ResidentLinker.Policy := {
  steps := #[.allocator, .increments, .releases, .fallbacksAvailable]
  publicExports := some #[`caller, ResidentAllocator.allocateName] }

#guard match link { capacity := 8 } panicPolicy panicModule with
  | .ok (module, _) =>
      module.imports.isEmpty && module.exports == #[`caller, ResidentAllocator.allocateName, resetName] &&
      (module.functions.filter fun function =>
        function.name == `panicCore || function.name == `fir_ext_panicCore).map (·.name) ==
          #[`panicCore] &&
      (Fir.Wasm.Emit.encode module).isOk
  | .error _ => false
#guard (do
    let module ← (ResidentLinker.linkModule panicPolicy panicModule).mapError Error.linker
    link { capacity := 8 } { steps := #[] } module)
  matches .error .trappingPanic
#guard link { capacity := 8 } panicPolicy {
    panicModule with
    functions := #[]
    exports := #[]
    imports := panicModule.imports.map fun import_ =>
      { import_ with
        signature := { params := #[.object], results := #[.object] }
        externalTypes? := some {
          params := #[Lean.Compiler.LCNF.ImpureType.object]
          result := Lean.Compiler.LCNF.ImpureType.object } } }
  matches .error .incompatiblePanic

/- Both forms of each array operation are replaced in place, and none can stay
silent in a module with a report range. -/
#guard #[ResidentArray.residentExampleModule, ResidentArray.residentTrustedExampleModule].all
  fun example_ => Option.isSome (α := Unit) do
    let (silent, descriptor) ← installFunctions { capacity := 8 } (← example_.toOption)
      |>.toOption
    let reporting := installBounds descriptor silent
    let changed := (silent.functions.zip reporting.functions).filter fun (old, new) => old != new
    guard <| reserveRange descriptor silent matches .error (.silentBounds _)
    guard (reserveRange descriptor reporting).isOk
    guard <| reporting.functions.pop.map (·.name) == silent.functions.map (·.name)
    guard <| reporting.functions.back? == some (appendBoundsFunction descriptor)
    guard <| changed.map (·.1.name) == #[
      `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal,
      `fir_ext_Array_set!]
    guard <| installBounds descriptor reporting == reporting

/-- Shared postcondition of `installFunctions`: every import that survives into
`ResidentLinker.linkModule` has `isPanicImport = false` (hence `isPanicCore = false`),
so no resident primitive installer can ever replace a panic-core alias. -/
theorem installFunctions_nonPanic_imports
    {config : Config} {m out : Module} {d : Descriptor}
    (ok : installFunctions config m = .ok (out, d)) :
    ∀ imp ∈ out.imports, isPanicImport imp = false := by
  unfold installFunctions at ok
  simp only [Bind.bind, Except.bind] at ok
  repeat' first
    | split at ok
    | simp_all [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error]
  all_goals
    rcases ok with ⟨rfl, rfl⟩
    rename_i hOut
    have hEq := validateOutput_preservesImports _ _ hOut
    rw [hEq]
    dsimp only
    exact installPanic_nonPanic_imports (by assumption)

-- Regression (`FIR-BUG-wasm-none-panic-alias-primitive-collision` / Astra `PanicAlias`):
-- An `Array.push` extern carrying `lean_panic_fn_borrowed` (`isPanicCore = true`,
-- signature `(.erased, .object, .tobject) → .object`) must take the panic-report
-- route rather than colliding with resident `Array.push`, and must produce distinct
-- Wasm bytes from ordinary `Array.push` (`isPanicCore = false`).
private def panicAliasPushModule (isPanic : Bool) : Module := {
  imports := #[{
    key := .external `Array.push
    moduleName := "lean.extern"
    itemName := "Array.push"
    signature := { params := #[.erased, .object, .tobject], results := #[.object] }
    externalTypes? := some {
      params := #[Lean.Compiler.LCNF.ImpureType.erased,
        Lean.Compiler.LCNF.ImpureType.object, Lean.Compiler.LCNF.ImpureType.tobject]
      result := Lean.Compiler.LCNF.ImpureType.object
      isPanicCore := isPanic } }]
  functions := #[{
    name := `demo
    params := #[(⟨`x⟩, .object), (⟨`y⟩, .tobject)]
    results := #[.object]
    locals := #[]
    body := [
      .i32Const .erased 0,
      .localGet ⟨`x⟩,
      .localGet ⟨`y⟩,
      .call (.declaration `Array.push),
      .ret] }]
  exports := #[`demo]
  initializers := #[]
  runtimeOperations := #[] }

#guard match
    link { capacity := 64 }
      (ResidentLinker.closedApplicationAvailablePolicy (panicAliasPushModule true) #[`demo])
      (panicAliasPushModule true),
    link { capacity := 64 }
      (ResidentLinker.closedApplicationAvailablePolicy (panicAliasPushModule false) #[`demo])
      (panicAliasPushModule false) with
  | .ok (panicLinked, _), .ok (pushLinked, _) =>
      panicLinked.imports.isEmpty &&
      pushLinked.imports.isEmpty &&
      panicLinked.functions.any (·.name == `Array.push) &&
      !panicLinked.functions.any (·.name == `fir_ext_Array_push) &&
      pushLinked.functions.any (·.name == `fir_ext_Array_push) &&
      match Fir.Wasm.Emit.encode panicLinked, Fir.Wasm.Emit.encode pushLinked with
      | .ok b1, .ok b2 => b1 != b2
      | _, _ => false
  | _, _ => false

-- Regression (coverage for unreachable ill-typed `lean_panic_fn_borrowed` alias):
-- An unreachable `Nat.add` extern carrying `lean_panic_fn_borrowed` with 2-arg
-- `Nat.add` signature still compiles cleanly (preserving `Covers`) without
-- installing resident `Nat.add`.
private def deadIllTypedPanicAliasModule : Module := {
  imports := #[{
    key := .external `Nat.add
    moduleName := "lean.extern"
    itemName := "Nat.add"
    signature := { params := #[.tobject, .tobject], results := #[.tobject] }
    externalTypes? := some {
      params := #[Lean.Compiler.LCNF.ImpureType.tobject,
        Lean.Compiler.LCNF.ImpureType.tobject]
      result := Lean.Compiler.LCNF.ImpureType.tobject
      isPanicCore := true } }]
  functions := #[{
    name := `demo
    params := #[]
    results := #[.uint32]
    locals := #[]
    body := [.i32Const .uint32 42, .ret] }]
  exports := #[`demo]
  initializers := #[]
  runtimeOperations := #[] }

#guard match
    link { capacity := 64 }
      (ResidentLinker.closedApplicationAvailablePolicy deadIllTypedPanicAliasModule #[`demo])
      deadIllTypedPanicAliasModule with
  | .ok (linked, _) =>
      linked.imports.isEmpty &&
      !linked.functions.any (·.name == `fir_ext_Nat_add) &&
      (Fir.Wasm.Emit.encode linked).isOk
  | .error _ => false

#guard ResidentLinker.residentSignatures.all fun (_, sig) => !sig.params.isEmpty

end Fir.Wasm.Emit.ResidentPanicReport

import Fir.Compiler.VerticalSliceBits32
import Fir.Compiler.Target
import Fir.LeanIR.Spec.Execution
import Fir.Wasm.Concrete.SpecBridge
import FirTalos.Adapter
import FirTalos.ValidateLaws
import FirTalos.Correctness.StructuredWasmMachine
import FirTalos.GenericTargetMachine
import Batteries.Tactic.OpenPrivate

/-!
# End-to-End `bits32-vertical-slice` Proof (`ArtifactRefines` + `NoExhaustionWithinHeadroom`)

Instantiates `Fir.Compiler.ArtifactRefines` and
`Fir.Compiler.NoExhaustionWithinHeadroom` end-to-end on the single real Lean
program `Fir.Compiler.VerticalSliceBits32.sliceEntry`, captured via
`Fir.Compiler.Lcnf.compileEntry`, lowered via `Fir.Wasm.lower`, symbolically
validated via `Fir.Wasm.validateModule`, and adapted into a Talos-validated
Wasm32 module via `FirTalos.adapt`.

Connects `Fir.LeanIR.Spec.Executes` at `arch = .bits32` (`stickyRcPolicy`) to
actual Talos Wasm32 small-step execution (`StructuredWasmStep` + concrete Pure
Wasm32 `Fir.Wasm.Concrete` host imports via `SpecBridge`), proving:
- `slice_artifactRefines`: full backward behavioral refinement over all
  related deterministic oracle pairs `(srcOracle, tgtOracle)` covering normal
  return, silent divergence, infinite reactive I/O streams, external refusal /
  panic, source `goesWrong`, and concrete `.heapMemory` exhaustion with
  `ValidCut` tied to an actually reached failing `allocateConstructor` step;
- `slice_noExhaustionWithinHeadroom`: concrete non-exhaustion whenever initial
  heap headroom covers the 40-byte `SliceBox.wrap` constructor allocation;
- Six concrete non-vacuity witness theorems exercising all five behaviors plus
  headroom discharge on the exact same compiled artifact.
-/

open Lean Lean.Compiler
open Fir.LeanIR Fir.Compiler Fir.Compiler.VerticalSliceBits32
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Correctness FirTalos.ValidateLaws

open private firstDuplicateIndexed? hashSetOfArray validateModuleShapeWithIndex
  validateLazyCacheInitializers validateFunctionWithIndex insertDeclarationCall
  checkBinaryPhysical from Fir.Wasm.Validate
open private sliceCollectRuntimeOps from Fir.Compiler.VerticalSliceBits32
open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape
  from Init.Data.ToString.Name

namespace FirTalos.VerticalSliceBits32

/-! ## Section 0: Data Types (Top-of-File) -/

/-- Typed trap causes surfaced by concrete runtime and external host imports. -/
inductive SliceTrapReason where
  | heapExhausted (info : LCNF.CtorInfo) (fields : Array Word32) (requestedEnd : Nat)
  | externalRefusal (name : Name) (message : String)
  | externalPanic (message : String)
  | runtimeFault (message : String)

/-- Host store state threaded through Talos `Wasm.Store SliceHostState`. -/
structure SliceHostState where
  mem : MemoryState
  world : Nat
  trace : Array (Spec.Event .bits32) := #[]
  lastTrap? : Option SliceTrapReason := none

/-- Target-side reply for the public host import `slicePulse`.
The post-call world is `event.worldAfter` by construction. -/
inductive SliceTargetReply where
  | ok (result : Word32) (mem : MemoryState) (event : Spec.Event .bits32)
  | refuse (reason : String)
  | panic (message : String)

/-- Source input to `sliceEntry` in `Fir.LeanIR.Spec`. -/
structure SliceSourceInput where
  mode : UInt8
  arg : Spec.Value .bits32
  rt : Spec.Runtime .bits32

/-- Concrete Talos Wasm32 start configuration for `sliceEntry`. -/
structure SliceTargetInit where
  mode : UInt8
  argWord : Word32
  mem : MemoryState
  world : Nat

private inductive SmallWasmInstr where
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | const (v : UInt32)
  | constI64 (v : UInt64)
  | eq
  | eqI64
  | call (id : Nat)
  | br (l : Nat)
  | ret
  | unreachable
  | block (p r : Nat) (body : List SmallWasmInstr) (pt rt : List Wasm.ValueType)
  | iff (p r : Nat) (t e : List SmallWasmInstr) (pt rt : List Wasm.ValueType)

/-- One lockstep iteration snapshot of `pulseLoop` across source and target. -/
private structure PulseSnapshot where
  payload : Nat
  bound : payload ≤ WordSize.bits32.maxTaggedPayload
  heap : Spec.Heap .bits32
  mem : MemoryState
  addrMap : AddrMap
  world : Nat
  trace : Array (Spec.Event .bits32)
  heapRel : SpecHeapRel heap mem addrMap
  traceAllPulse : ∀ i (hi : i < trace.size), (GetElem.getElem trace i hi).name = slicePulseName

/-! ## Section 1: Verified Adaptation, `TargetBackend .bits32`, and `CompiledArtifact` -/

section Adaptation

private def exceptIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

private theorem except_eq_ok_unit {ε : Type} {e : Except ε Unit} (h : exceptIsOk e = true) :
    e = .ok () := by
  cases e with
  | ok u => cases u; rfl
  | error _ => cases h

private def listEqBy {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && listEqBy eq as bs
  | _, _ => false

private theorem listEqBy_eq {α : Type} {eq : α → α → Bool}
    (heq : ∀ {a b}, eq a b = true → a = b) :
    ∀ {xs ys : List α}, listEqBy eq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [listEqBy, Bool.and_eq_true] at h
      rw [heq h.1, listEqBy_eq heq h.2]

private theorem arrayEqBy_eq {α : Type} {eq : α → α → Bool}
    (heq : ∀ {a b}, eq a b = true → a = b) {xs ys : Array α}
    (h : listEqBy eq xs.toList ys.toList = true) : xs = ys := by
  cases xs; cases ys
  exact congrArg Array.mk (listEqBy_eq heq h)

private def exceptOkEq {ε α : Type} (eq : α → α → Bool) (e : Except ε α) (expected : α) : Bool :=
  match e with
  | .ok a => eq a expected
  | .error _ => false

private theorem exceptOkEq_eq {ε α : Type} {eq : α → α → Bool}
    (heq : ∀ {a b}, eq a b = true → a = b) {e : Except ε α} {expected : α}
    (h : exceptOkEq eq e expected = true) : e = .ok expected := by
  cases e with
  | error _ => cases h
  | ok a => exact congrArg Except.ok (heq h)

private theorem escapePart_of_toList (s : String)
    (h1 : 0 < s.utf8ByteSize)
    (h2 : Lean.isIdFirst (s.front?.getD 'A') = true)
    (h3 : (s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest = true) :
    Lean.Name.escapePart s false = some s := by
  have hall : (s.toRawSubstring.drop 1).all Lean.isIdRest = true := by
    rw [Substring.Raw.all, String.Slice.all_bool_eq]
    exact h3
  simp [Lean.Name.escapePart, Lean.Name.needsNoEscape, h1, h2, hall]

private theorem name_toString_4 (s1 s2 s3 s4 : String)
    (e1 : Lean.Name.escapePart s1 false = some s1)
    (e2 : Lean.Name.escapePart s2 false = some s2)
    (e3 : Lean.Name.escapePart s3 false = some s3)
    (e4 : Lean.Name.escapePart s4 false = some s4) :
    (Name.str (Name.str (Name.str (Name.str .anonymous s1) s2) s3) s4).toString =
      s1 ++ "." ++ s2 ++ "." ++ s3 ++ "." ++ s4 := by
  unfold Name.toString Name.toStringWithToken
  generalize (true && _ && _ && _) = esc
  cases esc <;> simp [Name.toStringWithSep, Lean.Name.toStringWithSep.maybeEscape, e1, e2, e3, e4]

private theorem escapePart_Fir : Lean.Name.escapePart "Fir" false = some "Fir" :=
  escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel)

private theorem escapePart_Compiler : Lean.Name.escapePart "Compiler" false = some "Compiler" :=
  escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel)

private theorem escapePart_VerticalSliceBits32 :
    Lean.Name.escapePart "VerticalSliceBits32" false = some "VerticalSliceBits32" :=
  escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sliceEntryName_toString :
    sliceEntryName.toString = "Fir.Compiler.VerticalSliceBits32.sliceEntry" :=
  name_toString_4 "Fir" "Compiler" "VerticalSliceBits32" "sliceEntry"
    escapePart_Fir escapePart_Compiler escapePart_VerticalSliceBits32
    (escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel))

theorem sliceWrapBoxName_toString :
    sliceWrapBoxName.toString = "Fir.Compiler.VerticalSliceBits32.wrapBox" :=
  name_toString_4 "Fir" "Compiler" "VerticalSliceBits32" "wrapBox"
    escapePart_Fir escapePart_Compiler escapePart_VerticalSliceBits32
    (escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel))

theorem sliceUnwrapBoxName_toString :
    sliceUnwrapBoxName.toString = "Fir.Compiler.VerticalSliceBits32.unwrapBox" :=
  name_toString_4 "Fir" "Compiler" "VerticalSliceBits32" "unwrapBox"
    escapePart_Fir escapePart_Compiler escapePart_VerticalSliceBits32
    (escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel))

theorem sliceSpinSilentName_toString :
    sliceSpinSilentName.toString = "Fir.Compiler.VerticalSliceBits32.spinSilent" :=
  name_toString_4 "Fir" "Compiler" "VerticalSliceBits32" "spinSilent"
    escapePart_Fir escapePart_Compiler escapePart_VerticalSliceBits32
    (escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel))

theorem slicePulseLoopName_toString :
    slicePulseLoopName.toString = "Fir.Compiler.VerticalSliceBits32.pulseLoop" :=
  name_toString_4 "Fir" "Compiler" "VerticalSliceBits32" "pulseLoop"
    escapePart_Fir escapePart_Compiler escapePart_VerticalSliceBits32
    (escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel))

theorem slicePulseName_toString :
    slicePulseName.toString = "Fir.Compiler.VerticalSliceBits32.slicePulse" :=
  name_toString_4 "Fir" "Compiler" "VerticalSliceBits32" "slicePulse"
    escapePart_Fir escapePart_Compiler escapePart_VerticalSliceBits32
    (escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel))

private def splitOnDotFuel : Nat → String → String.Pos.Raw → String.Pos.Raw → List String → List String
  | 0, _, _, _, r => r.reverse
  | fuel + 1, s, b, i, r =>
      if String.Pos.Raw.atEnd s i then
        (String.Pos.Raw.extract s b i :: r).reverse
      else
        if String.Pos.Raw.get s i == '.' then
          let i' := String.Pos.Raw.next s i
          splitOnDotFuel fuel s i' i' (String.Pos.Raw.extract s b (i'.unoffsetBy ⟨1⟩) :: r)
        else
          splitOnDotFuel fuel s b (String.Pos.Raw.next s i) r

private theorem splitOnAux_dot_eq_fuel (fuel : Nat) (s : String) (b i : String.Pos.Raw) (r : List String)
    (hFuel : s.utf8ByteSize - i.byteIdx < fuel) :
    s.splitOnAux "." b i 0 r = splitOnDotFuel fuel s b i r := by
  induction fuel generalizing b i r with
  | zero => omega
  | succ fuel ih =>
      rw [String.splitOnAux.eq_1, splitOnDotFuel]
      by_cases hEnd : String.Pos.Raw.atEnd s i = true
      · simp [hEnd]
      · have hEndF : String.Pos.Raw.atEnd s i = false := by
          cases h : String.Pos.Raw.atEnd s i <;> simp_all
        have hLt : i.byteIdx < s.utf8ByteSize := by
          unfold String.Pos.Raw.atEnd at hEndF
          simp only [decide_eq_false_iff_not, Nat.not_le] at hEndF
          exact hEndF
        have hNextGt : i.byteIdx < (String.Pos.Raw.next s i).byteIdx := by
          have := String.Pos.Raw.lt_next s i
          exact this
        have hGetDot : String.Pos.Raw.get "." 0 = '.' := by decide
        have hNextDot : String.Pos.Raw.next "." 0 = ⟨1⟩ := by decide
        have hAtEndDot : String.Pos.Raw.atEnd "." ⟨1⟩ = true := by decide
        have hUnoff0 : i.unoffsetBy 0 = i := by
          cases i; simp [String.Pos.Raw.unoffsetBy]
        simp only [hEndF, Bool.false_eq_true, ↓reduceIte, hGetDot, hNextDot, hAtEndDot, hUnoff0]
        by_cases hEq : (String.Pos.Raw.get s i == '.') = true
        · simp only [hEq, ↓reduceIte]
          exact ih _ _ _ (by omega)
        · have hEqF : (String.Pos.Raw.get s i == '.') = false := by
            cases h : (String.Pos.Raw.get s i == '.') <;> simp_all
          simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
          exact ih _ _ _ (by omega)

private theorem slicePulseName_spelling :
    Fir.Wasm.Symbol.spelling slicePulseName = "Fir.Compiler.VerticalSliceBits32.slicePulse" := by
  have hSplit : "Fir.Compiler.VerticalSliceBits32.slicePulse".splitOn "." =
      ["Fir", "Compiler", "VerticalSliceBits32", "slicePulse"] := by
    unfold String.splitOn
    have hNe : ("." == "") = false := by decide
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    rw [splitOnAux_dot_eq_fuel 50 _ 0 0 [] (by decide)]
    decide +kernel
  have hN1 : "Fir".toNat? = none := by cbv
  have hN2 : "Compiler".toNat? = none := by cbv
  have hN3 : "VerticalSliceBits32".toNat? = none := by cbv
  have hN4 : "slicePulse".toNat? = none := by cbv
  have hStarts : "Fir.Compiler.VerticalSliceBits32.slicePulse".startsWith "#fir$" = false := by decide +kernel
  have hOrd : Fir.Wasm.Symbol.ordinary slicePulseName = true := by
    unfold Fir.Wasm.Symbol.ordinary
    rw [slicePulseName_toString]
    simp only [hStarts, Bool.not_false, Bool.and_true]
    change (List.foldl (fun parent part => match part.toNat? with
      | some n => Name.num parent n | none => Name.str parent part)
      .anonymous ("Fir.Compiler.VerticalSliceBits32.slicePulse".splitOn ".") == slicePulseName) = true
    rw [hSplit]
    simp only [List.foldl_cons, List.foldl_nil, hN1, hN2, hN3, hN4]
    decide
  simp [Fir.Wasm.Symbol.spelling, hOrd, slicePulseName_toString]

local instance : LawfulBEq ImportKey where
  rfl := by
    intro a; cases a with
    | runtime op => exact beq_self_eq_true op
    | external n => exact beq_self_eq_true n
  eq_of_beq := by
    intro a b h
    cases a <;> cases b
    · exact congrArg ImportKey.runtime (LawfulBEq.eq_of_beq h)
    · cases h
    · cases h
    · exact congrArg ImportKey.external (LawfulBEq.eq_of_beq h)

local instance : LawfulHashable ImportKey where
  hash_eq := by
    intro a b h
    have : a = b := LawfulBEq.eq_of_beq h
    subst this
    rfl

private theorem sliceNoDupImportKeys :
    firstDuplicateIndexed? (sliceExpectedWasmModule.imports.map (·.key)) = none := by
  apply firstDuplicateIndexed_eq_none_of_nodup
  have hList : (sliceExpectedWasmModule.imports.map (·.key)).toList =
      [.runtime (.inc 1 true),
       .runtime (.dec 1 true none),
       .runtime (.allocCtor sliceWrapCtorInfo #[.tobject] .object),
       .runtime .getTag,
       .runtime (.objectProj 0 .tobject),
       .external slicePulseName] :=
    listEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  rw [hList]
  simp [List.nodup_cons]

private theorem sliceNoDupFunctionNames :
    firstDuplicateIndexed? (sliceExpectedWasmModule.functions.map (·.name)) = none := by
  apply firstDuplicateIndexed_eq_none_of_nodup
  have hList : (sliceExpectedWasmModule.functions.map (·.name)).toList =
      [sliceEntryName, sliceWrapBoxName, sliceUnwrapBoxName, sliceSpinSilentName, slicePulseLoopName] :=
    listEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  rw [hList]
  simp [List.nodup_cons, sliceEntryName, sliceWrapBoxName, sliceUnwrapBoxName,
    sliceSpinSilentName, slicePulseLoopName]

private theorem sliceNoDupExports :
    firstDuplicateIndexed? sliceExpectedWasmModule.exports = none := by
  apply firstDuplicateIndexed_eq_none_of_nodup
  have hList : sliceExpectedWasmModule.exports.toList =
      [sliceEntryName, sliceWrapBoxName, sliceUnwrapBoxName, sliceSpinSilentName, slicePulseLoopName] := rfl
  rw [hList]
  simp [List.nodup_cons, sliceEntryName, sliceWrapBoxName, sliceUnwrapBoxName,
    sliceSpinSilentName, slicePulseLoopName]

private theorem sliceNoDupInitializers :
    firstDuplicateIndexed? sliceExpectedWasmModule.initializers = none := by
  apply firstDuplicateIndexed_eq_none_of_nodup
  simp [sliceExpectedWasmModule]

private theorem firstDuplicateIndexed_empty [BEq α] [Hashable α] :
    firstDuplicateIndexed? (#[] : Array α) = none := by
  unfold firstDuplicateIndexed?
  rfl

private theorem foldl_hashSet_insert_contains [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (xs : List α) (s : Std.HashSet α) (x : α) (h : s.contains x = true ∨ x ∈ xs) :
    (xs.foldl (fun acc a => acc.insert a) s).contains x = true := by
  induction xs generalizing s with
  | nil => simpa using h
  | cons a rest ih =>
      simp only [List.foldl_cons]
      apply ih
      rcases h with hs | hm
      · exact Or.inl (by simp [Std.HashSet.contains_insert, hs])
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inl (by simp [Std.HashSet.contains_insert])
        · exact Or.inr hm'

private theorem hashSetOfArray_contains_of_mem [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (xs : Array α) (x : α) (h : x ∈ xs.toList) :
    (hashSetOfArray xs).contains x = true := by
  unfold hashSetOfArray
  rw [← Array.foldl_toList]
  exact foldl_hashSet_insert_contains xs.toList _ x (Or.inr h)

private theorem sliceShapeValid :
    validateModuleShapeWithIndex sliceExpectedWasmModule.checkIndex sliceExpectedWasmModule = .ok () := by
  have noDupEmptyName : firstDuplicateIndexed? (#[] : Array Name) = none :=
    firstDuplicateIndexed_empty
  have noDupEmptyDesc : firstDuplicateIndexed? (#[] : Array (Array AbiKind)) = none :=
    firstDuplicateIndexed_empty
  have hImpNames : (sliceExpectedWasmModule.imports.map fun imp => (imp.moduleName, imp.itemName)) =
      #[("fir", "inc_0"), ("fir", "dec_1"), ("fir", "alloc_ctor_2"),
        ("fir", "get_tag_3"), ("fir", "oproj_4"),
        ("lean.extern", "Fir.Compiler.VerticalSliceBits32.slicePulse")] := by
    simp only [sliceExpectedWasmModule, slicePulseName_spelling]
    exact arrayEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  have noDupImpNames : firstDuplicateIndexed?
      #[("fir", "inc_0"), ("fir", "dec_1"), ("fir", "alloc_ctor_2"),
        ("fir", "get_tag_3"), ("fir", "oproj_4"),
        ("lean.extern", "Fir.Compiler.VerticalSliceBits32.slicePulse")] = none :=
    firstDuplicateIndexed_eq_none_of_nodup _ (by simp [List.nodup_cons])
  have hExtNames : sliceExpectedWasmModule.imports.filterMap (·.declaration?) = #[slicePulseName] :=
    arrayEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  have hDeclNames : (#[slicePulseName] ++ sliceExpectedWasmModule.functions.map (·.name)) =
      #[slicePulseName, sliceEntryName, sliceWrapBoxName, sliceUnwrapBoxName,
        sliceSpinSilentName, slicePulseLoopName] :=
    arrayEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  have noDupDecls : firstDuplicateIndexed?
      #[slicePulseName, sliceEntryName, sliceWrapBoxName, sliceUnwrapBoxName,
        sliceSpinSilentName, slicePulseLoopName] = none :=
    firstDuplicateIndexed_eq_none_of_nodup _ (by
      simp [List.nodup_cons, slicePulseName, sliceEntryName, sliceWrapBoxName,
        sliceUnwrapBoxName, sliceSpinSilentName, slicePulseLoopName])
  have hFnNames : (sliceExpectedWasmModule.functions.map (·.name)).toList =
      [sliceEntryName, sliceWrapBoxName, sliceUnwrapBoxName, sliceSpinSilentName, slicePulseLoopName] :=
    listEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  have hClosCheck :
      (forIn sliceExpectedWasmModule.runtimeOperations () fun (operation : RuntimeOp) () =>
        (do
          if let some name := operation.closureTarget? then
            unless (hashSetOfArray sliceExpectedWasmModule.closureDispatch).contains name do
              throw (SymbolicError.missingClosureTarget name)
          if let some descriptor := operation.closureDescriptor? then
            unless (hashSetOfArray sliceExpectedWasmModule.closureDescriptors).contains descriptor do
              throw (SymbolicError.missingClosureDescriptor descriptor)
          pure (ForInStep.yield ()) : Except SymbolicError (ForInStep Unit))) = Except.ok () := by
    rw [← Array.forIn_toList]
    have hOps : sliceExpectedWasmModule.runtimeOperations.toList.all
        (fun op => op.closureTarget?.isNone && op.closureDescriptor?.isNone) = true := by
      decide +kernel
    have go : ∀ (ops : List RuntimeOp),
        ops.all (fun op => op.closureTarget?.isNone && op.closureDescriptor?.isNone) = true →
        (forIn ops () fun (operation : RuntimeOp) () =>
          (do
            if let some name := operation.closureTarget? then
              unless (hashSetOfArray sliceExpectedWasmModule.closureDispatch).contains name do
                throw (SymbolicError.missingClosureTarget name)
            if let some descriptor := operation.closureDescriptor? then
              unless (hashSetOfArray sliceExpectedWasmModule.closureDescriptors).contains descriptor do
                throw (SymbolicError.missingClosureDescriptor descriptor)
            pure (ForInStep.yield ()) : Except SymbolicError (ForInStep Unit))) = Except.ok () := by
      intro ops hall
      induction ops with
      | nil => rfl
      | cons op rest ih =>
          simp only [List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at hall
          simp only [List.forIn_cons, hall.1.1, hall.1.2, pure, Except.pure, Bind.bind, Except.bind]
          exact ih hall.2
    exact go _ hOps
  unfold validateModuleShapeWithIndex
  simp only [sliceNoDupImportKeys, sliceNoDupFunctionNames, sliceNoDupExports,
    sliceNoDupInitializers, hImpNames, noDupImpNames, hExtNames, hDeclNames, noDupDecls]
  have hCD : sliceExpectedWasmModule.closureDispatch = #[] := rfl
  have hCDesc : sliceExpectedWasmModule.closureDescriptors = #[] := rfl
  simp only [hCD, hCDesc, noDupEmptyName, noDupEmptyDesc, Bind.bind, Except.bind,
    pure, Except.pure]
  erw [hClosCheck]
  have hExpLoop :
      (forIn sliceExpectedWasmModule.exports () fun (name : Name) () =>
        (do
          unless (hashSetOfArray (sliceExpectedWasmModule.functions.map (·.name))).contains name do
            throw (SymbolicError.unknownExport name)
          pure (ForInStep.yield ()) : Except SymbolicError (ForInStep Unit))) = Except.ok () := by
    rw [← Array.forIn_toList]
    have hExpList : sliceExpectedWasmModule.exports.toList =
        [sliceEntryName, sliceWrapBoxName, sliceUnwrapBoxName, sliceSpinSilentName, slicePulseLoopName] := rfl
    rw [hExpList]
    have hC0 : (hashSetOfArray (sliceExpectedWasmModule.functions.map (·.name))).contains sliceEntryName = true :=
      hashSetOfArray_contains_of_mem _ _ (by rw [hFnNames]; simp)
    have hC1 : (hashSetOfArray (sliceExpectedWasmModule.functions.map (·.name))).contains sliceWrapBoxName = true :=
      hashSetOfArray_contains_of_mem _ _ (by rw [hFnNames]; simp)
    have hC2 : (hashSetOfArray (sliceExpectedWasmModule.functions.map (·.name))).contains sliceUnwrapBoxName = true :=
      hashSetOfArray_contains_of_mem _ _ (by rw [hFnNames]; simp)
    have hC3 : (hashSetOfArray (sliceExpectedWasmModule.functions.map (·.name))).contains sliceSpinSilentName = true :=
      hashSetOfArray_contains_of_mem _ _ (by rw [hFnNames]; simp)
    have hC4 : (hashSetOfArray (sliceExpectedWasmModule.functions.map (·.name))).contains slicePulseLoopName = true :=
      hashSetOfArray_contains_of_mem _ _ (by rw [hFnNames]; simp)
    simp only [List.forIn_cons, List.forIn_nil, hC0, hC1, hC2, hC3, hC4, ↓reduceIte,
      pure, Except.pure, Bind.bind, Except.bind]
  erw [hExpLoop]
  have hOpsEq : collectRuntimeOps sliceExpectedWasmModule.functions =
      sliceExpectedWasmModule.runtimeOperations := sliceCollectRuntimeOps
  rw [hOpsEq]
  exact except_eq_ok_unit (by decide +kernel)

private theorem sliceCacheValid :
    validateLazyCacheInitializers sliceExpectedWasmModule = .ok () :=
  except_eq_ok_unit (by decide +kernel)

private def uFVar (n : Nat) : FVarId := ⟨Name.num `_uniq n⟩

private theorem uFVar_ne {a b : Nat} (h : a ≠ b) : uFVar a ≠ uFVar b := by
  intro heq
  have hn : Name.num `_uniq a = Name.num `_uniq b := congrArg FVarId.name heq
  injection hn with _ hab
  exact h hab

private def fvarEq (a b : FVarId) : Bool := a.name == b.name

private theorem fvarEq_eq {a b : FVarId} (h : fvarEq a b = true) : a = b := by
  cases a; cases b
  exact congrArg FVarId.mk (LawfulBEq.eq_of_beq h)

mutual
private def isUsedFirInstr : Fir.Wasm.Instruction → Bool
  | .i32Const _ _ | .i64Const _ _ | .localGet _ | .localGetObject _ | .localSet _
  | .call _ | .i32Eq | .i64Eq | .br _ | .ret | .unreachable => true
  | .block _ body => isUsedFirCode body
  | .ifElse t e => isUsedFirCode t && isUsedFirCode e
  | _ => false

private def isUsedFirCode : List Fir.Wasm.Instruction → Bool
  | [] => true
  | inst :: rest => isUsedFirInstr inst && isUsedFirCode rest
end

mutual
private theorem checkInstruction_eq_of_used
    {c₁ c₂ : CheckContext}
    (hFunc : c₁.function = c₂.function)
    (hLabels : c₁.labels = c₂.labels)
    (hLoc : ∀ id, c₁.localKind? id = c₂.localKind? id)
    (hCall : ∀ tgt, c₁.callSignature? tgt = c₂.callSignature? tgt)
    (stack? : Option OperandStack) (inst : Fir.Wasm.Instruction)
    (hUsed : isUsedFirInstr inst = true) :
    checkInstruction c₁ stack? inst = checkInstruction c₂ stack? inst := by
  unfold isUsedFirInstr at hUsed
  split at hUsed
  · simp only [checkInstruction, hFunc]
  · simp only [checkInstruction, hFunc]
  · simp only [checkInstruction, hFunc, hLoc]
  · simp only [checkInstruction, hFunc, hLoc]
  · simp only [checkInstruction, hFunc, hLoc]
  · simp only [checkInstruction, hFunc, hCall]
  · simp only [checkInstruction, hFunc]
  · simp only [checkInstruction, checkBinaryPhysical, hFunc]
  · simp only [checkInstruction, CheckContext.findLabel?, hFunc, hLabels]
  · simp only [checkInstruction, hFunc]
  · simp only [checkInstruction]
  · rename_i label body
    have hBody := checkInstructions_eq_of_used
      (c₁ := { c₁ with labels := { fvarId := label, stack? } :: c₁.labels })
      (c₂ := { c₂ with labels := { fvarId := label, stack? } :: c₂.labels })
      hFunc (by simp [hLabels])
      (fun id => by simpa [CheckContext.localKind?] using hLoc id)
      (fun tgt => by simpa [CheckContext.callSignature?] using hCall tgt)
      stack? body hUsed
    simp only [checkInstruction]
    rw [hBody, hFunc]
  · rename_i t e
    simp only [Bool.and_eq_true] at hUsed
    have hT := fun stk => checkInstructions_eq_of_used hFunc hLabels hLoc hCall stk t hUsed.1
    have hE := fun stk => checkInstructions_eq_of_used hFunc hLabels hLoc hCall stk e hUsed.2
    simp only [checkInstruction, hFunc, hT, hE]
  · cases hUsed

private theorem checkInstructions_eq_of_used
    {c₁ c₂ : CheckContext}
    (hFunc : c₁.function = c₂.function)
    (hLabels : c₁.labels = c₂.labels)
    (hLoc : ∀ id, c₁.localKind? id = c₂.localKind? id)
    (hCall : ∀ tgt, c₁.callSignature? tgt = c₂.callSignature? tgt)
    (stack? : Option OperandStack) :
    ∀ (code : List Fir.Wasm.Instruction), isUsedFirCode code = true →
    checkInstructions c₁ stack? code = checkInstructions c₂ stack? code
  | [], _ => rfl
  | inst :: rest, hUsed => by
      simp only [isUsedFirCode, Bool.and_eq_true] at hUsed
      have hOne := checkInstruction_eq_of_used hFunc hLabels hLoc hCall stack? inst hUsed.1
      have hRest := fun stk => checkInstructions_eq_of_used hFunc hLabels hLoc hCall stk rest hUsed.2
      simp only [checkInstructions_cons, hOne, hRest]
end

private theorem foldl_localIndex_eq
    (xs : List (FVarId × AbiKind)) (m : Std.HashMap Name AbiKind) (id : FVarId)
    (hNodup : (xs.map (·.1.name)).Nodup)
    (hFresh : ∀ p ∈ xs, p.1.name ∉ m) :
    (xs.foldl (fun acc (fvarId, kind) => acc.insert fvarId.name kind) m).get? id.name =
      match xs.find? (·.1.name == id.name) with
      | some (_, k) => some k
      | none => m.get? id.name := by
  induction xs generalizing m with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨fid, k⟩
      simp only [List.map_cons, List.nodup_cons] at hNodup
      simp only [List.foldl_cons, List.find?_cons]
      have hRestFresh : ∀ q ∈ rest, q.1.name ∉ m.insert fid.name k := by
        intro q hq
        simp only [Std.HashMap.mem_insert, not_or]
        refine ⟨fun heq => hNodup.1 ?_, hFresh q (List.mem_cons_of_mem _ hq)⟩
        have hEqName : fid.name = q.1.name := LawfulBEq.eq_of_beq heq
        exact hEqName ▸ List.mem_map.mpr ⟨q, hq, rfl⟩
      rw [ih (m.insert fid.name k) hNodup.2 hRestFresh]
      by_cases hEq : fid.name = id.name
      · have hBeq : (fid.name == id.name) = true := by simp [hEq]
        have hNotInRest : rest.find? (·.1.name == id.name) = none := by
          rw [List.find?_eq_none]
          intro q hq hbeq
          have hqEq : q.1.name = id.name := LawfulBEq.eq_of_beq hbeq
          exact hNodup.1 (List.mem_map.mpr ⟨q, hq, hqEq.trans hEq.symm⟩)
        rw [hBeq, hNotInRest]
        simp [Std.HashMap.get?_eq_getElem?, hEq]
      · have hBeq : (fid.name == id.name) = false := beq_false_of_ne hEq
        rw [hBeq]
        cases rest.find? (·.1.name == id.name) with
        | some pair => rfl
        | none =>
            simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hBeq]

private theorem foldl_runtimeCalls_contains
    (imps : List Fir.Wasm.Import) (s : Std.HashSet RuntimeOp) (op : RuntimeOp) :
    (imps.foldl (fun calls import_ =>
      match import_.operation? with
      | some operation => calls.insert operation
      | none => calls) s).contains op =
      (s.contains op || imps.any (fun imp => imp.key == ImportKey.runtime op)) := by
  induction imps generalizing s with
  | nil => simp
  | cons imp rest ih =>
      simp only [List.foldl_cons, List.any_cons]
      cases hKey : imp.key with
      | external n =>
          have hOp : imp.operation? = none := by simp [Fir.Wasm.Import.operation?, hKey]
          have hBeq : (ImportKey.external n == ImportKey.runtime op) = false := rfl
          simpa [hOp, hBeq] using ih s
      | runtime op' =>
          have hOp : imp.operation? = some op' := by simp [Fir.Wasm.Import.operation?, hKey]
          have hBeq : (ImportKey.runtime op' == ImportKey.runtime op) = (op' == op) := rfl
          rw [hOp, ih (s.insert op'), hBeq, Std.HashSet.contains_insert]
          cases op' == op <;> cases s.contains op <;> simp

private theorem foldl_importDecl_get?
    (imps : List Fir.Wasm.Import) (m : Std.HashMap Name Signature) (n : Name) :
    (imps.foldl (fun calls import_ =>
      match import_.declaration? with
      | some name => insertDeclarationCall calls name import_.signature
      | none => calls) m).get? n =
      (m.get? n <|> (imps.find? (fun imp => imp.declaration? == some n)).map (·.signature)) := by
  induction imps generalizing m with
  | nil => simp
  | cons imp rest ih =>
      simp only [List.foldl_cons, List.find?_cons]
      cases hDecl : imp.declaration? with
      | none =>
          have hBeq : ((none : Option Name) == some n) = false := rfl
          simpa [hDecl, hBeq] using ih m
      | some k =>
          have hBeq : ((some k : Option Name) == some n) = (k == n) := rfl
          rw [ih, hBeq]
          unfold insertDeclarationCall
          by_cases hMem : m.contains k = true
          · simp only [hMem, ↓reduceIte]
            by_cases hkn : k = n
            · subst hkn
              cases hGet : m[k]? with
              | none =>
                  have := Std.HashMap.contains_eq_isSome_getElem? (m := m) (a := k)
                  rw [hGet, hMem] at this; cases this
              | some v =>
                  simp [Std.HashMap.get?_eq_getElem?, hGet]
            · simp [beq_false_of_ne hkn]
          · simp only [hMem, Bool.false_eq_true, ↓reduceIte]
            by_cases hkn : k = n
            · subst hkn
              cases hGet : m[k]? with
              | some v =>
                  have := Std.HashMap.contains_eq_isSome_getElem? (m := m) (a := k)
                  rw [hGet] at this; exact absurd this hMem
              | none =>
                  simp [Std.HashMap.get?_eq_getElem?, hGet]
            · have hBeq' : (k == n) = false := beq_false_of_ne hkn
              simp [hBeq', Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]

private theorem checkIndex_callSignature_eq (m : Fir.Wasm.Module) (tgt : CallTarget) :
    m.checkIndex.callSignature? tgt = m.callSignature? tgt := by
  cases tgt with
  | runtime op =>
      unfold Module.checkIndex CheckIndex.callSignature? Module.callSignature?
      dsimp only
      rw [← Array.foldl_toList]
      have hC := foldl_runtimeCalls_contains m.imports.toList
        (Std.HashSet.emptyWithCapacity m.runtimeOperations.size) op
      erw [hC]
      simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or]
      rw [← Array.any_toList]
  | declaration name =>
      unfold Module.checkIndex CheckIndex.callSignature? Module.callSignature?
      dsimp only
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      have hFuncs : ∀ (fs : List Fir.Wasm.Function) (acc : Std.HashMap Name Signature),
          (fs.foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature) acc).get? name =
            (acc.get? name <|> (fs.find? (·.name == name)).map (·.signature)) := by
        intro fs
        induction fs with
        | nil => intro acc; simp
        | cons f rest ih =>
            intro acc
            simp only [List.foldl_cons, List.find?_cons]
            rw [ih]
            unfold insertDeclarationCall
            by_cases hMem : acc.contains f.name = true
            · simp only [hMem, ↓reduceIte]
              by_cases hkn : f.name = name
              · subst hkn
                cases hGet : acc[f.name]? with
                | none =>
                    have := Std.HashMap.contains_eq_isSome_getElem? (m := acc) (a := f.name)
                    rw [hGet, hMem] at this; cases this
                | some v => simp [Std.HashMap.get?_eq_getElem?, hGet]
              · simp [beq_false_of_ne hkn]
            · simp only [hMem, Bool.false_eq_true, ↓reduceIte]
              by_cases hkn : f.name = name
              · subst hkn
                cases hGet : acc[f.name]? with
                | some v =>
                    have := Std.HashMap.contains_eq_isSome_getElem? (m := acc) (a := f.name)
                    rw [hGet] at this; exact absurd this hMem
                | none => simp [Std.HashMap.get?_eq_getElem?, hGet]
              · have hBeq : (f.name == name) = false := beq_false_of_ne hkn
                simp [hBeq, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      rw [hFuncs]
      have hImps := foldl_importDecl_get? m.imports.toList
        (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size)) name
      erw [hImps]
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_emptyWithCapacity]
      rw [← Array.find?_toList, ← Array.find?_toList]
      cases m.imports.toList.find? (fun imp => imp.declaration? == some name) <;> rfl

private theorem findLocalKind_eq_find (xs : List (FVarId × AbiKind)) (id : FVarId) :
    findLocalKind? xs id =
      match xs.find? (·.1.name == id.name) with
      | some (_, k) => some k
      | none => none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨fid, k⟩
      simp only [findLocalKind?, List.find?_cons]
      cases fid.name == id.name <;> simp [ih]

private theorem sliceFnCheck_unindexed (fn : Fir.Wasm.Function)
    (hNodup : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup)
    (hUsed : isUsedFirCode fn.body = true) :
    checkInstructions (validationContext sliceExpectedWasmModule.checkIndex sliceExpectedWasmModule fn)
      (some []) fn.body =
    checkInstructions
      { module := sliceExpectedWasmModule
        function := fn
        locals := (fn.params ++ fn.locals).toList } (some []) fn.body := by
  apply checkInstructions_eq_of_used
    (c₁ := validationContext sliceExpectedWasmModule.checkIndex sliceExpectedWasmModule fn)
    (c₂ := { module := sliceExpectedWasmModule
             function := fn
             locals := (fn.params ++ fn.locals).toList }) rfl rfl
  · intro id
    simp only [validationContext, CheckContext.localKind?]
    rw [← Array.foldl_toList, foldl_localIndex_eq _ _ _ hNodup (fun _ _ => by simp)]
    rw [findLocalKind_eq_find]
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_emptyWithCapacity]
  · intro tgt
    simp only [validationContext, CheckContext.callSignature?]
    exact checkIndex_callSignature_eq sliceExpectedWasmModule tgt
  · exact hUsed

private theorem sliceFnValid (i : Nat) (hi : i < 5) :
    validateFunctionWithIndex sliceExpectedWasmModule.checkIndex sliceExpectedWasmModule
      sliceExpectedWasmModule.functions[i]! = .ok () := by
  have noDupEmpty : firstDuplicateIndexed? (#[] : Array FVarId) = none :=
    firstDuplicateIndexed_empty
  have hIdx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hIdx with rfl | rfl | rfl | rfl | rfl
  · have hVars : ((sliceExpectedWasmModule.functions[0]!.params ++
        sliceExpectedWasmModule.functions[0]!.locals).map (·.fst)) =
        #[uFVar 1, uFVar 2, uFVar 3, uFVar 4, uFVar 5, uFVar 6] :=
      arrayEqBy_eq fvarEq_eq (by decide +kernel)
    have noDup : firstDuplicateIndexed? #[uFVar 1, uFVar 2, uFVar 3, uFVar 4, uFVar 5, uFVar 6] = none :=
      firstDuplicateFVarIds_eq_none_of_nodup _ (by simp [List.nodup_cons, uFVar_ne])
    have hLabels : (collectLabels sliceExpectedWasmModule.functions[0]!.body).toArray = #[] :=
      arrayEqBy_eq fvarEq_eq (by decide +kernel)
    have hNames : ((sliceExpectedWasmModule.functions[0]!.params ++
        sliceExpectedWasmModule.functions[0]!.locals).toList.map (·.1.name)) =
        [Name.num `_uniq 1, Name.num `_uniq 2, Name.num `_uniq 3,
         Name.num `_uniq 4, Name.num `_uniq 5, Name.num `_uniq 6] := by decide +kernel
    unfold validateFunctionWithIndex
    simp only [hVars, noDup, hLabels, noDupEmpty]
    rw [sliceFnCheck_unindexed _ (by rw [hNames]; simp [List.nodup_cons]) (by decide +kernel)]
    exact except_eq_ok_unit (by decide +kernel)
  · have hVars : ((sliceExpectedWasmModule.functions[1]!.params ++
        sliceExpectedWasmModule.functions[1]!.locals).map (·.fst)) =
        #[uFVar 1, uFVar 2] :=
      arrayEqBy_eq fvarEq_eq (by decide +kernel)
    have noDup : firstDuplicateIndexed? #[uFVar 1, uFVar 2] = none :=
      firstDuplicateFVarIds_eq_none_of_nodup _ (by simp [List.nodup_cons, uFVar_ne])
    have hLabels : (collectLabels sliceExpectedWasmModule.functions[1]!.body).toArray = #[] :=
      arrayEqBy_eq fvarEq_eq (by decide +kernel)
    have hNames : ((sliceExpectedWasmModule.functions[1]!.params ++
        sliceExpectedWasmModule.functions[1]!.locals).toList.map (·.1.name)) =
        [Name.num `_uniq 1, Name.num `_uniq 2] := by decide +kernel
    unfold validateFunctionWithIndex
    simp only [hVars, noDup, hLabels, noDupEmpty]
    rw [sliceFnCheck_unindexed _ (by rw [hNames]; simp [List.nodup_cons]) (by decide +kernel)]
    exact except_eq_ok_unit (by decide +kernel)
  · have hVars : ((sliceExpectedWasmModule.functions[2]!.params ++
        sliceExpectedWasmModule.functions[2]!.locals).map (·.fst)) =
        #[uFVar 1, uFVar 2, uFVar 3] :=
      arrayEqBy_eq fvarEq_eq (by decide +kernel)
    have noDup : firstDuplicateIndexed? #[uFVar 1, uFVar 2, uFVar 3] = none :=
      firstDuplicateFVarIds_eq_none_of_nodup _ (by simp [List.nodup_cons, uFVar_ne])
    have hLabels : (collectLabels sliceExpectedWasmModule.functions[2]!.body).toArray = #[] :=
      arrayEqBy_eq fvarEq_eq (by decide +kernel)
    have hNames : ((sliceExpectedWasmModule.functions[2]!.params ++
        sliceExpectedWasmModule.functions[2]!.locals).toList.map (·.1.name)) =
        [Name.num `_uniq 1, Name.num `_uniq 2, Name.num `_uniq 3] := by decide +kernel
    unfold validateFunctionWithIndex
    simp only [hVars, noDup, hLabels, noDupEmpty]
    rw [sliceFnCheck_unindexed _ (by rw [hNames]; simp [List.nodup_cons]) (by decide +kernel)]
    exact except_eq_ok_unit (by decide +kernel)
  · have hVars : ((sliceExpectedWasmModule.functions[3]!.params ++
        sliceExpectedWasmModule.functions[3]!.locals).map (·.fst)) =
        #[uFVar 1, uFVar 2, uFVar 3] :=
      arrayEqBy_eq fvarEq_eq (by decide +kernel)
    have noDup : firstDuplicateIndexed? #[uFVar 1, uFVar 2, uFVar 3] = none :=
      firstDuplicateFVarIds_eq_none_of_nodup _ (by simp [List.nodup_cons, uFVar_ne])
    have hLabels : (collectLabels sliceExpectedWasmModule.functions[3]!.body).toArray = #[] :=
      arrayEqBy_eq fvarEq_eq (by decide +kernel)
    have hNames : ((sliceExpectedWasmModule.functions[3]!.params ++
        sliceExpectedWasmModule.functions[3]!.locals).toList.map (·.1.name)) =
        [Name.num `_uniq 1, Name.num `_uniq 2, Name.num `_uniq 3] := by decide +kernel
    unfold validateFunctionWithIndex
    simp only [hVars, noDup, hLabels, noDupEmpty]
    rw [sliceFnCheck_unindexed _ (by rw [hNames]; simp [List.nodup_cons]) (by decide +kernel)]
    exact except_eq_ok_unit (by decide +kernel)
  · have hVars : ((sliceExpectedWasmModule.functions[4]!.params ++
        sliceExpectedWasmModule.functions[4]!.locals).map (·.fst)) =
        #[uFVar 1, uFVar 2, uFVar 3] :=
      arrayEqBy_eq fvarEq_eq (by decide +kernel)
    have noDup : firstDuplicateIndexed? #[uFVar 1, uFVar 2, uFVar 3] = none :=
      firstDuplicateFVarIds_eq_none_of_nodup _ (by simp [List.nodup_cons, uFVar_ne])
    have hLabels : (collectLabels sliceExpectedWasmModule.functions[4]!.body).toArray = #[] :=
      arrayEqBy_eq fvarEq_eq (by decide +kernel)
    have hNames : ((sliceExpectedWasmModule.functions[4]!.params ++
        sliceExpectedWasmModule.functions[4]!.locals).toList.map (·.1.name)) =
        [Name.num `_uniq 1, Name.num `_uniq 2, Name.num `_uniq 3] := by decide +kernel
    unfold validateFunctionWithIndex
    simp only [hVars, noDup, hLabels, noDupEmpty]
    rw [sliceFnCheck_unindexed _ (by rw [hNames]; simp [List.nodup_cons]) (by decide +kernel)]
    exact except_eq_ok_unit (by decide +kernel)

/-- Symbolic Wasm validation succeeds for the lowered vertical-slice module. -/
theorem sliceWasmModule_valid :
    Fir.Wasm.validateModule sliceWasmModule = .ok () := by
  rw [sliceWasmModule_eq]
  unfold Fir.Wasm.validateModule
  simp only [sliceShapeValid, sliceCacheValid, Bind.bind, Except.bind]
  change sliceExpectedWasmModule.functions.toList.forM
    (validateFunctionWithIndex sliceExpectedWasmModule.checkIndex sliceExpectedWasmModule) = .ok ()
  have hList : sliceExpectedWasmModule.functions.toList =
      [sliceExpectedWasmModule.functions[0]!,
       sliceExpectedWasmModule.functions[1]!,
       sliceExpectedWasmModule.functions[2]!,
       sliceExpectedWasmModule.functions[3]!,
       sliceExpectedWasmModule.functions[4]!] := rfl
  rw [hList]
  simp only [List.forM, Bind.bind, Except.bind,
    sliceFnValid 0 (by omega), sliceFnValid 1 (by omega),
    sliceFnValid 2 (by omega), sliceFnValid 3 (by omega),
    sliceFnValid 4 (by omega)]
  rfl

/-- Concrete Talos Wasm32 module adapted directly from `sliceWasmModule`. -/
def sliceAdaptedModule : AdaptedModule :=
  match FirTalos.adapt sliceWasmModule with
  | .ok m => m
  | .error _ => { wasmModule := default, sourceMap := default }

/-- Explicit Talos `Wasm.Module` produced by adapting `sliceWasmModule`. -/
def sliceExpectedWasm : Wasm.Module :=
  { imports :=
      [ { module := "fir", name := "inc_0", params := [.i32], results := [] },
        { module := "fir", name := "dec_1", params := [.i32], results := [] },
        { module := "fir", name := "alloc_ctor_2", params := [.i32], results := [.i32] },
        { module := "fir", name := "get_tag_3", params := [.i32], results := [.i64] },
        { module := "fir", name := "oproj_4", params := [.i32], results := [.i32] },
        { module := "lean.extern", name := "Fir.Compiler.VerticalSliceBits32.slicePulse",
          params := [.i32], results := [.i32] } ]
    funcs :=
      [ { params := [.i32, .i32]
          locals := [.i32, .i32, .i32, .i32]
          results := [.i32]
          body :=
            [ .localGet 0, .const 0, .eq,
              .iff 0 0
                [ .localGet 1, .call 0,
                  .localGet 1, .call 7, .localSet 2,
                  .localGet 2, .localGet 1, .call 8, .localSet 3,
                  .localGet 1, .call 1,
                  .localGet 2, .call 1,
                  .localGet 3, .ret ]
                [ .localGet 0, .const 1, .eq,
                  .iff 0 0
                    [ .localGet 0, .localGet 1, .call 9, .localSet 4,
                      .localGet 1, .call 1,
                      .localGet 4, .ret ]
                    [ .localGet 0, .const 2, .eq,
                      .iff 0 0
                        [ .localGet 1, .call 10, .localSet 5,
                          .localGet 5, .ret ]
                        [ .unreachable ] ] ],
              .unreachable ] },
        { params := [.i32]
          locals := [.i32]
          results := [.i32]
          body := [ .localGet 0, .call 2, .localSet 1, .localGet 1, .ret ] },
        { params := [.i32, .i32]
          locals := [.i32]
          results := [.i32]
          body :=
            [ .localGet 0, .call 3, .constI64 0, .eqI64,
              .iff 0 0
                [ .localGet 1, .call 0, .localGet 1, .ret ]
                [ .localGet 0, .call 3, .constI64 1, .eqI64,
                  .iff 0 0
                    [ .localGet 0, .call 4, .localSet 2,
                      .localGet 2, .call 0,
                      .localGet 2, .ret ]
                    [ .unreachable ] ],
              .unreachable ] },
        { params := [.i32, .i32]
          locals := [.i32]
          results := [.i32]
          body :=
            [ .localGet 0, .const 1, .eq,
              .iff 0 0
                [ .localGet 0, .localGet 1, .call 9, .localSet 2,
                  .localGet 2, .ret ]
                [ .localGet 1, .call 0, .localGet 1, .ret ],
              .unreachable ] },
        { params := [.i32]
          locals := [.i32, .i32]
          results := [.i32]
          body :=
            [ .localGet 0, .call 5, .localSet 1,
              .localGet 1, .call 10, .localSet 2,
              .localGet 2, .ret ] } ]
    exports :=
      [ { name := "Fir.Compiler.VerticalSliceBits32.sliceEntry", funcIdx := 6 },
        { name := "Fir.Compiler.VerticalSliceBits32.wrapBox", funcIdx := 7 },
        { name := "Fir.Compiler.VerticalSliceBits32.unwrapBox", funcIdx := 8 },
        { name := "Fir.Compiler.VerticalSliceBits32.spinSilent", funcIdx := 9 },
        { name := "Fir.Compiler.VerticalSliceBits32.pulseLoop", funcIdx := 10 } ]
    memory := none
    memoryExports := []
    globals := [] }

mutual
private def toSmallWasmInstr : Wasm.Instruction → Option SmallWasmInstr
  | .localGet a => some (.localGet a)
  | .localSet a => some (.localSet a)
  | .const a => some (.const a)
  | .constI64 a => some (.constI64 a)
  | .eq => some .eq
  | .eqI64 => some .eqI64
  | .call a => some (.call a)
  | .br a => some (.br a)
  | .ret => some .ret
  | .unreachable => some .unreachable
  | .block p r b pt rt => (toSmallWasmProg b).map (fun b' => .block p r b' pt rt)
  | .iff p r t e pt rt =>
      match toSmallWasmProg t, toSmallWasmProg e with
      | some t', some e' => some (.iff p r t' e' pt rt)
      | _, _ => none
  | _ => none

private def toSmallWasmProg : List Wasm.Instruction → Option (List SmallWasmInstr)
  | [] => some []
  | a :: as =>
      match toSmallWasmInstr a, toSmallWasmProg as with
      | some a', some as' => some (a' :: as')
      | _, _ => none
end

mutual
private def smallWasmInstrEq : SmallWasmInstr → SmallWasmInstr → Bool
  | .localGet a, .localGet b => a == b
  | .localSet a, .localSet b => a == b
  | .const a, .const b => a == b
  | .constI64 a, .constI64 b => a == b
  | .eq, .eq => true
  | .eqI64, .eqI64 => true
  | .call a, .call b => a == b
  | .br a, .br b => a == b
  | .ret, .ret => true
  | .unreachable, .unreachable => true
  | .block p₁ r₁ b₁ pt₁ rt₁, .block p₂ r₂ b₂ pt₂ rt₂ =>
      p₁ == p₂ && r₁ == r₂ && smallWasmProgEq b₁ b₂ && decide (pt₁ = pt₂) && decide (rt₁ = rt₂)
  | .iff p₁ r₁ t₁ e₁ pt₁ rt₁, .iff p₂ r₂ t₂ e₂ pt₂ rt₂ =>
      p₁ == p₂ && r₁ == r₂ && smallWasmProgEq t₁ t₂ && smallWasmProgEq e₁ e₂ && decide (pt₁ = pt₂) && decide (rt₁ = rt₂)
  | _, _ => false

private def smallWasmProgEq : List SmallWasmInstr → List SmallWasmInstr → Bool
  | [], [] => true
  | a :: as, b :: bs => smallWasmInstrEq a b && smallWasmProgEq as bs
  | _, _ => false
end

mutual
private theorem smallWasmInstrEq_eq : ∀ {a b : SmallWasmInstr}, smallWasmInstrEq a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp [smallWasmInstrEq] at h
  all_goals first
    | exact congrArg _ h
    | rfl
    | (obtain ⟨⟨⟨⟨rfl, rfl⟩, hb⟩, rfl⟩, rfl⟩ := h; rw [smallWasmProgEq_eq hb])
    | (obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, ht⟩, he⟩, rfl⟩, rfl⟩ := h; rw [smallWasmProgEq_eq ht, smallWasmProgEq_eq he])

private theorem smallWasmProgEq_eq : ∀ {xs ys : List SmallWasmInstr}, smallWasmProgEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [smallWasmProgEq, Bool.and_eq_true] at h
      rw [smallWasmInstrEq_eq h.1, smallWasmProgEq_eq h.2]
end

mutual
private def fromSmallWasmInstr : SmallWasmInstr → Wasm.Instruction
  | .localGet a => .localGet a
  | .localSet a => .localSet a
  | .const a => .const a
  | .constI64 a => .constI64 a
  | .eq => .eq
  | .eqI64 => .eqI64
  | .call a => .call a
  | .br a => .br a
  | .ret => .ret
  | .unreachable => .unreachable
  | .block p r b pt rt => .block p r (fromSmallWasmProg b) pt rt
  | .iff p r t e pt rt => .iff p r (fromSmallWasmProg t) (fromSmallWasmProg e) pt rt

private def fromSmallWasmProg : List SmallWasmInstr → List Wasm.Instruction
  | [] => []
  | a :: as => fromSmallWasmInstr a :: fromSmallWasmProg as
end

mutual
private theorem toSmallWasmInstr_sound :
    ∀ {a : Wasm.Instruction} {s : SmallWasmInstr},
      toSmallWasmInstr a = some s → fromSmallWasmInstr s = a := by
  intro a s ha
  unfold toSmallWasmInstr at ha
  split at ha
  · cases ha; rfl
  · cases ha; rfl
  · cases ha; rfl
  · cases ha; rfl
  · cases ha; rfl
  · cases ha; rfl
  · cases ha; rfl
  · cases ha; rfl
  · cases ha; rfl
  · cases ha; rfl
  · rename_i p r b pt rt
    cases hB : toSmallWasmProg b with
    | none => simp [hB] at ha
    | some b' =>
        simp [hB] at ha; subst ha
        simp only [fromSmallWasmInstr, toSmallWasmProg_sound hB]
  · rename_i p r t e pt rt
    cases hT : toSmallWasmProg t <;> cases hE : toSmallWasmProg e <;> simp [hT, hE] at ha
    subst ha
    simp only [fromSmallWasmInstr, toSmallWasmProg_sound hT, toSmallWasmProg_sound hE]
  · cases ha

private theorem toSmallWasmProg_sound :
    ∀ {xs : List Wasm.Instruction} {ss : List SmallWasmInstr},
      toSmallWasmProg xs = some ss → fromSmallWasmProg ss = xs
  | [], ss, h => by simp [toSmallWasmProg] at h; subst h; rfl
  | x :: xs, ss, h => by
      simp only [toSmallWasmProg] at h
      cases hx : toSmallWasmInstr x <;> cases hxs : toSmallWasmProg xs <;> simp [hx, hxs] at h
      subst h
      simp only [fromSmallWasmProg, toSmallWasmInstr_sound hx, toSmallWasmProg_sound hxs]
end

private def wasmProgEq (xs ys : List Wasm.Instruction) : Bool :=
  match toSmallWasmProg xs, toSmallWasmProg ys with
  | some xs', some ys' => smallWasmProgEq xs' ys'
  | _, _ => false

private theorem wasmProgEq_eq {xs ys : List Wasm.Instruction} (h : wasmProgEq xs ys = true) :
    xs = ys := by
  unfold wasmProgEq at h
  cases hx : toSmallWasmProg xs <;> cases hy : toSmallWasmProg ys <;> simp [hx, hy] at h
  have hEq := smallWasmProgEq_eq h
  subst hEq
  exact (toSmallWasmProg_sound hx).symm.trans (toSmallWasmProg_sound hy)

private def wasmFuncEq (a b : Wasm.Function) : Bool :=
  decide (a.params = b.params) && decide (a.locals = b.locals) &&
    decide (a.results = b.results) && decide (a.typeIdx = b.typeIdx) &&
    wasmProgEq a.body b.body

private theorem wasmFuncEq_eq {a b : Wasm.Function} (h : wasmFuncEq a b = true) : a = b := by
  cases a; cases b
  simp only [wasmFuncEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [h1, h2, h3, h4, wasmProgEq_eq h5]

private def wasmImportEq (a b : Wasm.ImportDecl) : Bool :=
  a.module == b.module && a.name == b.name &&
    decide (a.params = b.params) && decide (a.results = b.results)

private theorem wasmImportEq_eq {a b : Wasm.ImportDecl} (h : wasmImportEq a b = true) : a = b := by
  cases a; cases b
  simp only [wasmImportEq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [h1, h2, h3, h4]

private def wasmExportEq (a b : Wasm.Export) : Bool :=
  a.name == b.name && a.funcIdx == b.funcIdx

private theorem wasmExportEq_eq {a b : Wasm.Export} (h : wasmExportEq a b = true) : a = b := by
  cases a; cases b
  simp only [wasmExportEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, h.2]

theorem sliceExpectedWasm_valid : sliceExpectedWasm.validate = .ok () :=
  except_eq_ok_unit (by decide +kernel)

theorem sliceAdaptedModule_eq_expected :
    FirTalos.adapt sliceWasmModule = .ok
      { wasmModule := sliceExpectedWasm
        sourceMap := {
          functionOrigins :=
            sliceExpectedWasmModule.imports.map (FunctionOrigin.import ·.key) ++
            sliceExpectedWasmModule.functions.map (FunctionOrigin.definition ·.name) } } := by
  unfold FirTalos.adapt
  rw [sliceWasmModule_valid]
  rw [sliceWasmModule_eq]
  have hFuncs :
      sliceExpectedWasmModule.functions.toList.mapM (FirTalos.function sliceExpectedWasmModule) =
      .ok sliceExpectedWasm.funcs :=
    exceptOkEq_eq (listEqBy_eq wasmFuncEq_eq) (by decide +kernel)
  simp only [hFuncs, Bind.bind, Except.bind, pure, Except.pure]
  have hImports :
      sliceExpectedWasmModule.imports.toList.map importDecl = sliceExpectedWasm.imports := by
    simp only [sliceExpectedWasmModule, slicePulseName_spelling]
    exact listEqBy_eq wasmImportEq_eq (by decide +kernel)
  have hExports :
      (sliceExpectedWasmModule.exports.toList.filterMap fun name =>
        (sliceExpectedWasmModule.functions.findIdx? (·.name == name)).map fun index =>
          { name := name.toString, funcIdx := sliceExpectedWasmModule.imports.size + index : Wasm.Export }) =
      sliceExpectedWasm.exports := by
    have hList : sliceExpectedWasmModule.exports.toList =
        [sliceEntryName, sliceWrapBoxName, sliceUnwrapBoxName, sliceSpinSilentName, slicePulseLoopName] := rfl
    rw [hList]
    simp only [List.filterMap_cons, List.filterMap_nil,
      sliceEntryName_toString, sliceWrapBoxName_toString, sliceUnwrapBoxName_toString,
      sliceSpinSilentName_toString, slicePulseLoopName_toString]
    exact listEqBy_eq wasmExportEq_eq (by decide +kernel)
  have hMod :
      ({ funcs := sliceExpectedWasm.funcs
         imports := sliceExpectedWasmModule.imports.toList.map importDecl
         exports := sliceExpectedWasmModule.exports.toList.filterMap fun name =>
           (sliceExpectedWasmModule.functions.findIdx? (·.name == name)).map fun index =>
             { name := name.toString, funcIdx := sliceExpectedWasmModule.imports.size + index : Wasm.Export }
         memory := sliceExpectedWasmModule.memory.map fun memory =>
           { pagesMin := memory.pagesMin
             pagesMax := memory.pagesMax
             data := sliceExpectedWasmModule.dataSegments.toList.map dataSegment }
         memoryExports := sliceExpectedWasmModule.memory.toList.filterMap fun memory =>
           memory.exportName.map fun name => (name, 0)
         globals := globalDecls sliceExpectedWasmModule } : Wasm.Module) = sliceExpectedWasm := by
    have hGlobals : globalDecls sliceExpectedWasmModule = [] := rfl
    rw [hImports, hExports, hGlobals]
    rfl
  rw [hMod, sliceExpectedWasm_valid]

theorem sliceAdaptedModule_adapted :
    FirTalos.adapt sliceWasmModule = .ok sliceAdaptedModule := by
  simp [sliceAdaptedModule, sliceAdaptedModule_eq_expected]

theorem sliceAdaptedModule_wasm_eq :
    sliceAdaptedModule.wasmModule = sliceExpectedWasm := by
  simp [sliceAdaptedModule, sliceAdaptedModule_eq_expected]

end Adaptation

/-- Real Wasm32-to-Talos `TargetBackend .bits32` running `Fir.Wasm.lower` and
`FirTalos.adapt` (which enforces both `Fir.Wasm.validateModule` and Talos
`Wasm.Module.validate`). -/
def wasm32TalosBackend : Fir.Compiler.TargetBackend .bits32 where
  Artifact := AdaptedModule
  Export := Nat
  EntryAbi := List Wasm.ValueType × List Wasm.ValueType
  CompileError := String
  compile := fun program entries =>
    match Fir.Wasm.lower program with
    | .error e => .error (reprStr e)
    | .ok wasmMod =>
        match FirTalos.adapt wasmMod with
        | .error e => .error (reprStr e)
        | .ok adapted =>
            if entries.all (fun name => adapted.wasmModule.exports.any (·.name == name.toString)) then
              .ok adapted
            else
              .error "missing requested export"
  lookupExport := fun adapted entry =>
    match adapted.wasmModule.exports.find? (·.name == entry.toString) with
    | none => none
    | some exp =>
        match adapted.wasmModule.funcs[exp.funcIdx - adapted.wasmModule.imports.length]? with
        | none => none
        | some fn => some (exp.funcIdx, (fn.params, fn.results))
  Supported := fun program entries =>
    Fir.LeanIR.Spec.checkTypedImpureProgram .bits32 .leanC program = true ∧
    entries.all (fun name => (program.findDecl? name).isSome) = true

/-- Fixed compiled artifact for `sliceEntry` through `Lcnf.compileEntry` →
`Fir.Wasm.lower` → `FirTalos.adapt`. -/
def sliceCompiledArtifact :
    Fir.Compiler.CompiledArtifact wasm32TalosBackend sliceProgram #[sliceEntryName] sliceEntryName where
  artifact := sliceAdaptedModule
  exportSymbol := (6 : Nat)
  abi := (([.i32, .i32], [.i32]) : List Wasm.ValueType × List Wasm.ValueType)
  compiled := by
    change (match Fir.Wasm.lower sliceProgram with
      | Except.error e => Except.error (reprStr e)
      | Except.ok wasmMod =>
          match FirTalos.adapt wasmMod with
          | Except.error e => Except.error (reprStr e)
          | Except.ok adapted =>
              if (#[sliceEntryName].all fun name =>
                  adapted.wasmModule.exports.any (·.name == name.toString)) then
                Except.ok adapted
              else
                Except.error "missing requested export") = Except.ok sliceAdaptedModule
    rw [sliceWasmModule_lowered]; dsimp only
    rw [sliceAdaptedModule_adapted]; dsimp only
    rw [sliceAdaptedModule_wasm_eq]
    have hAll : (#[sliceEntryName].all fun name =>
        sliceExpectedWasm.exports.any (·.name == name.toString)) = true := by
      simp [sliceExpectedWasm, sliceEntryName_toString]
    rw [hAll]
    rfl
  exported := by
    change (match sliceAdaptedModule.wasmModule.exports.find? (·.name == sliceEntryName.toString) with
      | none => none
      | some exp =>
          match sliceAdaptedModule.wasmModule.funcs[exp.funcIdx - sliceAdaptedModule.wasmModule.imports.length]? with
          | none => none
          | some fn => some (exp.funcIdx, (fn.params, fn.results))) =
      some (6, ([.i32, .i32], [.i32]))
    rw [sliceAdaptedModule_wasm_eq]
    simp [sliceExpectedWasm, sliceEntryName_toString]

/-! ## Section 2: Concrete Pure Wasm32 Talos Host Environment -/

/-- Deterministic target-side oracle for `slicePulse`. -/
abbrev SliceTargetOracle := Word32 → MemoryState → Nat → SliceTargetReply

private def word32OfUInt32 (u : UInt32) : Word32 :=
  Word32.ofUInt32 u

@[simp] theorem word32OfUInt32_ofNat (w : Word32) :
    word32OfUInt32 (UInt32.ofNat w.value) = w := by
  rcases w with ⟨val, hLt⟩
  have hLt' : val < UInt32.size := hLt
  simp [word32OfUInt32, Word32.ofUInt32, UInt32.toNat_ofNat_of_lt' hLt']

private def sliceHostFunc0 : Wasm.HostFn SliceHostState :=
  { params := [.i32], results := []
    invoke := fun st args =>
      match args with
      | [.i32 w] =>
          match incrementReference st.host.mem (word32OfUInt32 w) 1 true with
          | .ok mem' =>
              .Return [] { st with host := { st.host with mem := mem', lastTrap? := none } }
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "inc failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "inc arity") } }
            "inc arity" }

private def sliceHostFunc1 : Wasm.HostFn SliceHostState :=
  { params := [.i32], results := []
    invoke := fun st args =>
      match args with
      | [.i32 w] =>
          match decrementReferenceOnce st.host.mem (word32OfUInt32 w) true with
          | .ok mem' =>
              .Return [] { st with host := { st.host with mem := mem', lastTrap? := none } }
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "dec failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "dec arity") } }
            "dec arity" }

private def sliceHostFunc2 : Wasm.HostFn SliceHostState :=
  { params := [.i32], results := [.i32]
    invoke := fun st args =>
      match args with
      | [.i32 w] =>
          let fieldWord := word32OfUInt32 w
          match allocateConstructor st.host.mem sliceWrapCtorInfo #[fieldWord] with
          | .ok (mem', addr) =>
              .Return [.i32 (UInt32.ofNat addr.value)]
                { st with host := { st.host with mem := mem', lastTrap? := none } }
          | .error (.target (.addressSpaceExhausted requestedEnd)) =>
              .Trap
                { st with host := { st.host with
                    lastTrap? := some (.heapExhausted sliceWrapCtorInfo #[fieldWord] requestedEnd) } }
                "heap exhausted"
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "alloc_ctor failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "alloc arity") } }
            "alloc arity" }

private def sliceHostFunc3 : Wasm.HostFn SliceHostState :=
  { params := [.i32], results := [.i64]
    invoke := fun st args =>
      match args with
      | [.i32 w] =>
          match readTag st.host.mem (word32OfUInt32 w) with
          | .ok tag => .Return [.i64 tag] st
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "get_tag failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "get_tag arity") } }
            "get_tag arity" }

private def sliceHostFunc4 : Wasm.HostFn SliceHostState :=
  { params := [.i32], results := [.i32]
    invoke := fun st args =>
      match args with
      | [.i32 w] =>
          match readObjectField st.host.mem (word32OfUInt32 w) 0 with
          | .ok fieldWord => .Return [.i32 (UInt32.ofNat fieldWord.value)] st
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "oproj failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "oproj arity") } }
            "oproj arity" }

private def sliceHostFunc5 (tgtOracle : SliceTargetOracle) : Wasm.HostFn SliceHostState :=
  { params := [.i32], results := [.i32]
    invoke := fun st args =>
      match args with
      | [.i32 w] =>
          match tgtOracle (word32OfUInt32 w) st.host.mem st.host.world with
          | .ok resWord mem' ev =>
              .Return [.i32 (UInt32.ofNat resWord.value)]
                { st with host := {
                    mem := mem'
                    world := ev.worldAfter
                    trace := st.host.trace.push ev
                    lastTrap? := none } }
          | .refuse reason =>
              .Trap { st with host := { st.host with
                  lastTrap? := some (.externalRefusal slicePulseName reason) } }
                reason
          | .panic msg =>
              .Trap { st with host := { st.host with
                  lastTrap? := some (.externalPanic msg) } }
                msg
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "extern arity") } }
            "extern arity" }

/-- Concrete Pure Wasm32 Talos `HostEnv` backing all 6 imports of
`sliceExpectedWasm` directly via `Fir.Wasm.Concrete` operations and
`tgtOracle`. -/
def sliceHostEnv (tgtOracle : SliceTargetOracle) : Wasm.HostEnv SliceHostState where
  funcs :=
    [ sliceHostFunc0, sliceHostFunc1, sliceHostFunc2,
      sliceHostFunc3, sliceHostFunc4, sliceHostFunc5 tgtOracle ]

/-- Initial Talos `Wasm.Store` for a concrete `(mem, world)` start. -/
def sliceInitialStore (mem : MemoryState) (world : Nat) : Wasm.Store SliceHostState :=
  { globals := { globals := [] }
    mem := { pages := 0, bytes := fun _ => 0 }
    host := { mem := mem, world := world, trace := #[], lastTrap? := none } }

/-! #### Fast O(1) Accessors for `sliceExpectedWasm` and `sliceHostEnv` -/

private theorem sliceExpectedWasm_imp0 :
    sliceExpectedWasm.imports[0]? = some { module := "fir", name := "inc_0", params := [.i32], results := [] } := rfl

private theorem sliceExpectedWasm_imp1 :
    sliceExpectedWasm.imports[1]? = some { module := "fir", name := "dec_1", params := [.i32], results := [] } := rfl

private theorem sliceExpectedWasm_imp2 :
    sliceExpectedWasm.imports[2]? = some { module := "fir", name := "alloc_ctor_2", params := [.i32], results := [.i32] } := rfl

private theorem sliceExpectedWasm_imp3 :
    sliceExpectedWasm.imports[3]? = some { module := "fir", name := "get_tag_3", params := [.i32], results := [.i64] } := rfl

private theorem sliceExpectedWasm_imp4 :
    sliceExpectedWasm.imports[4]? = some { module := "fir", name := "oproj_4", params := [.i32], results := [.i32] } := rfl

private theorem sliceExpectedWasm_imp5 :
    sliceExpectedWasm.imports[5]? = some { module := "lean.extern", name := "Fir.Compiler.VerticalSliceBits32.slicePulse", params := [.i32], results := [.i32] } := rfl

private theorem sliceExpectedWasm_imports_len : sliceExpectedWasm.imports.length = 6 := rfl

private theorem sliceExpectedWasm_imp_ge6 {id : Nat} (h : 6 ≤ id) :
    sliceExpectedWasm.imports[id]? = none :=
  List.getElem?_eq_none (by rw [sliceExpectedWasm_imports_len]; exact h)

private theorem sliceExpectedWasm_fn0 :
    sliceExpectedWasm.funcs[0]? = some sliceExpectedWasm.funcs[0]! := rfl

private theorem sliceExpectedWasm_fn1 :
    sliceExpectedWasm.funcs[1]? = some sliceExpectedWasm.funcs[1]! := rfl

private theorem sliceExpectedWasm_fn2 :
    sliceExpectedWasm.funcs[2]? = some sliceExpectedWasm.funcs[2]! := rfl

private theorem sliceExpectedWasm_fn3 :
    sliceExpectedWasm.funcs[3]? = some sliceExpectedWasm.funcs[3]! := rfl

private theorem sliceExpectedWasm_fn4 :
    sliceExpectedWasm.funcs[4]? = some sliceExpectedWasm.funcs[4]! := rfl

private theorem sliceHostEnv_func0 (tgtOracle : SliceTargetOracle) :
    (sliceHostEnv tgtOracle).funcs[0]? = some sliceHostFunc0 := rfl

private theorem sliceHostEnv_func1 (tgtOracle : SliceTargetOracle) :
    (sliceHostEnv tgtOracle).funcs[1]? = some sliceHostFunc1 := rfl

private theorem sliceHostEnv_func2 (tgtOracle : SliceTargetOracle) :
    (sliceHostEnv tgtOracle).funcs[2]? = some sliceHostFunc2 := rfl

private theorem sliceHostEnv_func3 (tgtOracle : SliceTargetOracle) :
    (sliceHostEnv tgtOracle).funcs[3]? = some sliceHostFunc3 := rfl

private theorem sliceHostEnv_func4 (tgtOracle : SliceTargetOracle) :
    (sliceHostEnv tgtOracle).funcs[4]? = some sliceHostFunc4 := rfl

private theorem sliceHostEnv_func5 (tgtOracle : SliceTargetOracle) :
    (sliceHostEnv tgtOracle).funcs[5]? = some (sliceHostFunc5 tgtOracle) := rfl

/-! ## Section 3: Total Deterministic Small-Step Talos Machine & Maximal-Run Semantics -/

/-- Target behavior type for the vertical-slice Wasm32 machine. -/
abbrev SliceTargetBehavior :=
  Fir.Compiler.Behavior (Spec.Event .bits32) (MemoryState × Word32) ExhaustionWitness

/-- Classify a Talos trap store into `.exhausted`, `.definedFail`, or `.goesWrong`. -/
def classifyTrap (stepIdx : Nat) (trapStore : Wasm.Store SliceHostState) : SliceTargetBehavior :=
  match trapStore.host.lastTrap? with
  | some (.heapExhausted info fields requestedEnd) =>
      let req := (ConstructorLayout.ofInfo info).allocationBytes
      let avail := wordModulus - trapStore.host.mem.heapCursor
      if hEx : avail < req then
        match allocateConstructor trapStore.host.mem info fields with
        | .error (.target (.addressSpaceExhausted r)) =>
            if r == requestedEnd then
              .exhausted trapStore.host.trace trapStore.host.world
                { kind := .heapMemory
                  operation := "allocateConstructor"
                  stepIndex := stepIdx
                  requested := req
                  available := avail
                  exceeded := hEx }
            else
              .goesWrong trapStore.host.trace
        | _ =>
            .goesWrong trapStore.host.trace
      else
        .goesWrong trapStore.host.trace
  | some (.externalRefusal name reason) =>
      .definedFail trapStore.host.trace trapStore.host.world (.externalRefusal name reason)
  | some (.externalPanic msg) =>
      .definedFail trapStore.host.trace trapStore.host.world (.panic msg)
  | _ =>
      .goesWrong trapStore.host.trace

/-- Atomic Wasm instructions executed via Talos `Wasm.execOne` in the vertical
slice's lowered functions. Every other atomic instruction is safely rejected to
`.goesWrong` without affecting the module's instructions. -/
def isSliceAtomic : Wasm.Instruction → Bool
  | .localGet _ | .localSet _ | .const _ | .constI64 _ | .eq | .eqI64 | .unreachable => true
  | _ => false

private theorem isSliceAtomic_emitted {inst : Wasm.Instruction} (h : isSliceAtomic inst = true) :
    IsEmittedAtomicInstruction inst := by
  unfold isSliceAtomic at h
  split at h <;> first | trivial | cases h

/-- Shared total deterministic stepper specialized to this control's host
state, terminal result, accepted atomic instructions, and trap classifier. -/
def sliceTargetStep (mod : Wasm.Module) (env : Wasm.HostEnv SliceHostState)
    (stepIdx : Nat) (st : StructuredWasmState SliceHostState) :
    Sum SliceTargetBehavior (StructuredWasmState SliceHostState) :=
  FirTalos.GenericTargetMachine.targetStep isSliceAtomic
    (fun store => store.host.trace)
    (fun store w => .terminates store.host.trace store.host.world
      (store.host.mem, word32OfUInt32 w))
    classifyTrap mod env stepIdx st

/-- Soundness: every non-terminal transition of `sliceTargetStep` is a genuine
Talos `StructuredWasmStep`. -/
theorem sliceTargetStep_sound
    {mod : Wasm.Module} {env : Wasm.HostEnv SliceHostState} {stepIdx : Nat}
    {st next : StructuredWasmState SliceHostState}
    (hStep : sliceTargetStep mod env stepIdx st = .inr next) :
    StructuredWasmStep mod env st next :=
  FirTalos.GenericTargetMachine.targetStep_sound isSliceAtomic_emitted hStep

/-- Every non-terminal step of `sliceTargetStep` on `sliceExpectedWasm` and
`sliceHostEnv tgtOracle` either preserves `(trace, world)` or appends one
event `ev` with `world = ev.worldAfter`. -/
def TargetRecords (before after : SliceHostState) : Prop :=
  (after.trace = before.trace ∧ after.world = before.world) ∨
    ∃ ev, after.trace = before.trace.push ev ∧ after.world = ev.worldAfter

private theorem execOne_sliceAtomic_preserves_host
    {mod : Wasm.Module} {env : Wasm.HostEnv SliceHostState}
    {st nextStore : Wasm.Store SliceHostState} {locals nextLocals : Wasm.Locals}
    {inst : Wasm.Instruction}
    (hAt : isSliceAtomic inst = true)
    (hExec : Wasm.execOne 1 mod st locals inst env = .Fallthrough nextStore nextLocals) :
    nextStore.host = st.host := by
  unfold isSliceAtomic at hAt
  split at hAt
  · -- localGet
    rename_i idx
    unfold Wasm.execOne at hExec
    cases h : locals.get idx <;> rw [h] at hExec <;> cases hExec; rfl
  · -- localSet
    rename_i idx
    unfold Wasm.execOne at hExec
    cases hv : locals.values with
    | nil => rw [hv] at hExec; cases hExec
    | cons v vs =>
        rw [hv] at hExec
        dsimp only at hExec
        cases hs : locals.set? idx v <;> rw [hs] at hExec <;> cases hExec; rfl
  · -- const
    unfold Wasm.execOne at hExec; cases hExec; rfl
  · -- constI64
    unfold Wasm.execOne at hExec; cases hExec; rfl
  · -- eq
    unfold Wasm.execOne at hExec
    cases hv : locals.values with
    | nil => rw [hv] at hExec; cases hExec
    | cons v1 rest1 =>
        rw [hv] at hExec
        cases v1 <;> try cases hExec
        cases rest1 with
        | nil => cases hExec
        | cons v2 rest2 =>
            cases v2 <;> cases hExec
            rfl
  · -- eqI64
    unfold Wasm.execOne at hExec
    cases hv : locals.values with
    | nil => rw [hv] at hExec; cases hExec
    | cons v1 rest1 =>
        rw [hv] at hExec
        cases v1 <;> try cases hExec
        cases rest1 with
        | nil => cases hExec
        | cons v2 rest2 =>
            cases v2 <;> cases hExec
            rfl
  · -- unreachable
    unfold Wasm.execOne at hExec; cases hExec
  · cases hAt

theorem sliceTargetStep_records
    {tgtOracle : SliceTargetOracle} {stepIdx : Nat}
    {st next : StructuredWasmState SliceHostState}
    (hStep : sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) stepIdx st = .inr next) :
    TargetRecords st.store.host next.store.host := by
  refine FirTalos.GenericTargetMachine.targetStep_store_rel
    (P := fun s₁ s₂ => TargetRecords s₁.host s₂.host)
    (fun _ => .inl ⟨rfl, rfl⟩) ?_ ?_ hStep
  · intro id imp locals nextStore nextLocals hImp hExec
    unfold Wasm.execOne at hExec
    cases hRun : Wasm.run 0 sliceExpectedWasm id st.store locals.values (sliceHostEnv tgtOracle) <;>
      rw [hRun] at hExec <;> try cases hExec
    have hLt : id < 6 := by
      have := (List.getElem?_eq_some_iff.mp hImp).1
      simpa [sliceExpectedWasm] using this
    have hCases : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
    · unfold Wasm.run at hRun
      rw [sliceExpectedWasm_imp0, sliceHostEnv_func0] at hRun
      dsimp only [sliceHostFunc0, List.length] at hRun
      cases hArgs : (locals.values.take 1).reverse with
      | nil => rw [hArgs] at hRun; cases hRun
      | cons a as =>
          rw [hArgs] at hRun
          cases a <;> cases as <;> try cases hRun
          rename_i w
          dsimp only at hRun
          cases hOp : incrementReference st.store.host.mem (word32OfUInt32 w) 1 true <;>
            rw [hOp] at hRun <;> cases hRun
          exact .inl ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [sliceExpectedWasm_imp1, sliceHostEnv_func1] at hRun
      dsimp only [sliceHostFunc1, List.length] at hRun
      cases hArgs : (locals.values.take 1).reverse with
      | nil => rw [hArgs] at hRun; cases hRun
      | cons a as =>
          rw [hArgs] at hRun
          cases a <;> cases as <;> try cases hRun
          rename_i w
          dsimp only at hRun
          cases hOp : decrementReferenceOnce st.store.host.mem (word32OfUInt32 w) true <;>
            rw [hOp] at hRun <;> cases hRun
          exact .inl ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [sliceExpectedWasm_imp2, sliceHostEnv_func2] at hRun
      dsimp only [sliceHostFunc2, List.length] at hRun
      cases hArgs : (locals.values.take 1).reverse with
      | nil => rw [hArgs] at hRun; cases hRun
      | cons a as =>
          rw [hArgs] at hRun
          cases a <;> cases as <;> try cases hRun
          rename_i w
          dsimp only at hRun
          cases hOp : allocateConstructor st.store.host.mem sliceWrapCtorInfo #[word32OfUInt32 w] with
          | ok res =>
              rw [hOp] at hRun; cases hRun
              exact .inl ⟨rfl, rfl⟩
          | error err =>
              rw [hOp] at hRun
              cases err with
              | target tf => cases tf <;> cases hRun
              | _ => cases hRun
    · unfold Wasm.run at hRun
      rw [sliceExpectedWasm_imp3, sliceHostEnv_func3] at hRun
      dsimp only [sliceHostFunc3, List.length] at hRun
      cases hArgs : (locals.values.take 1).reverse with
      | nil => rw [hArgs] at hRun; cases hRun
      | cons a as =>
          rw [hArgs] at hRun
          cases a <;> cases as <;> try cases hRun
          rename_i w
          dsimp only at hRun
          cases hOp : readTag st.store.host.mem (word32OfUInt32 w) <;>
            rw [hOp] at hRun <;> cases hRun
          exact .inl ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [sliceExpectedWasm_imp4, sliceHostEnv_func4] at hRun
      dsimp only [sliceHostFunc4, List.length] at hRun
      cases hArgs : (locals.values.take 1).reverse with
      | nil => rw [hArgs] at hRun; cases hRun
      | cons a as =>
          rw [hArgs] at hRun
          cases a <;> cases as <;> try cases hRun
          rename_i w
          dsimp only at hRun
          cases hOp : readObjectField st.store.host.mem (word32OfUInt32 w) 0 <;>
            rw [hOp] at hRun <;> cases hRun
          exact .inl ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [sliceExpectedWasm_imp5, sliceHostEnv_func5] at hRun
      dsimp only [sliceHostFunc5, List.length] at hRun
      cases hArgs : (locals.values.take 1).reverse with
      | nil => rw [hArgs] at hRun; cases hRun
      | cons a as =>
          rw [hArgs] at hRun
          cases a <;> cases as <;> try cases hRun
          rename_i w
          dsimp only at hRun
          cases hOp : tgtOracle (word32OfUInt32 w) st.store.host.mem st.store.host.world <;>
            rw [hOp] at hRun <;> cases hRun
          exact .inr ⟨_, rfl, rfl⟩
  · intro inst locals nextStore nextLocals hAt hExec
    have hHost := execOne_sliceAtomic_preserves_host hAt hExec
    exact .inl ⟨by rw [hHost], by rw [hHost]⟩

/-- Shared executable step family for a concrete artifact and target oracle. -/
def sliceTargetMachineStep (mod : Wasm.Module) (tgtOracle : SliceTargetOracle)
    (n : Nat) (st : StructuredWasmState SliceHostState) :=
  sliceTargetStep mod (sliceHostEnv tgtOracle) n st

/-- Completeness for the slice client is inherited from the generic
list-terminal target machine theorem specialized to its i32 ABI. -/
private theorem sliceTargetMachine_complete (mod : Wasm.Module) (tgtOracle : SliceTargetOracle) :
    FirTalos.GenericTargetMachine.Complete isSliceAtomic
      (fun store => store.host.trace)
      (fun store w => .terminates store.host.trace store.host.world
        (store.host.mem, word32OfUInt32 w))
      classifyTrap mod (sliceHostEnv tgtOracle) :=
  FirTalos.GenericTargetMachine.complete isSliceAtomic
    (fun store => store.host.trace)
    (fun store w => .terminates store.host.trace store.host.world
      (store.host.mem, word32OfUInt32 w))
    classifyTrap

/-- Indexed finite prefix supplied by the generic target machine. -/
def targetAtTime (tgtOracle : SliceTargetOracle)
    (st : StructuredWasmState SliceHostState) :=
  FirTalos.GenericTargetMachine.atTime
    (sliceTargetMachineStep sliceExpectedWasm tgtOracle) st

@[simp] theorem targetAtTime_zero (tgtOracle : SliceTargetOracle)
    (st : StructuredWasmState SliceHostState) :
    targetAtTime tgtOracle st 0 = .inr st := by
  simp [targetAtTime]

@[simp] theorem targetAtTime_succ_eq (tgtOracle : SliceTargetOracle)
    (st : StructuredWasmState SliceHostState) (n : Nat) :
    targetAtTime tgtOracle st (n + 1) =
      match targetAtTime tgtOracle st n with
      | .inl b => .inl b
      | .inr s => sliceTargetMachineStep sliceExpectedWasm tgtOracle n s := by
  cases h : FirTalos.GenericTargetMachine.atTime
      (sliceTargetMachineStep sliceExpectedWasm tgtOracle) st n with
  | inl b => simp [targetAtTime, FirTalos.GenericTargetMachine.atTime_succ, h]
  | inr s => simp [targetAtTime, FirTalos.GenericTargetMachine.atTime_succ, h]

/-- Every live configuration reached at step `n` has a genuine `FinitePath` of
length `n` in Talos's `StructuredWasmStep`. -/
theorem targetAtTime_to_finitePath
    {tgtOracle : SliceTargetOracle}
    {st st' : StructuredWasmState SliceHostState} {n : Nat}
    (hAt : targetAtTime tgtOracle st n = .inr st') :
    FinitePath (StructuredWasmStep sliceExpectedWasm (sliceHostEnv tgtOracle)) n st st' := by
  induction n generalizing st' with
  | zero =>
      rw [targetAtTime_zero] at hAt
      cases hAt
      exact .refl st
  | succ n ih =>
      rw [targetAtTime_succ_eq] at hAt
      cases hPrev : targetAtTime tgtOracle st n with
      | inl _ => rw [hPrev] at hAt; cases hAt
      | inr mid =>
          rw [hPrev] at hAt
          have hPath := ih hPrev
          have hStep := sliceTargetStep_sound hAt
          exact hPath.trans (.single hStep)

/-- Infinite paths use the generic deterministic Talos path relation. -/
abbrev TargetPath (tgtOracle : SliceTargetOracle)
    (st : StructuredWasmState SliceHostState)
    (states : Nat → StructuredWasmState SliceHostState) : Prop :=
  FirTalos.GenericTargetMachine.Path
    (sliceTargetMachineStep sliceExpectedWasm tgtOracle) st states

abbrev TargetEmits (states : Nat → StructuredWasmState SliceHostState)
    (events : Nat → Spec.Event .bits32) : Prop :=
  FirTalos.GenericTargetMachine.PathEmits
    (fun s => s.store.host.trace) states events

abbrev TargetSettles (states : Nat → StructuredWasmState SliceHostState)
    (tr : Array (Spec.Event .bits32)) (w : Nat) : Prop :=
  FirTalos.GenericTargetMachine.PathSettles
    (fun s => s.store.host.trace) (fun s => s.store.host.world) states tr w

/-- Maximal-run behavioral semantics is the generic trace-aware run relation
specialized to this host's trace, world, and actual structured stepper. -/
abbrev TargetRuns (tgtOracle : SliceTargetOracle)
    (st : StructuredWasmState SliceHostState) : SliceTargetBehavior → Prop :=
  FirTalos.GenericTargetMachine.TraceRuns
    (sliceTargetMachineStep sliceExpectedWasm tgtOracle)
    (fun s => s.store.host.trace) (fun s => s.store.host.world) st

namespace TargetRuns

theorem finite {tgtOracle : SliceTargetOracle} {st : StructuredWasmState SliceHostState}
    {n : Nat} {b : SliceTargetBehavior}
    (h : targetAtTime tgtOracle st n = .inl b) : TargetRuns tgtOracle st b :=
  FirTalos.GenericTargetMachine.TraceRuns.finite h

theorem silent {tgtOracle : SliceTargetOracle} {st : StructuredWasmState SliceHostState}
    {states : Nat → StructuredWasmState SliceHostState} {tr : Array (Spec.Event .bits32)} {w}
    (p : TargetPath tgtOracle st states) (h : TargetSettles states tr w) :
    TargetRuns tgtOracle st (.silentDiverges tr w) :=
  FirTalos.GenericTargetMachine.TraceRuns.silent p h

theorem reactive {tgtOracle : SliceTargetOracle} {st : StructuredWasmState SliceHostState}
    {states : Nat → StructuredWasmState SliceHostState} {events : Nat → Spec.Event .bits32}
    (p : TargetPath tgtOracle st states) (h : TargetEmits states events) :
    TargetRuns tgtOracle st (.reacts events) :=
  FirTalos.GenericTargetMachine.TraceRuns.reactive p h

end TargetRuns

theorem TargetPath.atTime_eq {tgtOracle st states}
    (p : TargetPath tgtOracle st states) (n : Nat) :
    targetAtTime tgtOracle st n = .inr (states n) := by
  simpa [targetAtTime] using FirTalos.GenericTargetMachine.Path.atTime_eq p n

private theorem sliceTraceStepLaw (tgtOracle : SliceTargetOracle) :
    FirTalos.GenericTargetMachine.TraceStepLaw
      (sliceTargetMachineStep sliceExpectedWasm tgtOracle)
      (fun s => s.store.host.trace) (fun s => s.store.host.world) := by
  intro n s t h
  change sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n s = .inr t at h
  rcases sliceTargetStep_records h with ⟨traceEq, worldEq⟩ | ⟨event, tracePush, _⟩
  · refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [traceEq]
      exact Nat.le_refl _
    · intro i hi
      dsimp only
      rw [traceEq]
    · intro _
      exact ⟨traceEq, worldEq⟩
  · have grows : s.store.host.trace.size < t.store.host.trace.size := by
      rw [tracePush, Array.size_push]
      omega
    refine ⟨Nat.le_of_lt grows, ?_, ?_⟩
    · intro i hi
      dsimp only
      rw [tracePush]
      simp [Array.getElem?_push, Nat.ne_of_lt hi]
    · intro equal
      dsimp only at equal ⊢
      rw [tracePush, Array.size_push] at equal
      omega

theorem TargetPath.extendsTrace {tgtOracle st states}
    (p : TargetPath tgtOracle st states) {n k : Nat} (le : n ≤ k) :
    let x := (states n).store.host
    let y := (states k).store.host
    x.trace.size ≤ y.trace.size ∧
    (∀ i, i < x.trace.size → y.trace[i]? = x.trace[i]?) ∧
    (x.trace.size = y.trace.size → y.trace = x.trace ∧ y.world = x.world) := by
  simpa only using FirTalos.GenericTargetMachine.Path.extendsTrace p
    (fun s => s.store.host.trace) (fun s => s.store.host.world)
    (sliceTraceStepLaw tgtOracle) le

theorem TargetPath.outcome {tgtOracle st states}
    (p : TargetPath tgtOracle st states) :
    ∃ b, TargetRuns tgtOracle st b := by
  obtain ⟨b, outcome⟩ := FirTalos.GenericTargetMachine.traceOutcome_total p
    (fun s => s.store.host.trace) (fun s => s.store.host.world)
    (sliceTraceStepLaw tgtOracle)
  exact ⟨b, FirTalos.GenericTargetMachine.RunsWithOutcome.infinite p outcome⟩

theorem targetRuns_total (tgtOracle : SliceTargetOracle)
    (st : StructuredWasmState SliceHostState) :
    ∃ b, TargetRuns tgtOracle st b :=
  FirTalos.GenericTargetMachine.TraceRuns.total st (sliceTraceStepLaw tgtOracle)

private theorem targetStopped {tgtOracle st n k b}
    (e : targetAtTime tgtOracle st n = .inl b) (le : n ≤ k) :
    targetAtTime tgtOracle st k = .inl b := by
  induction le with
  | refl => exact e
  | step _ ih => rw [targetAtTime_succ_eq, ih]

theorem TargetRuns.unique {tgtOracle st b c}
    (x : TargetRuns tgtOracle st b) (y : TargetRuns tgtOracle st c) : b = c := by
  exact FirTalos.GenericTargetMachine.TraceRuns.unique (sliceTraceStepLaw tgtOracle) x y

/-! ## Section 4: Source/Target Contract Definitions -/

/-- Canonical Talos entry state for `sliceEntry` (function index 6 = `funcs[0]`).
Wasm calling convention pushes parameters in order so stack top is `argWord`
above `mode`; `functionEntry` reverses `args.take 2` into locals `[mode, argWord]`. -/
def sliceTargetStart (init : SliceTargetInit) : StructuredWasmState SliceHostState :=
  StructuredWasmState.functionEntry
    sliceExpectedWasm.funcs[0]!
    (sliceInitialStore init.mem init.world)
    [.i32 (UInt32.ofNat init.argWord.value), .i32 (UInt32.ofNat init.mode.toNat)]

/-- Indexed finite prefix of deterministic Talos execution on an arbitrary
compiled module, supplied by the generic target machine. -/
def targetAtTimeFor (mod : Wasm.Module) (tgtOracle : SliceTargetOracle)
    (st : StructuredWasmState SliceHostState) :=
  FirTalos.GenericTargetMachine.atTime
    (sliceTargetMachineStep mod tgtOracle) st

/-- Infinite paths on arbitrary modules use the generic Talos path relation. -/
abbrev TargetPathFor (mod : Wasm.Module) (tgtOracle : SliceTargetOracle)
    (st : StructuredWasmState SliceHostState)
    (states : Nat → StructuredWasmState SliceHostState) : Prop :=
  FirTalos.GenericTargetMachine.Path (sliceTargetMachineStep mod tgtOracle) st states

/-- Maximal-run behavioral semantics on an arbitrary compiled module `mod`. -/
abbrev TargetRunsFor (mod : Wasm.Module) (tgtOracle : SliceTargetOracle)
    (st : StructuredWasmState SliceHostState) : SliceTargetBehavior → Prop :=
  FirTalos.GenericTargetMachine.TraceRuns
    (sliceTargetMachineStep mod tgtOracle)
    (fun s => s.store.host.trace) (fun s => s.store.host.world) st

/-- Resolve export index `exp` in `mod` and construct the canonical Talos
entry state for `init`. Returns `none` if `exp` is an import or out of range. -/
def sliceTargetStartFor (mod : Wasm.Module) (exp : Nat)
    (init : SliceTargetInit) : Option (StructuredWasmState SliceHostState) :=
  if exp < mod.imports.length then none
  else
    (mod.funcs[exp - mod.imports.length]?).map fun fn =>
      StructuredWasmState.functionEntry fn
        (sliceInitialStore init.mem init.world)
        [.i32 (UInt32.ofNat init.argWord.value), .i32 (UInt32.ofNat init.mode.toNat)]

/-- Target behavioral relation for `sliceEntry`, bound syntactically to the
compiled artifact `art` and export index `exp`: executes `art.wasmModule`
starting at its exported function `exp`. -/
def SliceTargetBehaves (tgtOracle : SliceTargetOracle)
    (art : AdaptedModule) (exp : Nat)
    (init : SliceTargetInit) (b : SliceTargetBehavior) : Prop :=
  match sliceTargetStartFor art.wasmModule exp init with
  | none => b = .goesWrong #[]
  | some st => TargetRunsFor art.wasmModule tgtOracle st b

private theorem targetRunsFor_expected_iff (tgtOracle : SliceTargetOracle)
    (st : StructuredWasmState SliceHostState) (b : SliceTargetBehavior) :
    TargetRunsFor sliceExpectedWasm tgtOracle st b ↔ TargetRuns tgtOracle st b := by
  rfl

theorem sliceTargetBehaves_compiled (tgtOracle : SliceTargetOracle)
    (init : SliceTargetInit) (b : SliceTargetBehavior) :
    SliceTargetBehaves tgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init b ↔
      TargetRuns tgtOracle (sliceTargetStart init) b := by
  unfold SliceTargetBehaves sliceTargetStartFor
  change (match (if (6 : Nat) < sliceAdaptedModule.wasmModule.imports.length then none
    else (sliceAdaptedModule.wasmModule.funcs[6 - sliceAdaptedModule.wasmModule.imports.length]?).map
      fun fn => StructuredWasmState.functionEntry fn (sliceInitialStore init.mem init.world)
        [.i32 (UInt32.ofNat init.argWord.value), .i32 (UInt32.ofNat init.mode.toNat)]) with
    | none => b = .goesWrong #[]
    | some st => TargetRunsFor sliceAdaptedModule.wasmModule tgtOracle st b) ↔ _
  rw [sliceAdaptedModule_wasm_eq]
  simpa [sliceExpectedWasm, sliceTargetStart] using
    targetRunsFor_expected_iff tgtOracle (sliceTargetStart init) b

/-- Source behavioral relation (`Fir.LeanIR.Spec.Executes` at `arch = .bits32`,
`stickyRcPolicy .bits32`). -/
def SliceSourceBehaves (srcOracle : Spec.ExternalOracle .bits32)
    (input : SliceSourceInput) (b : Spec.Outcome .bits32) : Prop :=
  Spec.Executes sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
    sliceEntryName #[.scalar (.uint8 input.mode), input.arg] input.rt b

/-- Legal `bits32` inputs to `sliceEntry`: empty initial trace & globals, a
tagged `bits32` `Nat` payload `< 2^31`, and a valid constructor heap realizable
in Pure Wasm32 `MemoryState`. All `mode : UInt8` values (`0`, `1`, `2`, and
`≥ 3` for `goesWrong`) are admitted. -/
def SliceLegalInput (abi : wasm32TalosBackend.EntryAbi) (input : SliceSourceInput) : Prop :=
  abi = ([.i32, .i32], [.i32]) ∧
  input.rt.trace = #[] ∧
  input.rt.globals = [] ∧
  (∃ p bound, input.arg = .object (.tagged p bound)) ∧
  (∃ mem addrMap, SpecHeapRel input.rt.heap mem addrMap)

/-- Start-state relation between source `SliceSourceInput` and target `SliceTargetInit`. -/
def SliceRelatedStart
    (_art : CompiledArtifact wasm32TalosBackend sliceProgram #[sliceEntryName] sliceEntryName)
    (input : SliceSourceInput) (init : SliceTargetInit) : Prop :=
  init.mode = input.mode ∧
  init.world = input.rt.world ∧
  ∃ addrMap, SpecHeapRel input.rt.heap init.mem addrMap ∧
    SpecObjectRel addrMap init.argWord input.arg

/-- Result relation connecting concrete `(MemoryState × Word32)` return values
to `Spec.ObservableValue .bits32` via `SpecHeapRel` and `SpecObjectRel`. -/
def SliceResultRel (tRes : MemoryState × Word32) (sRes : Spec.ObservableValue .bits32) : Prop :=
  ∃ h addrMap v,
    SpecHeapRel h tRes.1 addrMap ∧
    SpecObjectRel addrMap tRes.2 v ∧
    Spec.observe h v = .ok sRes

/-- Genuine run-indexed `ValidCut` for `.heapMemory` exhaustion: asserts an
actual `FinitePath` of exact length `ev.stepIndex` in Talos's
`StructuredWasmStep` from `sliceTargetStart init` to a reached Talos state `st`
whose next instruction is the constructor-allocation import (`.call 2`) and where
`SpecAllocExhaustedCut` holds for that import's constructor and its operand on the
stack. No other constructor or program point can justify exhaustion. -/
def SliceValidCut (tgtOracle : SliceTargetOracle) (init : SliceTargetInit)
    (tTrace : Array (Spec.Event .bits32)) (tWorld : Nat) (ev : ExhaustionWitness) : Prop :=
  ∃ (st : StructuredWasmState SliceHostState) (locals : Wasm.Locals)
      (rest : Wasm.Program) (field : Word32) (values : List Wasm.Value),
    FinitePath (StructuredWasmStep sliceExpectedWasm (sliceHostEnv tgtOracle))
      ev.stepIndex (sliceTargetStart init) st ∧
    st.control = .running locals (.call 2 :: rest) ∧
    locals.values = .i32 (UInt32.ofNat field.value) :: values ∧
    SpecAllocExhaustedCut st.store.host.mem sliceWrapCtorInfo #[field]
      st.store.host.trace st.store.host.world ev.stepIndex tTrace tWorld ev

/-- Non-vacuous cut soundness: every `SliceValidCut` necessarily requests the
exact 40-byte `SliceBox.wrap` allocation and occurs in a reached state with
fewer than 40 bytes of remaining 32-bit address space. -/
theorem sliceValidCut_sound
    {tgtOracle : SliceTargetOracle} {init : SliceTargetInit}
    {tTrace : Array (Spec.Event .bits32)} {tWorld : Nat} {ev : ExhaustionWitness}
    (hCut : SliceValidCut tgtOracle init tTrace tWorld ev) :
    ev.requested = 40 ∧ ev.available < 40 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hReq, _, _⟩ := hCut
  rw [sliceWrapCtorInfo_allocBytes] at hReq
  exact ⟨hReq, hReq ▸ ev.exceeded⟩

/-- Convert the slice allocation witness to the shared generic cut. Its failed
host call is derived from the actual `allocateConstructor` error stored in the
`SpecAllocExhaustedCut`. -/
private theorem sliceValidCut_to_generic
    {tgtOracle : SliceTargetOracle} {init : SliceTargetInit}
    {tTrace : Array (Spec.Event .bits32)} {tWorld : Nat} {ev : ExhaustionWitness}
    (hCut : SliceValidCut tgtOracle init tTrace tWorld ev) :
    ∃ cut : FirTalos.GenericTargetMachine.ValidCut classifyTrap
        sliceExpectedWasm (sliceHostEnv tgtOracle) (sliceTargetStart init) ev.stepIndex,
      classifyTrap ev.stepIndex cut.trapStore =
        .exhausted tTrace tWorld { ev with operation := "allocateConstructor" } := by
  obtain ⟨st, locals, rest, field, values, path, control, valuesEq, allocCut⟩ := hCut
  obtain ⟨traceEq, worldEq, kindEq, indexEq, requestedEq, availableEq, alloc⟩ := allocCut
  obtain ⟨requestedEnd, failedAlloc⟩ := alloc
  let trapStore : Wasm.Store SliceHostState :=
    { st.store with host := { st.store.host with
        lastTrap? := some (.heapExhausted sliceWrapCtorInfo #[field] requestedEnd) } }
  have execTrap : Wasm.execOne 1 sliceExpectedWasm st.store locals (.call 2)
      (sliceHostEnv tgtOracle) = .Trap trapStore "heap exhausted" := by
    unfold Wasm.execOne Wasm.run
    rw [sliceExpectedWasm_imp2, sliceHostEnv_func2, valuesEq]
    simp [sliceHostFunc2, failedAlloc, trapStore]
  have availableLt : wordModulus - st.store.host.mem.heapCursor <
      (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes := by
    simpa [availableEq, requestedEq] using ev.exceeded
  let cut : FirTalos.GenericTargetMachine.ValidCut classifyTrap
      sliceExpectedWasm (sliceHostEnv tgtOracle) (sliceTargetStart init) ev.stepIndex :=
    { state := st
      locals := locals
      rest := rest
      id := 2
      imp := { module := "fir", name := "alloc_ctor_2", params := [.i32], results := [.i32] }
      trapStore := trapStore
      message := "heap exhausted"
      path := path
      control := control
      imported := sliceExpectedWasm_imp2
      failed := execTrap }
  refine ⟨cut, ?_⟩
  change classifyTrap ev.stepIndex trapStore =
    .exhausted tTrace tWorld { ev with operation := "allocateConstructor" }
  cases ev with
  | mk kind operation index requested available exceeded =>
      simp [classifyTrap, trapStore, availableLt, failedAlloc, traceEq, worldEq]
      exact ⟨kindEq.symm, requestedEq.symm, availableEq.symm⟩

/-- Headroom sufficiency predicate for `NoExhaustionWithinHeadroom`: remaining
32-bit address space covers the 40-byte `SliceBox.wrap` constructor allocation. -/
def SliceFitsHeadroom (_input : SliceSourceInput) (init : SliceTargetInit) : Prop :=
  init.mem.heapCursor + (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes ≤ wordModulus

/-- Exact `Spec.Request` built by `Spec.invoke` when calling `slicePulse` with `v`. -/
def slicePulseRequest (v : Spec.Value .bits32) : Spec.Request .bits32 :=
  let d := sliceProgram.decls[5]!
  let attr := match d.value with | .extern a => a | _ => { entries := [] }
  { name := slicePulseName
    params := d.params
    result := .tobject
    args := #[v]
    publicIO := true
    attr := attr
    resultMode := .owned }

/-- CakeML-style deterministic oracle relation between a source `Spec.ExternalOracle`
and a target `SliceTargetOracle` on all `SpecHeapRel`-related states and tagged
`Nat` arguments. -/
def SliceOracleRel (srcOracle : Spec.ExternalOracle .bits32) (tgtOracle : SliceTargetOracle) : Prop :=
  ∀ (h : Spec.Heap .bits32) (mem : MemoryState) (addrMap : AddrMap)
    (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload) (world : Nat),
    SpecHeapRel h mem addrMap →
    let argVal : Spec.Value .bits32 := .object (.tagged p bound)
    let argWord : Word32 := Word32.encodeImmediate p bound
    let req := slicePulseRequest argVal
    match srcOracle req h world with
    | .refuse reason =>
        tgtOracle argWord mem world = .refuse reason
    | .panic msg =>
        tgtOracle argWord mem world = .panic msg
    | .ok resVal h' w' report =>
        ∃ p' bound' mem' addrMap',
          resVal = .object (.tagged p' bound') ∧
          h.size ≤ h'.size ∧
          SpecHeapRel h' mem' addrMap' ∧
          tgtOracle argWord mem world =
            .ok (Word32.encodeImmediate p' bound') mem'
              ⟨slicePulseName, #[.tagged p], .tagged p', w', report⟩

/-! ## Section 5: Source and Target Operational Simulation (All 4 Dispatch Cases) -/

section Simulation

private theorem sliceProgram_find_entry :
    sliceProgram.findDecl? sliceEntryName = some sliceProgram.decls[0]! := rfl
private theorem sliceProgram_find_wrap :
    sliceProgram.findDecl? sliceWrapBoxName = some sliceProgram.decls[1]! := rfl
private theorem sliceProgram_find_unwrap :
    sliceProgram.findDecl? sliceUnwrapBoxName = some sliceProgram.decls[2]! := rfl
private theorem sliceProgram_find_spin :
    sliceProgram.findDecl? sliceSpinSilentName = some sliceProgram.decls[3]! := rfl
private theorem sliceProgram_find_pulseLoop :
    sliceProgram.findDecl? slicePulseLoopName = some sliceProgram.decls[4]! := rfl
private theorem sliceProgram_find_pulse :
    sliceProgram.findDecl? slicePulseName = some sliceProgram.decls[5]! := rfl

private theorem sliceSpec_isPublic_pulse (args : Array (Spec.ObservableValue .bits32))
    (res : Spec.ObservableValue .bits32) (w : Nat) (rep : Option String) :
    Spec.isPublic sliceSpecModule ⟨slicePulseName, args, res, w, rep⟩ = true := by
  simp only [Spec.isPublic, sliceSpecModule, Spec.Module.ofProgram, sliceProgram_find_pulse]
  cases rep with
  | some _ => rfl
  | none => decide +kernel

private theorem sliceSpec_publicTrace_allPulse (tr : Array (Spec.Event .bits32))
    (hAll : ∀ i (hi : i < tr.size), tr[i].name = slicePulseName) :
    Spec.publicTrace sliceSpecModule tr = tr := by
  unfold Spec.publicTrace
  rw [Array.filter_eq_self]
  intro e he
  obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp he
  have hName : e.name = slicePulseName := heq ▸ hAll i hi
  cases e with
  | mk n a r w rep =>
      dsimp only at hName
      subst hName
      exact sliceSpec_isPublic_pulse a r w rep

private theorem sliceSpec_publicIndex_allPublic
    (f : Nat → Spec.Event .bits32)
    (hAll : ∀ i, Spec.isPublic sliceSpecModule (f i) = true)
    (inf : Spec.InfinitelyPublic sliceSpecModule f) :
    ∀ n, Spec.publicIndex inf n = n := by
  have hNext : ∀ k, Spec.nextPublic inf k = k := by
    intro k
    have hSpec := Spec.nextPublic_spec inf k
    have hLe : Spec.nextPublic inf k ≤ k := hSpec.2 k ⟨Nat.le_refl k, hAll k⟩
    have hGe : k ≤ Spec.nextPublic inf k := hSpec.1.1
    omega
  intro n
  induction n with
  | zero => simp [Spec.publicIndex, hNext]
  | succ n ih => simp [Spec.publicIndex, ih, hNext]

private theorem sliceSpec_publicBehavior_reacts_allPulse
    (w : Nat) (f : Nat → Spec.Event .bits32)
    (hAll : ∀ i, (f i).name = slicePulseName) :
    Spec.publicBehavior (R := Spec.ObservableValue .bits32) (X := Empty)
      sliceSpecModule w (.reacts f) = .reacts f := by
  have hPub : ∀ i, Spec.isPublic sliceSpecModule (f i) = true := by
    intro i
    have hn := hAll i
    cases hfi : f i with
    | mk n a r w' rep =>
        rw [hfi] at hn; dsimp only at hn; subst hn
        exact sliceSpec_isPublic_pulse a r w' rep
  have hInf : Spec.InfinitelyPublic sliceSpecModule f := fun n => ⟨n, Nat.le_refl n, hPub n⟩
  rw [Spec.publicBehavior_reacts w hInf]
  congr 1
  funext n
  rw [sliceSpec_publicIndex_allPublic f hPub hInf n]

private def sliceEntryCode : Spec.Code :=
  match sliceProgram.decls[0]!.value with | .code c => c | _ => .unreach default

private def sliceWrapCode : Spec.Code :=
  match sliceProgram.decls[1]!.value with | .code c => c | _ => .unreach default

private def sliceUnwrapCode : Spec.Code :=
  match sliceProgram.decls[2]!.value with | .code c => c | _ => .unreach default

private def sliceSpinCode : Spec.Code :=
  match sliceProgram.decls[3]!.value with | .code c => c | _ => .unreach default

private def slicePulseLoopCode : Spec.Code :=
  match sliceProgram.decls[4]!.value with | .code c => c | _ => .unreach default

private theorem specStep_init_to_call (srcOracle : Spec.ExternalOracle .bits32)
    (mode : UInt8) (v : Spec.Value .bits32) (rt : Spec.Runtime .bits32) :
    Spec.step sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
      (Spec.start sliceSpecModule sliceEntryName #[.scalar (.uint8 mode), v] rt) =
    .inr { control := .call sliceEntryName #[.scalar (.uint8 mode), v], frames := [], rt := rt } := by
  rfl

private theorem specStep_invoke_entry (srcOracle : Spec.ExternalOracle .bits32)
    (mode : UInt8) (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload)
    (rt : Spec.Runtime .bits32) :
    Spec.step sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
      { control := .call sliceEntryName #[.scalar (.uint8 mode), .object (.tagged p bound)],
        frames := [], rt := rt } =
    .inr { control := .code
             { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .scalar (.uint8 mode))]
               joins := []
               result := some .tobject }
             sliceEntryCode
           frames := []
           rt := rt } := by
  rfl

/-- Extract the 3 case arms of `sliceEntryCode`. -/
private def sliceEntryArm0 : Spec.Code :=
  match sliceEntryCode with
  | .cases cs => match cs.alts[0]? with | some a => a.getCode | none => .unreach default
  | _ => .unreach default

private def sliceEntryArm1 : Spec.Code :=
  match sliceEntryCode with
  | .cases cs => match cs.alts[1]? with | some a => a.getCode | none => .unreach default
  | _ => .unreach default

private def sliceEntryArm2 : Spec.Code :=
  match sliceEntryCode with
  | .cases cs => match cs.alts[2]? with | some a => a.getCode | none => .unreach default
  | _ => .unreach default

private theorem specStep_entry_cases (srcOracle : Spec.ExternalOracle .bits32)
    (mode : UInt8) (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload)
    (rt : Spec.Runtime .bits32) :
    let sc : Spec.Scope .bits32 :=
      { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .scalar (.uint8 mode))]
        joins := [], result := some .tobject }
    Spec.step sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
      { control := .code sc sliceEntryCode, frames := [], rt := rt } =
    if mode = 0 then
      .inr { control := .code sc sliceEntryArm0, frames := [], rt := rt }
    else if mode = 1 then
      .inr { control := .code sc sliceEntryArm1, frames := [], rt := rt }
    else if mode = 2 then
      .inr { control := .code sc sliceEntryArm2, frames := [], rt := rt }
    else
      .inl (.goesWrong rt.trace) := by
  dsimp only
  by_cases h0 : mode = 0
  · subst h0; rfl
  · by_cases h1 : mode = 1
    · subst h1; rfl
    · by_cases h2 : mode = 2
      · subst h2; rfl
      · simp only [h0, h1, h2, ↓reduceIte]
        let csEntry : LCNF.Cases .impure := match sliceEntryCode with | .cases cs => cs | _ => default
        let scM : Spec.Scope .bits32 :=
          { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .scalar (.uint8 mode))]
            joins := [], result := some .tobject }
        have hCodeEq : sliceEntryCode = .cases csEntry := rfl
        have hCasesNone : ∀ (sc : Spec.Scope .bits32) (cs : LCNF.Cases .impure),
            sc.get cs.discr = .ok (.scalar (.uint8 mode)) →
            (∀ a ∈ cs.alts, match a with | .ctorAlt i _ => i.cidx ≠ mode.toNat | .default _ => False) →
            Spec.step sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
              { control := .code sc (.cases cs), frames := [], rt := rt } =
            .inl (.goesWrong rt.trace) := by
          intro sc cs hG hNo
          dsimp only [Spec.step, Spec.advance, Spec.runCode]
          rw [hG]; dsimp only [Spec.discriminator, Bind.bind, Except.bind]
          rw [show (cs.alts.find? _) = none from by
            rw [Array.find?_eq_none]
            intro a ha
            have hA := hNo a ha
            cases a with
            | ctorAlt i _ => simpa [beq_iff_eq] using hA
            | default _ => exact False.elim hA
            | alt _ _ _ h => nomatch h]
          rfl
        rw [hCodeEq]
        refine hCasesNone scM csEntry rfl (fun a ha => ?_)
        have hMem : a ∈ csEntry.alts.toList := Array.mem_def.mp ha
        have hList : csEntry.alts.toList =
            [csEntry.alts[0]!, csEntry.alts[1]!, csEntry.alts[2]!] := rfl
        rw [hList] at hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · intro h; exact h0 (UInt8.toNat_inj.mp h.symm)
        · intro h; exact h1 (UInt8.toNat_inj.mp h.symm)
        · intro h; exact h2 (UInt8.toNat_inj.mp h.symm)

/-! #### Fast O(1) Source Helper Steps -/

private theorem array_mapM_singleton {α β ε : Type} (f : α → Except ε β) (a : α) (b : β)
    (h : f a = .ok b) : (#[a]).mapM f = .ok #[b] := by
  simp [Array.mapM_eq_mapM_toList, h, Bind.bind, Except.bind, pure, Except.pure]; rfl

private theorem array_mapM_pair {α β ε : Type} (f : α → Except ε β) (a₁ a₂ : α) (b₁ b₂ : β)
    (h₁ : f a₁ = .ok b₁) (h₂ : f a₂ = .ok b₂) : (#[a₁, a₂]).mapM f = .ok #[b₁, b₂] := by
  simp [Array.mapM_eq_mapM_toList, h₁, h₂, Bind.bind, Except.bind, pure, Except.pure]; rfl

private theorem specAtTime_succ {srcOracle : Spec.ExternalOracle .bits32}
    {st mid : Spec.State .bits32} {n : Nat}
    (hPrev : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st n = .inr mid) :
    Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st (n + 1) =
      Spec.step sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle mid := by
  rw [Spec.atTime, hPrev]

private theorem specStep_let_fap_1 (srcOracle : Spec.ExternalOracle .bits32)
    (sc : Spec.Scope .bits32) (d : LCNF.LetDecl .impure) (k : Spec.Code)
    (frames : List (Spec.Frame .bits32)) (rt : Spec.Runtime .bits32)
    (f : Name) (x : FVarId) (t : ImpureType) (v : Spec.Value .bits32)
    (hTy : ImpureType.ofExpr? d.type = some t)
    (hVal : d.value = .fap f #[.fvar x])
    (hArg : sc.arg (.fvar x) = .ok v) :
    Spec.step sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
      { control := .code sc (.let d k), frames := frames, rt := rt } =
    .inr { control := .call f #[v], frames := .bind sc d.fvarId t k :: frames, rt := rt } := by
  dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
  rw [hTy, hVal]
  dsimp only [Spec.need, Bind.bind, Except.bind, pure, Except.pure]
  rw [array_mapM_singleton _ _ _ hArg]

private theorem specStep_let_fap_2 (srcOracle : Spec.ExternalOracle .bits32)
    (sc : Spec.Scope .bits32) (d : LCNF.LetDecl .impure) (k : Spec.Code)
    (frames : List (Spec.Frame .bits32)) (rt : Spec.Runtime .bits32)
    (f : Name) (x y : FVarId) (t : ImpureType) (v1 v2 : Spec.Value .bits32)
    (hTy : ImpureType.ofExpr? d.type = some t)
    (hVal : d.value = .fap f #[.fvar x, .fvar y])
    (hArg1 : sc.arg (.fvar x) = .ok v1)
    (hArg2 : sc.arg (.fvar y) = .ok v2) :
    Spec.step sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
      { control := .code sc (.let d k), frames := frames, rt := rt } =
    .inr { control := .call f #[v1, v2], frames := .bind sc d.fvarId t k :: frames, rt := rt } := by
  dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
  rw [hTy, hVal]
  dsimp only [Spec.need, Bind.bind, Except.bind, pure, Except.pure]
  rw [array_mapM_pair _ _ _ _ _ hArg1 hArg2]

/-! ### Mode 0 (`SliceMode.normal`): Source Termination & Target Dichotomy (Return vs Heap Exhaustion) -/

/-- Exact source execution of `sliceEntry 0 (tagged p)`: terminates in 20 steps
with `#[]`, `rt.world`, and `.tagged p`. -/
theorem sliceSource_mode0 (srcOracle : Spec.ExternalOracle .bits32)
    (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload)
    (rt : Spec.Runtime .bits32) (hTrace : rt.trace = #[]) :
    Spec.Executes sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
      sliceEntryName #[.scalar (.uint8 0), .object (.tagged p bound)] rt
      (.terminates #[] rt.world (.tagged p)) := by
  let v : Spec.Value .bits32 := .object (.tagged p bound)
  let h := rt.heap
  let bCtor : Spec.Constructor .bits32 := ⟨1, #[v], #[], #[]⟩
  let h₁ := h.push { object := .ctor bCtor }
  let bVal : Spec.Value .bits32 := .object (.heap h.size)
  let h₂ := h₁.setIfInBounds h.size { object := .ctor bCtor, rc := 0, live := false }
  let st0 := Spec.start sliceSpecModule sliceEntryName #[.scalar (.uint8 0), v] rt
  have hLiveB : Spec.live h₁ h.size = .ok { object := .ctor bCtor } := by
    rw [spec_live_iff]
    exact ⟨by simp [h₁], rfl⟩
  have hDiscrB : Spec.discriminator h₁ bVal = .ok 1 := by
    unfold Spec.discriminator Spec.ctorAt
    simp [Spec.Value.loc?, Spec.need, hLiveB, Bind.bind, Except.bind, pure, Except.pure, bCtor]
  have hCtorB : Spec.ctorAt h₁ bVal = .ok bCtor := by
    rw [spec_ctorAt_iff]
    exact ⟨h.size, { object := .ctor bCtor }, rfl, by simp [h₁], rfl, rfl⟩
  have hReleaseB : Spec.release h₁ bVal true none = .ok h₂ := by
    unfold Spec.release
    have hSize : h₁.size = h.size + 1 := Array.size_push _
    rw [hSize]
    unfold Spec.releaseAt
    simp [hLiveB, Bind.bind, Except.bind, pure, Except.pure,
      Spec.ensure, Spec.HeapObject.fields, bCtor, h₂, Spec.releaseAt, v]
  have hObsV : Spec.observe h₂ v = .ok (.tagged p) := by
    simp [Spec.observe, Spec.observeAt, v]
  let scEntry0 : Spec.Scope .bits32 :=
    { env := [(uFVar 2, v), (uFVar 1, .scalar (.uint8 0))], joins := [], result := some .tobject }
  let scEntry1 : Spec.Scope .bits32 :=
    { env := [(uFVar 3, bVal), (uFVar 2, v), (uFVar 1, .scalar (.uint8 0))], joins := [], result := some .tobject }
  let scEntry2 : Spec.Scope .bits32 :=
    { env := [(uFVar 4, v), (uFVar 3, bVal), (uFVar 2, v), (uFVar 1, .scalar (.uint8 0))], joins := [], result := some .tobject }
  let scWrap0 : Spec.Scope .bits32 :=
    { env := [(uFVar 1, v)], joins := [], result := some .tobject }
  let scWrap1 : Spec.Scope .bits32 :=
    { env := [(uFVar 2, bVal), (uFVar 1, v)], joins := [], result := some .tobject }
  let scUnwrap : Spec.Scope .bits32 :=
    { env := [(uFVar 2, v), (uFVar 1, bVal)], joins := [], result := some .tobject }
  let scUnwrap1 : Spec.Scope .bits32 :=
    { env := [(uFVar 3, v), (uFVar 2, v), (uFVar 1, bVal)], joins := [], result := some .tobject }
  let dWrap : LCNF.LetDecl .impure :=
    match sliceEntryArm0 with | .inc _ _ _ _ (.let d _) => d | _ => default
  let kWrap : Spec.Code :=
    match sliceEntryArm0 with | .inc _ _ _ _ (.let _ k) => k | _ => .unreach default
  let dUnwrap : LCNF.LetDecl .impure :=
    match kWrap with | .let d _ => d | _ => default
  let entryAfterUnwrap : Spec.Code :=
    match kWrap with | .let _ k => k | _ => .unreach default
  let entryAfterDecV : Spec.Code :=
    match entryAfterUnwrap with | .dec _ _ _ _ _ k => k | _ => .unreach default
  let entryAfterDecB : Spec.Code :=
    match entryAfterDecV with | .dec _ _ _ _ _ k => k | _ => .unreach default
  let wrapRetCode : Spec.Code :=
    match sliceWrapCode with | .let _ k => k | _ => .unreach default
  let unwrapArm1 : Spec.Code :=
    match sliceUnwrapCode with
    | .cases cs => match cs.alts[1]? with | some a => a.getCode | none => .unreach default
    | _ => .unreach default
  let unwrapAfterProj : Spec.Code :=
    match unwrapArm1 with | .let _ k => k | _ => .unreach default
  let entryFrameWrap : Spec.Frame .bits32 :=
    .bind scEntry0 (uFVar 3) .tobject kWrap
  let entryFrameUnwrap : Spec.Frame .bits32 :=
    .bind scEntry1 (uFVar 4) .tobject entryAfterUnwrap
  let rt₁ : Spec.Runtime .bits32 := { rt with heap := h₁ }
  let rt₂ : Spec.Runtime .bits32 := { rt with heap := h₂ }
  -- Walk steps 0..20 cleanly!
  have hAt4 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 4 =
      .inr { control := .code scEntry0 (.let dWrap kWrap), frames := [], rt := rt } := rfl
  have hAt5 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 5 =
      .inr { control := .call sliceWrapBoxName #[v], frames := [entryFrameWrap], rt := rt } := by
    rw [specAtTime_succ hAt4]
    exact specStep_let_fap_1 srcOracle scEntry0 dWrap kWrap [] rt
      sliceWrapBoxName (uFVar 2) .tobject v rfl rfl rfl
  have hAt6 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 6 =
      .inr { control := .code scWrap0 sliceWrapCode, frames := [entryFrameWrap], rt := rt } := by
    rw [specAtTime_succ hAt5]; rfl
  have hAt7 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 7 =
      .inr { control := .code scWrap1 wrapRetCode, frames := [entryFrameWrap], rt := rt₁ } := by
    rw [specAtTime_succ hAt6]
    dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
    let dCtor : LCNF.LetDecl .impure := match sliceWrapCode with | .let d _ => d | _ => default
    have hWrapEq : sliceWrapCode = .let dCtor wrapRetCode := rfl
    rw [hWrapEq]; dsimp only
    have hTyCtor : ImpureType.ofExpr? dCtor.type = some .object := rfl
    have hValCtor : dCtor.value = .ctor sliceWrapCtorInfo #[.fvar (uFVar 1)] := rfl
    have hMap : (#[.fvar (uFVar 1)] : Array (LCNF.Arg .impure)).mapM scWrap0.arg = .ok #[v] :=
      array_mapM_singleton _ _ _ rfl
    rw [hTyCtor, hValCtor]
    dsimp only [Spec.need, Spec.ensure, sliceWrapCtorInfo_layoutFits, sliceWrapCtorInfo_isRef,
      Bind.bind, Except.bind, pure, Except.pure]
    rw [hMap]; rfl
  have hAt9 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 9 =
      .inr { control := .code scEntry1 (.let dUnwrap entryAfterUnwrap), frames := [], rt := rt₁ } := by
    rw [Spec.atTime, Spec.atTime, hAt7]; rfl
  have hAt10 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 10 =
      .inr { control := .call sliceUnwrapBoxName #[bVal, v], frames := [entryFrameUnwrap], rt := rt₁ } := by
    rw [specAtTime_succ hAt9]
    exact specStep_let_fap_2 srcOracle scEntry1 dUnwrap entryAfterUnwrap [] rt₁
      sliceUnwrapBoxName (uFVar 3) (uFVar 2) .tobject bVal v rfl rfl rfl rfl
  have hAt11 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 11 =
      .inr { control := .code scUnwrap sliceUnwrapCode, frames := [entryFrameUnwrap], rt := rt₁ } := by
    rw [specAtTime_succ hAt10]; rfl
  have hAt12 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 12 =
      .inr { control := .code scUnwrap unwrapArm1, frames := [entryFrameUnwrap], rt := rt₁ } := by
    rw [specAtTime_succ hAt11]
    dsimp only [Spec.step, Spec.advance, Spec.runCode]
    let csUnwrap : LCNF.Cases .impure := match sliceUnwrapCode with | .cases cs => cs | _ => default
    have hCodeEq : sliceUnwrapCode = .cases csUnwrap := rfl
    rw [hCodeEq]; dsimp only
    have hGetB : scUnwrap.get csUnwrap.discr = .ok bVal := rfl
    rw [hGetB]; dsimp only [Bind.bind, Except.bind]
    rw [hDiscrB]; rfl
  have hAt13 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 13 =
      .inr { control := .code scUnwrap1 unwrapAfterProj, frames := [entryFrameUnwrap], rt := rt₁ } := by
    rw [specAtTime_succ hAt12]
    dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
    let dProj : LCNF.LetDecl .impure := match unwrapArm1 with | .let d _ => d | _ => default
    have hArmEq : unwrapArm1 = .let dProj unwrapAfterProj := rfl
    rw [hArmEq]; dsimp only
    have hTyProj : ImpureType.ofExpr? dProj.type = some .tobject := rfl
    have hValProj : dProj.value = .oproj 0 (uFVar 1) := rfl
    have hGetB : scUnwrap.get (uFVar 1) = .ok bVal := rfl
    rw [hTyProj, hValProj]; dsimp only [Spec.need, Bind.bind, Except.bind]
    rw [hGetB]; dsimp only [Bind.bind, Except.bind]
    rw [hCtorB]; rfl
  have hAt16 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 16 =
      .inr { control := .code scEntry2 entryAfterUnwrap, frames := [], rt := rt₁ } := by
    rw [Spec.atTime, Spec.atTime, Spec.atTime, hAt13]; rfl
  have hReleaseV : Spec.release h₁ v true none = .ok h₁ := by
    simp [Spec.release, Spec.releaseAt, v]
  have hAt17 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 17 =
      .inr { control := .code scEntry2 entryAfterDecV, frames := [], rt := rt₁ } := by
    rw [specAtTime_succ hAt16]
    dsimp only [Spec.step, Spec.advance, Spec.runCode]
    have hCodeEq : entryAfterUnwrap = .dec (uFVar 2) 1 true false none entryAfterDecV := rfl
    rw [hCodeEq]; dsimp only [Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
    have hGetV : scEntry2.get (uFVar 2) = .ok v := rfl
    rw [hGetV]; dsimp only [Bind.bind, Except.bind]
    rw [hReleaseV]; rfl
  have hAt18 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 18 =
      .inr { control := .code scEntry2 entryAfterDecB, frames := [], rt := rt₂ } := by
    rw [specAtTime_succ hAt17]
    dsimp only [Spec.step, Spec.advance, Spec.runCode]
    have hCodeEq : entryAfterDecV = .dec (uFVar 3) 1 true false none entryAfterDecB := rfl
    rw [hCodeEq]; dsimp only [Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
    have hGetB : scEntry2.get (uFVar 3) = .ok bVal := rfl
    rw [hGetB]; dsimp only [Bind.bind, Except.bind]
    rw [hReleaseB]; rfl
  have hAt19 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 19 =
      .inr { control := .ret v .owned, frames := [], rt := rt₂ } := by
    rw [specAtTime_succ hAt18]; rfl
  have hAt20 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 20 =
      .inl (.terminates rt.trace rt.world (.tagged p)) := by
    rw [specAtTime_succ hAt19]
    dsimp only [Spec.step, Spec.advance]
    rw [hObsV]; rfl
  refine ⟨hTrace, .terminates rt.trace rt.world (.tagged p), .finite hAt20, ?_⟩
  simp [Spec.publicBehavior, Spec.publicTrace, hTrace]

/-! #### Fast O(1) Target Helper Steps for Imports, Atomics, Control, and Calls -/

private theorem targetAtTime_succ (tgtOracle : SliceTargetOracle)
    (st mid : StructuredWasmState SliceHostState) (n : Nat)
    (hPrev : targetAtTime tgtOracle st n = .inr mid) :
    targetAtTime tgtOracle st (n + 1) =
      sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n mid := by
  rw [targetAtTime_succ_eq, hPrev]
  rfl

private theorem targetStep_localGet (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (idx : Nat) (v : Wasm.Value)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hGet : locals.get idx = some v) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.localGet idx :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := v :: locals.values } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isSliceAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.localGet idx) (sliceHostEnv tgtOracle) =
      .Fallthrough st { locals with values := v :: locals.values } := by
    unfold Wasm.execOne; rw [hGet]
  rw [hEx]

private theorem targetStep_localSet (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals s' : Wasm.Locals) (idx : Nat)
    (v : Wasm.Value) (vs : List Wasm.Value) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame)
    (hVals : locals.values = v :: vs) (hSet : locals.set? idx v = some s') :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.localSet idx :: rest), frames⟩ =
    .inr ⟨st, .running { s' with values := vs } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isSliceAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.localSet idx) (sliceHostEnv tgtOracle) =
      .Fallthrough st { s' with values := vs } := by
    unfold Wasm.execOne; rw [hVals]; dsimp only; rw [hSet]
  rw [hEx]

private theorem targetStep_const (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (c : UInt32)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.const c :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 c :: locals.values } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isSliceAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.const c) (sliceHostEnv tgtOracle) =
      .Fallthrough st { locals with values := .i32 c :: locals.values } := by
    unfold Wasm.execOne; rfl
  rw [hEx]

private theorem targetStep_constI64 (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (c : UInt64)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.constI64 c :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i64 c :: locals.values } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isSliceAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.constI64 c) (sliceHostEnv tgtOracle) =
      .Fallthrough st { locals with values := .i64 c :: locals.values } := by
    unfold Wasm.execOne; rfl
  rw [hEx]

private theorem targetStep_eq (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (a b : UInt32)
    (vs : List Wasm.Value) (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = .i32 b :: .i32 a :: vs) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.eq :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 (if a = b then 1 else 0) :: vs } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isSliceAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals .eq (sliceHostEnv tgtOracle) =
      .Fallthrough st { locals with values := .i32 (if a = b then 1 else 0) :: vs } := by
    unfold Wasm.execOne; rw [hVals]
  rw [hEx]

private theorem targetStep_eq_ne (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (a b : UInt32)
    (vs : List Wasm.Value) (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = .i32 b :: .i32 a :: vs) (hNe : a ≠ b) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.eq :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 0 :: vs } rest, frames⟩ := by
  simpa only [hNe, ↓reduceIte] using targetStep_eq tgtOracle n st locals a b vs rest frames hVals

private theorem targetStep_eqI64 (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (a b : UInt64)
    (vs : List Wasm.Value) (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = .i64 b :: .i64 a :: vs) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.eqI64 :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 (if a = b then 1 else 0) :: vs } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isSliceAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals .eqI64 (sliceHostEnv tgtOracle) =
      .Fallthrough st { locals with values := .i32 (if a = b then 1 else 0) :: vs } := by
    unfold Wasm.execOne; rw [hVals]
  rw [hEx]

private theorem targetStep_iff_zero (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (vs : List Wasm.Value)
    (thenBody elseBody rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = .i32 0 :: vs) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.iff 0 0 thenBody elseBody :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := vs } elseBody, .label 0 vs rest :: frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [hVals]; rfl

private theorem targetStep_iff_one (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (vs : List Wasm.Value)
    (thenBody elseBody rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = .i32 1 :: vs) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.iff 0 0 thenBody elseBody :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := vs } thenBody, .label 0 vs rest :: frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [hVals]; rfl

private theorem targetStep_unreachable (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hTrap : st.host.lastTrap? = none) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.unreachable :: rest), frames⟩ =
    .inl (.goesWrong st.host.trace) := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isSliceAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals .unreachable (sliceHostEnv tgtOracle) =
      .Trap st "unreachable" := by
    unfold Wasm.execOne; rfl
  rw [hEx]; dsimp only; unfold classifyTrap; rw [hTrap]

private theorem targetStep_ret (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.ret :: rest), frames⟩ =
    .inr ⟨st, .returning locals.values, frames⟩ := rfl

private theorem targetStep_returning_label (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (vals : List Wasm.Value)
    (r : Nat) (below : List Wasm.Value) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .returning vals, .label r below rest :: frames⟩ =
    .inr ⟨st, .returning vals, frames⟩ := rfl

private theorem targetStep_returning_call (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (vals : List Wasm.Value)
    (r : Nat) (rem : List Wasm.Value) (callerLocals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .returning vals, .call r rem callerLocals rest :: frames⟩ =
    .inr ⟨st, .running { callerLocals with values := vals.take r ++ rem } rest, frames⟩ := rfl

private theorem targetStep_returning_nil (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (vals : List Wasm.Value) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .returning vals, []⟩ =
    .inr ⟨st, .halted vals, []⟩ := rfl

private theorem targetStep_halted_i32 (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (w : Word32) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .halted [.i32 (UInt32.ofNat w.value)], []⟩ =
    .inl (.terminates st.host.trace st.host.world (st.host.mem, w)) := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [word32OfUInt32_ofNat]

private theorem targetStep_call_func7 (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (v : Wasm.Value)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = [v]) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 7 :: rest), frames⟩ =
    .inr ⟨st,
          .running { params := [v], locals := [.i32 0], values := [] }
            sliceExpectedWasm.funcs[1]!.body,
          .call 1 [] locals rest :: frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp_ge6 (by decide), sliceExpectedWasm_imports_len]
  simp only [Nat.reduceSub, sliceExpectedWasm_fn1, hVals]
  rfl

private theorem targetStep_call_func8 (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (v0 v1 : Wasm.Value)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = [v1, v0]) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 8 :: rest), frames⟩ =
    .inr ⟨st,
          .running { params := [v0, v1], locals := [.i32 0], values := [] }
            sliceExpectedWasm.funcs[2]!.body,
          .call 1 [] locals rest :: frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp_ge6 (by decide), sliceExpectedWasm_imports_len]
  simp only [Nat.reduceSub, sliceExpectedWasm_fn2, hVals]
  rfl

private theorem targetStep_call_func9 (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (v0 v1 : Wasm.Value)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = [v1, v0]) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 9 :: rest), frames⟩ =
    .inr ⟨st,
          .running { params := [v0, v1], locals := [.i32 0], values := [] }
            sliceExpectedWasm.funcs[3]!.body,
          .call 1 [] locals rest :: frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp_ge6 (by decide), sliceExpectedWasm_imports_len]
  simp only [Nat.reduceSub, sliceExpectedWasm_fn3, hVals]
  rfl

private theorem targetStep_call_func10 (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (v0 : Wasm.Value)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = [v0]) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 10 :: rest), frames⟩ =
    .inr ⟨st,
          .running { params := [v0], locals := [.i32 0, .i32 0], values := [] }
            sliceExpectedWasm.funcs[4]!.body,
          .call 1 [] locals rest :: frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp_ge6 (by decide), sliceExpectedWasm_imports_len]
  simp only [Nat.reduceSub, sliceExpectedWasm_fn4, hVals]
  rfl

private theorem targetStep_call_inc (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (w : Word32) (vs : List Wasm.Value)
    (mem' : MemoryState)
    (hVals : locals.values = .i32 (UInt32.ofNat w.value) :: vs)
    (hInc : incrementReference st.host.mem w 1 true = .ok mem') :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 0 :: rest), frames⟩ =
    .inr ⟨{ st with host := { st.host with mem := mem', lastTrap? := none } },
          .running { locals with values := vs } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp0]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.call 0) (sliceHostEnv tgtOracle) =
      .Fallthrough { st with host := { st.host with mem := mem', lastTrap? := none } }
        { locals with values := vs } := by
    unfold Wasm.execOne Wasm.run
    rw [sliceExpectedWasm_imp0, sliceHostEnv_func0, hVals]
    dsimp only [sliceHostFunc0, List.length, List.take, List.drop, List.reverse, List.reverseAux,
      List.append, List.nil_append, List.cons_append]
    rw [word32OfUInt32_ofNat, hInc]
  rw [hEx]

private theorem targetStep_call_dec (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (w : Word32) (vs : List Wasm.Value)
    (mem' : MemoryState)
    (hVals : locals.values = .i32 (UInt32.ofNat w.value) :: vs)
    (hDec : decrementReferenceOnce st.host.mem w true = .ok mem') :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 1 :: rest), frames⟩ =
    .inr ⟨{ st with host := { st.host with mem := mem', lastTrap? := none } },
          .running { locals with values := vs } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp1]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.call 1) (sliceHostEnv tgtOracle) =
      .Fallthrough { st with host := { st.host with mem := mem', lastTrap? := none } }
        { locals with values := vs } := by
    unfold Wasm.execOne Wasm.run
    rw [sliceExpectedWasm_imp1, sliceHostEnv_func1, hVals]
    dsimp only [sliceHostFunc1, List.length, List.take, List.drop, List.reverse, List.reverseAux,
      List.append, List.nil_append, List.cons_append]
    rw [word32OfUInt32_ofNat, hDec]
  rw [hEx]

private theorem targetStep_call_alloc_ok (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (w addr : Word32) (vs : List Wasm.Value)
    (mem' : MemoryState)
    (hVals : locals.values = .i32 (UInt32.ofNat w.value) :: vs)
    (hAlloc : allocateConstructor st.host.mem sliceWrapCtorInfo #[w] = .ok (mem', addr)) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 2 :: rest), frames⟩ =
    .inr ⟨{ st with host := { st.host with mem := mem', lastTrap? := none } },
          .running { locals with values := .i32 (UInt32.ofNat addr.value) :: vs } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp2]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.call 2) (sliceHostEnv tgtOracle) =
      .Fallthrough { st with host := { st.host with mem := mem', lastTrap? := none } }
        { locals with values := .i32 (UInt32.ofNat addr.value) :: vs } := by
    unfold Wasm.execOne Wasm.run
    rw [sliceExpectedWasm_imp2, sliceHostEnv_func2, hVals]
    dsimp only [sliceHostFunc2, List.length, List.take, List.drop, List.reverse, List.reverseAux,
      List.append, List.nil_append, List.cons_append]
    rw [word32OfUInt32_ofNat, hAlloc]; rfl
  rw [hEx]

private theorem targetStep_call_alloc_exhausted (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (w : Word32) (vs : List Wasm.Value)
    (requestedEnd : Nat)
    (hVals : locals.values = .i32 (UInt32.ofNat w.value) :: vs)
    (hAlloc : allocateConstructor st.host.mem sliceWrapCtorInfo #[w] =
      .error (.target (.addressSpaceExhausted requestedEnd)))
    (hEx : wordModulus - st.host.mem.heapCursor <
      (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 2 :: rest), frames⟩ =
    .inl (.exhausted st.host.trace st.host.world
      { kind := .heapMemory
        operation := "allocateConstructor"
        stepIndex := n
        requested := (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes
        available := wordModulus - st.host.mem.heapCursor
        exceeded := hEx }) := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp2]
  have hExec : Wasm.execOne 1 sliceExpectedWasm st locals (.call 2) (sliceHostEnv tgtOracle) =
      .Trap { st with host := { st.host with
          lastTrap? := some (.heapExhausted sliceWrapCtorInfo #[w] requestedEnd) } } "heap exhausted" := by
    unfold Wasm.execOne Wasm.run
    rw [sliceExpectedWasm_imp2, sliceHostEnv_func2, hVals]
    dsimp only [sliceHostFunc2, List.length, List.take, List.drop, List.reverse, List.reverseAux,
      List.append, List.nil_append, List.cons_append]
    rw [word32OfUInt32_ofNat, hAlloc]
  rw [hExec]
  unfold classifyTrap
  dsimp only
  rw [dite_eq_left hEx, hAlloc]
  simp

private theorem targetStep_call_getTag (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (w : Word32) (vs : List Wasm.Value)
    (tag : UInt64)
    (hVals : locals.values = .i32 (UInt32.ofNat w.value) :: vs)
    (hTag : readTag st.host.mem w = .ok tag) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 3 :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i64 tag :: vs } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp3]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.call 3) (sliceHostEnv tgtOracle) =
      .Fallthrough st { locals with values := .i64 tag :: vs } := by
    unfold Wasm.execOne Wasm.run
    rw [sliceExpectedWasm_imp3, sliceHostEnv_func3, hVals]
    dsimp only [sliceHostFunc3, List.length, List.take, List.drop, List.reverse, List.reverseAux,
      List.append, List.nil_append, List.cons_append]
    rw [word32OfUInt32_ofNat, hTag]; rfl
  rw [hEx]

private theorem targetStep_call_oproj (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (w fw : Word32) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 (UInt32.ofNat w.value) :: vs)
    (hProj : readObjectField st.host.mem w 0 = .ok fw) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 4 :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 (UInt32.ofNat fw.value) :: vs } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp4]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.call 4) (sliceHostEnv tgtOracle) =
      .Fallthrough st { locals with values := .i32 (UInt32.ofNat fw.value) :: vs } := by
    unfold Wasm.execOne Wasm.run
    rw [sliceExpectedWasm_imp4, sliceHostEnv_func4, hVals]
    dsimp only [sliceHostFunc4, List.length, List.take, List.drop, List.reverse, List.reverseAux,
      List.append, List.nil_append, List.cons_append]
    rw [word32OfUInt32_ofNat, hProj]; rfl
  rw [hEx]

private theorem targetStep_call_pulse_ok (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (w resWord : Word32) (vs : List Wasm.Value)
    (mem' : MemoryState) (ev : Spec.Event .bits32)
    (hVals : locals.values = .i32 (UInt32.ofNat w.value) :: vs)
    (hCall : tgtOracle w st.host.mem st.host.world = .ok resWord mem' ev) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 5 :: rest), frames⟩ =
    .inr ⟨{ st with host := {
              mem := mem'
              world := ev.worldAfter
              trace := st.host.trace.push ev
              lastTrap? := none } },
          .running { locals with values := .i32 (UInt32.ofNat resWord.value) :: vs } rest, frames⟩ := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp5]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.call 5) (sliceHostEnv tgtOracle) =
      .Fallthrough { st with host := {
          mem := mem', world := ev.worldAfter, trace := st.host.trace.push ev, lastTrap? := none } }
        { locals with values := .i32 (UInt32.ofNat resWord.value) :: vs } := by
    unfold Wasm.execOne Wasm.run
    rw [sliceExpectedWasm_imp5, sliceHostEnv_func5, hVals]
    dsimp only [sliceHostFunc5, List.length, List.take, List.drop, List.reverse, List.reverseAux,
      List.append, List.nil_append, List.cons_append]
    rw [word32OfUInt32_ofNat, hCall]; rfl
  rw [hEx]

private theorem targetStep_call_pulse_refuse (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (w : Word32) (vs : List Wasm.Value)
    (reason : String)
    (hVals : locals.values = .i32 (UInt32.ofNat w.value) :: vs)
    (hCall : tgtOracle w st.host.mem st.host.world = .refuse reason) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 5 :: rest), frames⟩ =
    .inl (.definedFail st.host.trace st.host.world (.externalRefusal slicePulseName reason)) := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp5]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.call 5) (sliceHostEnv tgtOracle) =
      .Trap { st with host := { st.host with lastTrap? := some (.externalRefusal slicePulseName reason) } }
        reason := by
    unfold Wasm.execOne Wasm.run
    rw [sliceExpectedWasm_imp5, sliceHostEnv_func5, hVals]
    dsimp only [sliceHostFunc5, List.length, List.take, List.drop, List.reverse, List.reverseAux,
      List.append, List.nil_append, List.cons_append]
    rw [word32OfUInt32_ofNat, hCall]
  rw [hEx]; rfl

private theorem targetStep_call_pulse_panic (tgtOracle : SliceTargetOracle) (n : Nat)
    (st : Wasm.Store SliceHostState) (locals : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (w : Word32) (vs : List Wasm.Value)
    (msg : String)
    (hVals : locals.values = .i32 (UInt32.ofNat w.value) :: vs)
    (hCall : tgtOracle w st.host.mem st.host.world = .panic msg) :
    sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
      ⟨st, .running locals (.call 5 :: rest), frames⟩ =
    .inl (.definedFail st.host.trace st.host.world (.panic msg)) := by
  dsimp only [sliceTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [sliceExpectedWasm_imp5]
  have hEx : Wasm.execOne 1 sliceExpectedWasm st locals (.call 5) (sliceHostEnv tgtOracle) =
      .Trap { st with host := { st.host with lastTrap? := some (.externalPanic msg) } } msg := by
    unfold Wasm.execOne Wasm.run
    rw [sliceExpectedWasm_imp5, sliceHostEnv_func5, hVals]
    dsimp only [sliceHostFunc5, List.length, List.take, List.drop, List.reverse, List.reverseAux,
      List.append, List.nil_append, List.cons_append]
    rw [word32OfUInt32_ofNat, hCall]
  rw [hEx]; rfl

/-- Common 9-step target prefix for Mode 0 reaching `wrapBox`'s `call 2`
(`allocateConstructor`) right after `inc v` and `enterCall 7`. -/
private theorem target_mode0_to_alloc
    (tgtOracle : SliceTargetOracle)
    {h : Spec.Heap .bits32} {mem : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h mem addrMap)
    (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload) (world : Nat) :
    let w := Word32.encodeImmediate p bound
    let init : SliceTargetInit := ⟨0, w, mem, world⟩
    ∃ mem1,
      incrementReference mem w 1 true = .ok mem1 ∧
      mem1.heapCursor = mem.heapCursor ∧
      SpecHeapRel h mem1 addrMap ∧
      targetAtTime tgtOracle (sliceTargetStart init) 9 =
        .inr
          ⟨sliceInitialStore mem1 world,
           .running
             { params := [.i32 (UInt32.ofNat w.value)]
               locals := [.i32 0]
               values := [.i32 (UInt32.ofNat w.value)] }
             [.call 2, .localSet 1, .localGet 1, .ret],
           [ .call 1 []
               { params := [.i32 0, .i32 (UInt32.ofNat w.value)]
                 locals := [.i32 0, .i32 0, .i32 0, .i32 0]
                 values := [.i32 (UInt32.ofNat w.value)] }
               [.localSet 2, .localGet 2, .localGet 1, .call 8, .localSet 3,
                .localGet 1, .call 1, .localGet 2, .call 1, .localGet 3, .ret],
             .label 0 [] [.unreachable] ]⟩ := by
  dsimp only
  let w := Word32.encodeImmediate p bound
  let v : Spec.Value .bits32 := .object (.tagged p bound)
  have hRetain : Spec.retains h v 1 true = .ok h := rfl
  obtain ⟨mem1, hInc, hCur1, hRel1⟩ :=
    spec_inc_refines hRel (SpecObjectRel.tagged p bound) hRetain
  refine ⟨mem1, hInc, hCur1, hRel1, ?_⟩
  let init : SliceTargetInit := ⟨0, w, mem, world⟩
  let s0 := sliceTargetStart init
  have h0 : targetAtTime tgtOracle s0 0 =
      .inr ⟨sliceInitialStore mem world,
        .running
          { params := [.i32 0, .i32 (UInt32.ofNat w.value)]
            locals := [.i32 0, .i32 0, .i32 0, .i32 0], values := [] }
          sliceExpectedWasm.funcs[0]!.body, []⟩ := rfl
  have h1 := (targetAtTime_succ tgtOracle s0 _ 0 h0).trans (targetStep_localGet tgtOracle 0 _ _ 0 _ _ _ rfl)
  have h2 := (targetAtTime_succ tgtOracle s0 _ 1 h1).trans (targetStep_const tgtOracle 1 _ _ _ _ _)
  have h3 := (targetAtTime_succ tgtOracle s0 _ 2 h2).trans (targetStep_eq tgtOracle 2 _ _ 0 0 [] _ _ rfl)
  have h4 := (targetAtTime_succ tgtOracle s0 _ 3 h3).trans (targetStep_iff_one tgtOracle 3 _ _ [] _ _ _ _ rfl)
  have h5 := (targetAtTime_succ tgtOracle s0 _ 4 h4).trans (targetStep_localGet tgtOracle 4 _ _ 1 _ _ _ rfl)
  have h6 := (targetAtTime_succ tgtOracle s0 _ 5 h5).trans
    (targetStep_call_inc tgtOracle 5 (sliceInitialStore mem world) _ _ _ w [] mem1 rfl hInc)
  have h7 := (targetAtTime_succ tgtOracle s0 _ 6 h6).trans (targetStep_localGet tgtOracle 6 _ _ 1 _ _ _ rfl)
  have h8 := (targetAtTime_succ tgtOracle s0 _ 7 h7).trans (targetStep_call_func7 tgtOracle 7 _ _ _ _ _ rfl)
  exact (targetAtTime_succ tgtOracle s0 _ 8 h8).trans (targetStep_localGet tgtOracle 8 _ _ 0 _ _ _ rfl)

/-- Target execution of Mode 0 when `mem.heapCursor + 40 ≤ wordModulus`:
completes allocation, tag check, object projection, inc, dec, dec, and halts
with `.terminates #[] world (memFinal, w)` satisfying `SliceResultRel`. -/
theorem sliceTarget_mode0_ok
    (tgtOracle : SliceTargetOracle)
    {h : Spec.Heap .bits32} {mem : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h mem addrMap)
    (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload) (world : Nat)
    (hRoom : mem.heapCursor + (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes ≤ wordModulus) :
    let w := Word32.encodeImmediate p bound
    let init : SliceTargetInit := ⟨0, w, mem, world⟩
    ∃ memFinal,
      SliceTargetBehaves tgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
        (.terminates #[] world (memFinal, w)) ∧
      SliceResultRel (memFinal, w) (.tagged p) := by
  dsimp only
  let w := Word32.encodeImmediate p bound
  let v : Spec.Value .bits32 := .object (.tagged p bound)
  let init : SliceTargetInit := ⟨0, w, mem, world⟩
  obtain ⟨mem1, _, hCur1, hRel1, hAt9⟩ := target_mode0_to_alloc tgtOracle hRel p bound world
  have hRoom1 : mem1.heapCursor + (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes ≤ wordModulus := by
    omega
  obtain ⟨mem2, bWord, hAlloc⟩ :=
    spec_allocCtor_eq_ok_of_capacity hRel1 sliceWrapCtorInfo #[w]
      sliceWrapCtorInfo_layoutFits sliceWrapCtorInfo_isRef rfl hRoom1
  have hAllocRef := spec_allocCtor_refines hRel1 sliceWrapCtorInfo #[w] #[v]
    sliceWrapCtorInfo_layoutFits rfl rfl
    (fun i u hu => by
      have hi : i = 0 := by
        have := (Array.getElem?_eq_some_iff.mp hu).1; simp at this; omega
      subst hi; simp at hu; subst hu
      exact ⟨w, rfl, .tagged p bound⟩)
    hAlloc
  simp only [sliceWrapCtorInfo_isRef, ↓reduceIte] at hAllocRef
  obtain ⟨hExt, hRel2, hBValRel⟩ := hAllocRef
  let bCtor : Spec.Constructor .bits32 := ⟨1, #[v], #[], #[]⟩
  let h₁ := h.push { object := .ctor bCtor }
  let bVal : Spec.Value .bits32 := .object (.heap h.size)
  let addrMap₁ := addrMap.extend h.size bWord
  have hBValRel' : SpecValueRel addrMap₁ (.word32 bWord) bVal := hBValRel
  have hDiscrB : Spec.discriminator h₁ bVal = .ok 1 := by
    unfold Spec.discriminator Spec.ctorAt
    have hLiveB : Spec.live h₁ h.size = .ok { object := .ctor bCtor } := by
      rw [spec_live_iff]; exact ⟨by simp [h₁], rfl⟩
    simp [Spec.Value.loc?, Spec.need, hLiveB, Bind.bind, Except.bind, pure, Except.pure, bCtor]
  obtain ⟨hTagRead, _⟩ := spec_readTag_refines hRel2 hBValRel' hDiscrB
  have hCtorB : Spec.ctorAt h₁ bVal = .ok bCtor := by
    rw [spec_ctorAt_iff]
    exact ⟨h.size, { object := .ctor bCtor }, rfl, by simp [h₁], rfl, rfl⟩
  obtain ⟨fw, hProjRead, hFwObj, _⟩ :=
    spec_oproj_refines hRel2 hBValRel' hCtorB (i := 0) (fieldVal := v) rfl
  have hFwEq : fw = w := by dsimp only [v] at hFwObj; cases hFwObj; rfl
  subst hFwEq
  have hRetainV : Spec.retains h₁ v 1 true = .ok h₁ := rfl
  obtain ⟨mem3, hInc3, _, hRel3⟩ :=
    spec_inc_refines hRel2 (SpecObjectRel.tagged p bound) hRetainV
  have hReleaseV : Spec.release h₁ v true none = .ok h₁ := by
    simp [Spec.release, Spec.releaseAt, v]
  obtain ⟨mem4, hDec4, _, hRel4⟩ :=
    spec_dec_refines hRel3 (SpecObjectRel.tagged p bound) hReleaseV
  let h₂ := h₁.setIfInBounds h.size { object := .ctor bCtor, rc := 0, live := false }
  have hReleaseB : Spec.release h₁ bVal true none = .ok h₂ := by
    unfold Spec.release
    have hSize : h₁.size = h.size + 1 := Array.size_push _
    rw [hSize]; unfold Spec.releaseAt
    have hLiveB : Spec.live h₁ h.size = .ok { object := .ctor bCtor } := by
      rw [spec_live_iff]; exact ⟨by simp [h₁], rfl⟩
    simp [hLiveB, Bind.bind, Except.bind, pure, Except.pure,
      Spec.ensure, Spec.HeapObject.fields, bCtor, h₂, Spec.releaseAt, v]
  have hBObjRel : SpecObjectRel addrMap₁ bWord bVal :=
    hBValRel'.toObjectRel (fun _ hc => by dsimp only [bVal] at hc; cases hc)
  obtain ⟨mem5, hDec5, _, hRel5⟩ := spec_dec_refines hRel4 hBObjRel hReleaseB
  refine ⟨mem5, ?_, ⟨h₂, addrMap₁, v, hRel5, .tagged p bound, by simp [Spec.observe, Spec.observeAt, v]⟩⟩
  rw [sliceTargetBehaves_compiled]
  -- Complete the finite targetAtTime path from step 9 to step 48 via O(1) `.trans` chain
  apply TargetRuns.finite (n := 48)
  let s0 := sliceTargetStart init
  have h10 := (targetAtTime_succ tgtOracle s0 _ 9 hAt9).trans
    (targetStep_call_alloc_ok tgtOracle 9 (sliceInitialStore mem1 world) _ _ _ w bWord [] mem2 rfl hAlloc)
  have h11 := (targetAtTime_succ tgtOracle s0 _ 10 h10).trans (targetStep_localSet tgtOracle 10 _ _ _ 1 _ [] _ _ rfl rfl)
  have h12 := (targetAtTime_succ tgtOracle s0 _ 11 h11).trans (targetStep_localGet tgtOracle 11 _ _ 1 _ _ _ rfl)
  have h13 := (targetAtTime_succ tgtOracle s0 _ 12 h12).trans (targetStep_ret tgtOracle 12 _ _ _ _)
  have h14 := (targetAtTime_succ tgtOracle s0 _ 13 h13).trans (targetStep_returning_call tgtOracle 13 _ _ _ _ _ _ _)
  have h15 := (targetAtTime_succ tgtOracle s0 _ 14 h14).trans (targetStep_localSet tgtOracle 14 _ _ _ 2 _ [] _ _ rfl rfl)
  have h16 := (targetAtTime_succ tgtOracle s0 _ 15 h15).trans (targetStep_localGet tgtOracle 15 _ _ 2 _ _ _ rfl)
  have h17 := (targetAtTime_succ tgtOracle s0 _ 16 h16).trans (targetStep_localGet tgtOracle 16 _ _ 1 _ _ _ rfl)
  have h18 := (targetAtTime_succ tgtOracle s0 _ 17 h17).trans (targetStep_call_func8 tgtOracle 17 _ _ _ _ _ _ rfl)
  have h19 := (targetAtTime_succ tgtOracle s0 _ 18 h18).trans (targetStep_localGet tgtOracle 18 _ _ 0 _ _ _ rfl)
  have h20 := (targetAtTime_succ tgtOracle s0 _ 19 h19).trans
    (targetStep_call_getTag tgtOracle 19 (sliceInitialStore mem2 world) _ _ _ bWord [] 1 rfl hTagRead)
  have h21 := (targetAtTime_succ tgtOracle s0 _ 20 h20).trans (targetStep_constI64 tgtOracle 20 _ _ _ _ _)
  have h22 := (targetAtTime_succ tgtOracle s0 _ 21 h21).trans (targetStep_eqI64 tgtOracle 21 _ _ 1 0 [] _ _ rfl)
  have h23 := (targetAtTime_succ tgtOracle s0 _ 22 h22).trans (targetStep_iff_zero tgtOracle 22 _ _ [] _ _ _ _ rfl)
  have h24 := (targetAtTime_succ tgtOracle s0 _ 23 h23).trans (targetStep_localGet tgtOracle 23 _ _ 0 _ _ _ rfl)
  have h25 := (targetAtTime_succ tgtOracle s0 _ 24 h24).trans
    (targetStep_call_getTag tgtOracle 24 (sliceInitialStore mem2 world) _ _ _ bWord [] 1 rfl hTagRead)
  have h26 := (targetAtTime_succ tgtOracle s0 _ 25 h25).trans (targetStep_constI64 tgtOracle 25 _ _ _ _ _)
  have h27 := (targetAtTime_succ tgtOracle s0 _ 26 h26).trans (targetStep_eqI64 tgtOracle 26 _ _ 1 1 [] _ _ rfl)
  have h28 := (targetAtTime_succ tgtOracle s0 _ 27 h27).trans (targetStep_iff_one tgtOracle 27 _ _ [] _ _ _ _ rfl)
  have h29 := (targetAtTime_succ tgtOracle s0 _ 28 h28).trans (targetStep_localGet tgtOracle 28 _ _ 0 _ _ _ rfl)
  have h30 := (targetAtTime_succ tgtOracle s0 _ 29 h29).trans
    (targetStep_call_oproj tgtOracle 29 (sliceInitialStore mem2 world) _ _ _ bWord w [] rfl hProjRead)
  have h31 := (targetAtTime_succ tgtOracle s0 _ 30 h30).trans (targetStep_localSet tgtOracle 30 _ _ _ 2 _ [] _ _ rfl rfl)
  have h32 := (targetAtTime_succ tgtOracle s0 _ 31 h31).trans (targetStep_localGet tgtOracle 31 _ _ 2 _ _ _ rfl)
  have h33 := (targetAtTime_succ tgtOracle s0 _ 32 h32).trans
    (targetStep_call_inc tgtOracle 32 (sliceInitialStore mem2 world) _ _ _ w [] mem3 rfl hInc3)
  have h34 := (targetAtTime_succ tgtOracle s0 _ 33 h33).trans (targetStep_localGet tgtOracle 33 _ _ 2 _ _ _ rfl)
  have h35 := (targetAtTime_succ tgtOracle s0 _ 34 h34).trans (targetStep_ret tgtOracle 34 _ _ _ _)
  have h36 := (targetAtTime_succ tgtOracle s0 _ 35 h35).trans (targetStep_returning_label tgtOracle 35 _ _ _ _ _ _)
  have h37 := (targetAtTime_succ tgtOracle s0 _ 36 h36).trans (targetStep_returning_label tgtOracle 36 _ _ _ _ _ _)
  have h38 := (targetAtTime_succ tgtOracle s0 _ 37 h37).trans (targetStep_returning_call tgtOracle 37 _ _ _ _ _ _ _)
  have h39 := (targetAtTime_succ tgtOracle s0 _ 38 h38).trans (targetStep_localSet tgtOracle 38 _ _ _ 3 _ [] _ _ rfl rfl)
  have h40 := (targetAtTime_succ tgtOracle s0 _ 39 h39).trans (targetStep_localGet tgtOracle 39 _ _ 1 _ _ _ rfl)
  have h41 := (targetAtTime_succ tgtOracle s0 _ 40 h40).trans
    (targetStep_call_dec tgtOracle 40 (sliceInitialStore mem3 world) _ _ _ w [] mem4 rfl hDec4)
  have h42 := (targetAtTime_succ tgtOracle s0 _ 41 h41).trans (targetStep_localGet tgtOracle 41 _ _ 2 _ _ _ rfl)
  have h43 := (targetAtTime_succ tgtOracle s0 _ 42 h42).trans
    (targetStep_call_dec tgtOracle 42 (sliceInitialStore mem4 world) _ _ _ bWord [] mem5 rfl hDec5)
  have h44 := (targetAtTime_succ tgtOracle s0 _ 43 h43).trans (targetStep_localGet tgtOracle 43 _ _ 3 _ _ _ rfl)
  have h45 := (targetAtTime_succ tgtOracle s0 _ 44 h44).trans (targetStep_ret tgtOracle 44 _ _ _ _)
  have h46 := (targetAtTime_succ tgtOracle s0 _ 45 h45).trans (targetStep_returning_label tgtOracle 45 _ _ _ _ _ _)
  have h47 := (targetAtTime_succ tgtOracle s0 _ 46 h46).trans (targetStep_returning_nil tgtOracle 46 _ _)
  exact (targetAtTime_succ tgtOracle s0 _ 47 h47).trans
    (targetStep_halted_i32 tgtOracle 47 (sliceInitialStore mem5 world) w)

/-- Target execution of Mode 0 when `wordModulus < mem.heapCursor + 40`:
reaches `wrapBox`'s `allocateConstructor` at step 9, fails cleanly with
`.addressSpaceExhausted`, and emits `.exhausted #[] world ev` together with
a genuine `SliceValidCut` backed by the concrete 9-step `StructuredWasmStep`
path and `SpecAllocExhaustedCut`. -/
theorem sliceTarget_mode0_exhausted
    (tgtOracle : SliceTargetOracle)
    {h : Spec.Heap .bits32} {mem : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h mem addrMap)
    (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload) (world : Nat)
    (hNoRoom : wordModulus < mem.heapCursor + (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes) :
    let w := Word32.encodeImmediate p bound
    let init : SliceTargetInit := ⟨0, w, mem, world⟩
    ∃ ev : ExhaustionWitness,
      ev.kind = .heapMemory ∧
      ev.stepIndex = 9 ∧
      ev.requested = (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes ∧
      ev.available = wordModulus - mem.heapCursor ∧
      SliceTargetBehaves tgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
        (.exhausted #[] world ev) ∧
      SliceValidCut tgtOracle init #[] world ev := by
  dsimp only
  let w := Word32.encodeImmediate p bound
  let init : SliceTargetInit := ⟨0, w, mem, world⟩
  obtain ⟨mem1, _, hCur1, hRel1, hAt9⟩ := target_mode0_to_alloc tgtOracle hRel p bound world
  have hNoRoom1 : wordModulus < mem1.heapCursor + (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes := by
    omega
  have hAllocErr :=
    spec_allocCtor_eq_exhausted_of_no_capacity hRel1 sliceWrapCtorInfo #[w]
      sliceWrapCtorInfo_layoutFits sliceWrapCtorInfo_isRef rfl hNoRoom1
  have hEx1 : wordModulus - mem1.heapCursor < (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes := by
    have hPos : (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes = 40 := sliceWrapCtorInfo_allocBytes
    omega
  let ev : ExhaustionWitness :=
    { kind := .heapMemory
      operation := "allocateConstructor"
      stepIndex := 9
      requested := (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes
      available := wordModulus - mem1.heapCursor
      exceeded := hEx1 }
  have hPath9 := targetAtTime_to_finitePath hAt9
  have hCut : SliceValidCut tgtOracle init #[] world ev :=
    ⟨_, _, _, w, [], hPath9, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, hAllocErr⟩
  obtain ⟨genericCut, hClassified⟩ := sliceValidCut_to_generic hCut
  have hNoWrong : ∀ tr,
      FirTalos.GenericTargetMachine.atTime
        (fun n st => FirTalos.GenericTargetMachine.targetStep isSliceAtomic
          (fun store => store.host.trace)
          (fun store w => .terminates store.host.trace store.host.world
            (store.host.mem, word32OfUInt32 w))
          classifyTrap sliceExpectedWasm (sliceHostEnv tgtOracle) n st)
        (sliceTargetStart init) 9 ≠ .inl (.goesWrong tr) := by
    intro tr hWrong
    change targetAtTime tgtOracle (sliceTargetStart init) 9 = .inl (.goesWrong tr) at hWrong
    rw [hAt9] at hWrong
    cases hWrong
  have hGenericRun : FirTalos.GenericTargetMachine.Runs
      (sliceTargetMachineStep sliceExpectedWasm tgtOracle)
      (fun st => .silentDiverges st.store.host.trace st.store.host.world)
      (sliceTargetStart init) (classifyTrap 9 genericCut.trapStore) := by
    have h := FirTalos.GenericTargetMachine.cut_is_real
        isSliceAtomic
        (fun store => store.host.trace)
        (fun store w => .terminates store.host.trace store.host.world
          (store.host.mem, word32OfUInt32 w))
        classifyTrap
        (fun st => .silentDiverges st.store.host.trace st.store.host.world)
        (mod := sliceExpectedWasm) (env := sliceHostEnv tgtOracle) (start := sliceTargetStart init)
        (stepIdx := 9) (sliceTargetMachine_complete sliceExpectedWasm tgtOracle) genericCut hNoWrong
    change FirTalos.GenericTargetMachine.Runs
      (sliceTargetMachineStep sliceExpectedWasm tgtOracle)
      (fun st => .silentDiverges st.store.host.trace st.store.host.world)
      (sliceTargetStart init) (classifyTrap 9 genericCut.trapStore) at h
    exact h
  rw [hClassified] at hGenericRun
  have hGenericEx : FirTalos.GenericTargetMachine.Runs
      (sliceTargetMachineStep sliceExpectedWasm tgtOracle)
      (fun st => .silentDiverges st.store.host.trace st.store.host.world)
      (sliceTargetStart init) (.exhausted #[] world ev) := by
    simpa [ev] using hGenericRun
  have hTargetEx : TargetRuns tgtOracle (sliceTargetStart init) (.exhausted #[] world ev) := by
    cases hGenericEx with
    | finite hAt =>
        exact .finite (by simpa [targetAtTime] using hAt)
    | infinite p hSilent =>
        cases hSilent
  refine ⟨ev, rfl, rfl, rfl, by simp [ev, hCur1],
    (sliceTargetBehaves_compiled ..).mpr hTargetEx, hCut⟩

/-! ### Mode 1 (`SliceMode.silent`): Infinite Silent Recursion on Both Sides -/

private def spinArm0 : Spec.Code :=
  match sliceSpinCode with
  | .cases cs => match cs.alts[0]? with | some a => a.getCode | none => .unreach default
  | _ => .unreach default

private def spinLetDecl : LCNF.LetDecl .impure :=
  match spinArm0 with
  | .let d _ => d
  | _ => default

private def sliceSourceSilentFrame (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload) :
    Spec.Frame .bits32 :=
  .bind
    { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .scalar (.uint8 1))]
      joins := [], result := some .tobject }
    spinLetDecl.fvarId .tobject (.return spinLetDecl.fvarId)

private def sliceSourceEntrySilentFrame (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload) :
    Spec.Frame .bits32 :=
  match sliceEntryArm1 with
  | .let d k =>
      .bind
        { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .scalar (.uint8 1))]
          joins := [], result := some .tobject }
        d.fvarId .tobject k
  | _ => sliceSourceSilentFrame p bound

private def sliceSourceSilentStates
    (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload)
    (rt : Spec.Runtime .bits32) : Nat → Spec.State .bits32
  | 0 => Spec.start sliceSpecModule sliceEntryName #[.scalar (.uint8 1), .object (.tagged p bound)] rt
  | 1 => { control := .call sliceEntryName #[.scalar (.uint8 1), .object (.tagged p bound)], frames := [], rt := rt }
  | 2 => { control := .code
             { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .scalar (.uint8 1))]
               joins := [], result := some .tobject }
             sliceEntryCode
           frames := [], rt := rt }
  | 3 => { control := .code
             { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .scalar (.uint8 1))]
               joins := [], result := some .tobject }
             sliceEntryArm1
           frames := [], rt := rt }
  | n + 4 =>
      let k := n / 3
      let r := n % 3
      let frames := List.replicate k (sliceSourceSilentFrame p bound) ++ [sliceSourceEntrySilentFrame p bound]
      let sc : Spec.Scope .bits32 :=
        { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .scalar (.uint8 1))]
          joins := [], result := some .tobject }
      match r with
      | 0 => { control := .call sliceSpinSilentName #[.scalar (.uint8 1), .object (.tagged p bound)],
               frames := frames, rt := rt }
      | 1 => { control := .code sc sliceSpinCode, frames := frames, rt := rt }
      | _ => { control := .code sc spinArm0, frames := frames, rt := rt }

theorem sliceSource_mode1 (srcOracle : Spec.ExternalOracle .bits32)
    (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload)
    (rt : Spec.Runtime .bits32) (hTrace : rt.trace = #[]) :
    Spec.Executes sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
      sliceEntryName #[.scalar (.uint8 1), .object (.tagged p bound)] rt
      (.silentDiverges #[] rt.world) := by
  let states := sliceSourceSilentStates p bound rt
  have hRt : ∀ n, (states n).rt = rt := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
            cases n with
            | zero => rfl
            | succ n =>
                cases n with
                | zero => rfl
                | succ m =>
                    dsimp only [states, sliceSourceSilentStates]
                    split <;> rfl
  have hPath : Spec.Path sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle (states 0) states := by
    refine ⟨rfl, ?_⟩
    intro n
    cases n with
    | zero => exact specStep_init_to_call srcOracle 1 (.object (.tagged p bound)) rt
    | succ n =>
      cases n with
      | zero => exact specStep_invoke_entry srcOracle 1 p bound rt
      | succ n =>
        cases n with
        | zero =>
            have h23 := specStep_entry_cases srcOracle 1 p bound rt
            simpa only [states, sliceSourceSilentStates,
              show (1 : UInt8) ≠ 0 by decide, ↓reduceIte] using h23
        | succ n =>
          cases n with
          | zero =>
              -- Step 3 -> 4: `let _x.2 := spinSilent mode v; ...` -> `.call spinSilent #[1, v]`
              dsimp only [states, sliceSourceSilentStates, List.replicate, List.nil_append]
              let d : LCNF.LetDecl .impure := match sliceEntryArm1 with | .let d _ => d | _ => default
              let k : Spec.Code := match sliceEntryArm1 with | .let _ k => k | _ => .unreach default
              exact specStep_let_fap_2 srcOracle _ d k [] rt
                sliceSpinSilentName (uFVar 1) (uFVar 2) .tobject
                (.scalar (.uint8 1)) (.object (.tagged p bound)) rfl rfl rfl rfl
          | succ m =>
              -- Step (m + 4) -> (m + 5)
              have hMod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
              rcases hMod with hm | hm | hm
              · -- invoke spinSilent
                have hDiv : (m + 1) / 3 = m / 3 := by omega
                have hRem : (m + 1) % 3 = 1 := by omega
                dsimp only [states, sliceSourceSilentStates]
                rw [hm, hDiv, hRem]
                rfl
              · -- cases mode = 1 -> spinArm0
                have hDiv : (m + 1) / 3 = m / 3 := by omega
                have hRem : (m + 1) % 3 = 2 := by omega
                dsimp only [states, sliceSourceSilentStates]
                rw [hm, hDiv, hRem]
                rfl
              · -- let _x.1 := spinSilent mode v -> call spinSilent with one more frame
                have hDiv : (m + 1) / 3 = m / 3 + 1 := by omega
                have hRem : (m + 1) % 3 = 0 := by omega
                dsimp only [states, sliceSourceSilentStates]
                rw [hm, hDiv, hRem]
                rw [List.replicate_succ, List.cons_append]
                exact specStep_let_fap_2 srcOracle _ spinLetDecl (.return spinLetDecl.fvarId) _ rt
                  sliceSpinSilentName (uFVar 1) (uFVar 2) .tobject
                  (.scalar (.uint8 1)) (.object (.tagged p bound)) rfl rfl rfl rfl
  have hSettles : Spec.Settles states #[] rt.world :=
    ⟨0, fun n _ => by rw [hRt n]; exact ⟨hTrace, rfl⟩⟩
  refine ⟨hTrace, .silentDiverges #[] rt.world, .silent hPath hSettles, ?_⟩
  simp [Spec.publicBehavior, Spec.publicTrace]

/-- Target execution of Mode 1 (`spinSilent`): infinite `TargetPath` staying in
function 9 with constant `trace = #[]` and `world = init.world`. -/
private def targetSilentCallFrame (w : Word32) : StructuredWasmFrame :=
  .call 1 []
    { params := [.i32 1, .i32 (UInt32.ofNat w.value)]
      locals := [.i32 0]
      values := [.i32 (UInt32.ofNat w.value), .i32 1] }
    [.localSet 2, .localGet 2, .ret]

private def targetSilentEntryFrames (w : Word32) : List StructuredWasmFrame :=
  [ .call 1 []
      { params := [.i32 1, .i32 (UInt32.ofNat w.value)]
        locals := [.i32 0, .i32 0, .i32 0, .i32 0]
        values := [.i32 (UInt32.ofNat w.value), .i32 1] }
      [.localSet 4, .localGet 1, .call 1, .localGet 4, .ret],
    .label 0 [] [],
    .label 0 [] [.unreachable] ]

private def targetSilentLoopFrames (w : Word32) : Nat → List StructuredWasmFrame
  | 0 => targetSilentEntryFrames w
  | k + 1 => targetSilentCallFrame w :: .label 0 [] [.unreachable] :: targetSilentLoopFrames w k

private def targetSilentCycleState (st : Wasm.Store SliceHostState) (w : Word32)
    (k r : Nat) : StructuredWasmState SliceHostState :=
  let baseFrames := targetSilentLoopFrames w k
  let fn9Body := sliceExpectedWasm.funcs[3]!.body
  let fn9Then := [.localGet 0, .localGet 1, .call 9, .localSet 2, .localGet 2, .ret]
  let loc (vals : List Wasm.Value) : Wasm.Locals :=
    { params := [.i32 1, .i32 (UInt32.ofNat w.value)], locals := [.i32 0], values := vals }
  match r with
  | 0 => ⟨st, .running (loc []) fn9Body, baseFrames⟩
  | 1 => ⟨st, .running (loc [.i32 1]) fn9Body.tail, baseFrames⟩
  | 2 => ⟨st, .running (loc [.i32 1, .i32 1]) fn9Body.tail.tail, baseFrames⟩
  | 3 => ⟨st, .running (loc [.i32 1]) fn9Body.tail.tail.tail, baseFrames⟩
  | 4 => ⟨st, .running (loc []) fn9Then, .label 0 [] [.unreachable] :: baseFrames⟩
  | 5 => ⟨st, .running (loc [.i32 1]) fn9Then.tail, .label 0 [] [.unreachable] :: baseFrames⟩
  | _ => ⟨st, .running (loc [.i32 (UInt32.ofNat w.value), .i32 1]) fn9Then.tail.tail,
          .label 0 [] [.unreachable] :: baseFrames⟩

theorem sliceTarget_mode1 (tgtOracle : SliceTargetOracle)
    (w : Word32) (mem : MemoryState) (world : Nat) :
    let init : SliceTargetInit := ⟨1, w, mem, world⟩
    SliceTargetBehaves tgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
      (.silentDiverges #[] world) := by
  dsimp only
  rw [sliceTargetBehaves_compiled]
  let init : SliceTargetInit := ⟨1, w, mem, world⟩
  let st := sliceInitialStore mem world
  let s0 := sliceTargetStart init
  -- 11 pure steps from entry to `targetSilentCycleState st w 0 0`
  have h0 : targetAtTime tgtOracle s0 0 =
      .inr ⟨st,
        .running
          { params := [.i32 1, .i32 (UInt32.ofNat w.value)]
            locals := [.i32 0, .i32 0, .i32 0, .i32 0], values := [] }
          sliceExpectedWasm.funcs[0]!.body, []⟩ := rfl
  have h1 := (targetAtTime_succ tgtOracle s0 _ 0 h0).trans (targetStep_localGet tgtOracle 0 _ _ 0 _ _ _ rfl)
  have h2 := (targetAtTime_succ tgtOracle s0 _ 1 h1).trans (targetStep_const tgtOracle 1 _ _ _ _ _)
  have h3 := (targetAtTime_succ tgtOracle s0 _ 2 h2).trans (targetStep_eq tgtOracle 2 _ _ 1 0 [] _ _ rfl)
  have h4 := (targetAtTime_succ tgtOracle s0 _ 3 h3).trans (targetStep_iff_zero tgtOracle 3 _ _ [] _ _ _ _ rfl)
  have h5 := (targetAtTime_succ tgtOracle s0 _ 4 h4).trans (targetStep_localGet tgtOracle 4 _ _ 0 _ _ _ rfl)
  have h6 := (targetAtTime_succ tgtOracle s0 _ 5 h5).trans (targetStep_const tgtOracle 5 _ _ _ _ _)
  have h7 := (targetAtTime_succ tgtOracle s0 _ 6 h6).trans (targetStep_eq tgtOracle 6 _ _ 1 1 [] _ _ rfl)
  have h8 := (targetAtTime_succ tgtOracle s0 _ 7 h7).trans (targetStep_iff_one tgtOracle 7 _ _ [] _ _ _ _ rfl)
  have h9 := (targetAtTime_succ tgtOracle s0 _ 8 h8).trans (targetStep_localGet tgtOracle 8 _ _ 0 _ _ _ rfl)
  have h10 := (targetAtTime_succ tgtOracle s0 _ 9 h9).trans (targetStep_localGet tgtOracle 9 _ _ 1 _ _ _ rfl)
  have h11 : targetAtTime tgtOracle s0 11 =
      .inr (targetSilentCycleState st w 0 0) :=
    (targetAtTime_succ tgtOracle s0 _ 10 h10).trans (targetStep_call_func9 tgtOracle 10 _ _ _ _ _ _ rfl)
  have hCycleStep : ∀ n k r, r < 7 →
      sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n
        (targetSilentCycleState st w k r) =
      .inr (if r < 6 then targetSilentCycleState st w k (r + 1)
            else targetSilentCycleState st w (k + 1) 0) := by
    intro n k r hr
    have hCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact targetStep_localGet tgtOracle n st _ 0 (.i32 1) _ _ rfl
    · exact targetStep_const tgtOracle n st _ 1 _ _
    · exact targetStep_eq tgtOracle n st _ 1 1 [] _ _ rfl
    · exact targetStep_iff_one tgtOracle n st _ [] _ _ _ _ rfl
    · exact targetStep_localGet tgtOracle n st _ 0 (.i32 1) _ _ rfl
    · exact targetStep_localGet tgtOracle n st _ 1 (.i32 (UInt32.ofNat w.value)) _ _ rfl
    · exact targetStep_call_func9 tgtOracle n st _ (.i32 1) (.i32 (UInt32.ofNat w.value)) _ _ rfl
  -- Build the full infinite TargetPath from step 0!
  have hLive : ∀ m, ∃ s, targetAtTime tgtOracle s0 m = .inr s ∧
      s.store.host.trace = #[] ∧ s.store.host.world = world := by
    intro m
    by_cases hm : m < 11
    · have hCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨
                    m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, h0, rfl, rfl⟩
      · exact ⟨_, h1, rfl, rfl⟩
      · exact ⟨_, h2, rfl, rfl⟩
      · exact ⟨_, h3, rfl, rfl⟩
      · exact ⟨_, h4, rfl, rfl⟩
      · exact ⟨_, h5, rfl, rfl⟩
      · exact ⟨_, h6, rfl, rfl⟩
      · exact ⟨_, h7, rfl, rfl⟩
      · exact ⟨_, h8, rfl, rfl⟩
      · exact ⟨_, h9, rfl, rfl⟩
      · exact ⟨_, h10, rfl, rfl⟩
    · have hEq : ∀ j, targetAtTime tgtOracle s0 (11 + j) =
          .inr (targetSilentCycleState st w (j / 7) (j % 7)) := by
        intro j
        induction j with
        | zero => simpa using h11
        | succ j ih =>
            have hStepEq : targetAtTime tgtOracle s0 (11 + (j + 1)) =
                sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) (11 + j)
                  (targetSilentCycleState st w (j / 7) (j % 7)) := by
              rw [show 11 + (j + 1) = (11 + j) + 1 by omega,
                targetAtTime_succ_eq, ih]
              rfl
            rw [hStepEq, hCycleStep (11 + j) (j / 7) (j % 7) (Nat.mod_lt j (by decide))]
            by_cases hr : j % 7 < 6
            · have hDiv : (j + 1) / 7 = j / 7 := by omega
              have hRem : (j + 1) % 7 = j % 7 + 1 := by omega
              simp [hr, hDiv, hRem]
            · have hDiv : (j + 1) / 7 = j / 7 + 1 := by omega
              have hRem : (j + 1) % 7 = 0 := by omega
              simp [hr, hDiv, hRem]
      have hM := hEq (m - 11)
      rw [show 11 + (m - 11) = m by omega] at hM
      refine ⟨_, hM, ?_, ?_⟩
      · dsimp only [targetSilentCycleState]; split <;> rfl
      · dsimp only [targetSilentCycleState]; split <;> rfl
  let path := fun m => (hLive m).choose
  have hPathSpec : ∀ m, targetAtTime tgtOracle s0 m = .inr (path m) ∧
      (path m).store.host.trace = #[] ∧ (path m).store.host.world = world :=
    fun m => (hLive m).choose_spec
  have hPath : TargetPath tgtOracle s0 path := by
    refine ⟨Sum.inr.inj ((hPathSpec 0).1.symm.trans rfl), fun n => ?_⟩
    have hNext := (hPathSpec (n + 1)).1
    rw [targetAtTime_succ_eq, (hPathSpec n).1] at hNext
    exact hNext
  have hSettles : TargetSettles path #[] world :=
    ⟨0, fun n _ => (hPathSpec n).2⟩
  exact .silent hPath hSettles

/-! ### Mode 2 (`SliceMode.reactive`): Lockstep Reactive I/O & External Refusal / Panic -/

/-- Advance one iteration of `pulseLoop`, or halt with a defined failure
(`externalRefusal` or `panic`) agreed upon by both `srcOracle` and `tgtOracle`. -/
private noncomputable def pulseNext
    {srcOracle : Spec.ExternalOracle .bits32} {tgtOracle : SliceTargetOracle}
    (hOracle : SliceOracleRel srcOracle tgtOracle)
    (snap : PulseSnapshot) :
    Sum DefinedFailure PulseSnapshot :=
  let argVal : Spec.Value .bits32 := .object (.tagged snap.payload snap.bound)
  let req := slicePulseRequest argVal
  match hRep : srcOracle req snap.heap snap.world with
  | .refuse reason => .inl (.externalRefusal slicePulseName reason)
  | .panic msg => .inl (.panic msg)
  | .ok resVal h' w' report =>
      let hSpec := hOracle snap.heap snap.mem snap.addrMap snap.payload snap.bound snap.world snap.heapRel
      let hEx : ∃ p' bound' mem' addrMap',
          resVal = .object (.tagged p' bound') ∧
          snap.heap.size ≤ h'.size ∧
          SpecHeapRel h' mem' addrMap' ∧
          tgtOracle (Word32.encodeImmediate snap.payload snap.bound) snap.mem snap.world =
            .ok (Word32.encodeImmediate p' bound') mem'
              ⟨slicePulseName, #[.tagged snap.payload], .tagged p', w', report⟩ := by
        simpa only [req, argVal, hRep] using hSpec
      let p' := hEx.choose
      let bound' := hEx.choose_spec.choose
      let mem' := hEx.choose_spec.choose_spec.choose
      let addrMap' := hEx.choose_spec.choose_spec.choose_spec.choose
      let hProps := hEx.choose_spec.choose_spec.choose_spec.choose_spec
      let ev : Spec.Event .bits32 := ⟨slicePulseName, #[.tagged snap.payload], .tagged p', w', report⟩
      .inr
        { payload := p'
          bound := bound'
          heap := h'
          mem := mem'
          addrMap := addrMap'
          world := w'
          trace := snap.trace.push ev
          heapRel := hProps.2.2.1
          traceAllPulse := by
            intro i hi
            by_cases hLt : i < snap.trace.size
            · simp only [Array.getElem_push_lt hLt]
              exact snap.traceAllPulse i hLt
            · have hiEq : i = snap.trace.size := by simp [Array.size_push] at hi; omega
              subst hiEq
              simp only [Array.getElem_push_eq]; rfl }

private theorem pulseNext_refuse
    {srcOracle : Spec.ExternalOracle .bits32} {tgtOracle : SliceTargetOracle}
    (hOracle : SliceOracleRel srcOracle tgtOracle)
    (snap : PulseSnapshot) (reason : String)
    (hRep : srcOracle (slicePulseRequest (.object (.tagged snap.payload snap.bound))) snap.heap snap.world =
      .refuse reason) :
    pulseNext hOracle snap = .inl (.externalRefusal slicePulseName reason) := by
  unfold pulseNext; dsimp only
  split
  · rename_i r h; rw [hRep] at h; cases h; rfl
  · rename_i _ h; rw [hRep] at h; cases h
  · rename_i _ _ _ _ h; rw [hRep] at h; cases h

private theorem pulseNext_panic
    {srcOracle : Spec.ExternalOracle .bits32} {tgtOracle : SliceTargetOracle}
    (hOracle : SliceOracleRel srcOracle tgtOracle)
    (snap : PulseSnapshot) (msg : String)
    (hRep : srcOracle (slicePulseRequest (.object (.tagged snap.payload snap.bound))) snap.heap snap.world =
      .panic msg) :
    pulseNext hOracle snap = .inl (.panic msg) := by
  unfold pulseNext; dsimp only
  split
  · rename_i _ h; rw [hRep] at h; cases h
  · rename_i m h; rw [hRep] at h; cases h; rfl
  · rename_i _ _ _ _ h; rw [hRep] at h; cases h

private theorem pulseNext_ok
    {srcOracle : Spec.ExternalOracle .bits32} {tgtOracle : SliceTargetOracle}
    (hOracle : SliceOracleRel srcOracle tgtOracle)
    (snap : PulseSnapshot) (resVal : Spec.Value .bits32) (h' : Spec.Heap .bits32)
    (w' : Nat) (report : Option String)
    (hRep : srcOracle (slicePulseRequest (.object (.tagged snap.payload snap.bound))) snap.heap snap.world =
      .ok resVal h' w' report) :
    ∃ next,
      pulseNext hOracle snap = .inr next ∧
      resVal = .object (.tagged next.payload next.bound) ∧
      snap.heap.size ≤ next.heap.size ∧
      next.heap = h' ∧
      next.world = w' ∧
      next.trace = snap.trace.push ⟨slicePulseName, #[.tagged snap.payload], .tagged next.payload, w', report⟩ ∧
      tgtOracle (Word32.encodeImmediate snap.payload snap.bound) snap.mem snap.world =
        .ok (Word32.encodeImmediate next.payload next.bound) next.mem
          ⟨slicePulseName, #[.tagged snap.payload], .tagged next.payload, w', report⟩ := by
  unfold pulseNext; dsimp only
  split
  · rename_i _ h; rw [hRep] at h; cases h
  · rename_i _ h; rw [hRep] at h; cases h
  · rename_i rv h'' w'' rep'' h
    rw [hRep] at h
    injection h with h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4
    have hSpec := hOracle snap.heap snap.mem snap.addrMap snap.payload snap.bound snap.world snap.heapRel
    have hEx : ∃ p' bound' mem' addrMap',
        resVal = .object (.tagged p' bound') ∧
        snap.heap.size ≤ h'.size ∧
        SpecHeapRel h' mem' addrMap' ∧
        tgtOracle (Word32.encodeImmediate snap.payload snap.bound) snap.mem snap.world =
          .ok (Word32.encodeImmediate p' bound') mem'
            ⟨slicePulseName, #[.tagged snap.payload], .tagged p', w', report⟩ := by
      simpa only [hRep] using hSpec
    have hProps := hEx.choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨_, rfl, hProps.1, hProps.2.1, rfl, rfl, rfl, hProps.2.2.2⟩

private theorem pulseNext_trace_size
    {srcOracle : Spec.ExternalOracle .bits32} {tgtOracle : SliceTargetOracle}
    {hOracle : SliceOracleRel srcOracle tgtOracle} {snap next : PulseSnapshot}
    (hNxt : pulseNext hOracle snap = .inr next) :
    next.trace.size = snap.trace.size + 1 := by
  cases hRep : srcOracle (slicePulseRequest (.object (.tagged snap.payload snap.bound))) snap.heap snap.world with
  | refuse reason => rw [pulseNext_refuse hOracle snap reason hRep] at hNxt; cases hNxt
  | panic msg => rw [pulseNext_panic hOracle snap msg hRep] at hNxt; cases hNxt
  | ok rv h' w' rep =>
      obtain ⟨next', hPN, _, _, _, _, hTr, _⟩ := pulseNext_ok hOracle snap rv h' w' rep hRep
      rw [hPN] at hNxt; injection hNxt with hEq; subst hEq
      rw [hTr, Array.size_push]

/-- Iterated `pulseLoop` trajectory starting from `snap0`. -/
private noncomputable def pulseIter
    {srcOracle : Spec.ExternalOracle .bits32} {tgtOracle : SliceTargetOracle}
    (hOracle : SliceOracleRel srcOracle tgtOracle)
    (snap0 : PulseSnapshot) : Nat → Sum (Nat × PulseSnapshot × DefinedFailure) PulseSnapshot
  | 0 => .inr snap0
  | k + 1 =>
      match pulseIter hOracle snap0 k with
      | .inl stop => .inl stop
      | .inr snap =>
          match pulseNext hOracle snap with
          | .inl fail => .inl (k, snap, fail)
          | .inr next => .inr next

/-- Source frame pushed on each `pulseLoop` call. -/
private def sourcePulseCallFrame (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload) :
    Spec.Frame .bits32 :=
  match slicePulseLoopCode with
  | .let _ (.let d2 k2) =>
      .bind
        { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .object (.tagged p bound))]
          joins := [], result := some .tobject }
        d2.fvarId .tobject k2
  | _ => .ground

/-- Source execution of ONE `pulseLoop` iteration from `.call slicePulseLoopName #[v]`:
either terminates in 3 steps with `.definedFail` or advances in 5 steps to the
next `.call slicePulseLoopName #[v']` with exact trace/world update! -/
private theorem source_pulse_one_iter
    {srcOracle : Spec.ExternalOracle .bits32} {tgtOracle : SliceTargetOracle}
    (hOracle : SliceOracleRel srcOracle tgtOracle)
    (snap : PulseSnapshot) (frames : List (Spec.Frame .bits32)) (globals : List (Name × Spec.Value .bits32)) :
    let rt : Spec.Runtime .bits32 := { heap := snap.heap, globals := globals, world := snap.world, trace := snap.trace }
    let st : Spec.State .bits32 :=
      { control := .call slicePulseLoopName #[.object (.tagged snap.payload snap.bound)]
        frames := frames, rt := rt }
    match pulseNext hOracle snap with
    | .inl fail =>
        Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st 3 =
          .inl (.definedFail snap.trace snap.world fail)
    | .inr next =>
        ∃ frame',
          Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st 5 =
            .inr { control := .call slicePulseLoopName #[.object (.tagged next.payload next.bound)]
                   frames := frame' :: frames
                   rt := { heap := next.heap, globals := globals, world := next.world, trace := next.trace } } ∧
          ∀ j, j < 5 → ∃ s,
            Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st j = .inr s ∧
            (j < 3 → s.rt.trace = snap.trace ∧ s.rt.world = snap.world) ∧
            (3 ≤ j → s.rt.trace = next.trace ∧ s.rt.world = next.world) := by
  dsimp only
  let argVal : Spec.Value .bits32 := .object (.tagged snap.payload snap.bound)
  let rt : Spec.Runtime .bits32 := { heap := snap.heap, globals := globals, world := snap.world, trace := snap.trace }
  let st : Spec.State .bits32 := { control := .call slicePulseLoopName #[argVal], frames := frames, rt := rt }
  let sc1 : Spec.Scope .bits32 := { env := [(uFVar 1, argVal)], joins := [], result := some .tobject }
  let d1 : LCNF.LetDecl .impure := match slicePulseLoopCode with | .let d _ => d | _ => default
  let k1 : Spec.Code := match slicePulseLoopCode with | .let _ k => k | _ => .unreach default
  let d2 : LCNF.LetDecl .impure := match k1 with | .let d _ => d | _ => default
  let k2 : Spec.Code := match k1 with | .let _ k => k | _ => .unreach default
  have h1 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st 1 =
      .inr { control := .code sc1 slicePulseLoopCode, frames := frames, rt := rt } := rfl
  have h2 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st 2 =
      .inr { control := .call slicePulseName #[argVal],
             frames := .bind sc1 d1.fvarId .tobject k1 :: frames, rt := rt } := by
    rw [specAtTime_succ h1]
    exact specStep_let_fap_1 srcOracle sc1 d1 k1 frames rt slicePulseName (uFVar 1) .tobject argVal rfl rfl rfl
  have hStepPulse :
      Spec.step sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
        { control := .call slicePulseName #[argVal],
          frames := .bind sc1 d1.fvarId .tobject k1 :: frames, rt := rt } =
      match srcOracle (slicePulseRequest argVal) snap.heap snap.world with
      | .ok result heap' world' report' =>
          match (do
            let checked ← Spec.checkedValue result .tobject
            Spec.ensure .fir (decide (snap.heap.size ≤ heap'.size))
            let obsArgs ← (#[argVal] : Array (Spec.Value .bits32)).mapM (Spec.observe snap.heap)
            let obsRes ← Spec.observe heap' checked
            pure (checked, { rt with heap := heap', world := world', trace := snap.trace.push ⟨slicePulseName, obsArgs, obsRes, world', report'⟩ })) with
          | .ok (checked, rtNew) =>
              .inr { control := .ret checked .owned,
                     frames := .bind sc1 d1.fvarId .tobject k1 :: frames, rt := rtNew }
          | .error .invalid => .inl (.goesWrong snap.trace)
          | .error (.failure why) => .inl (.definedFail snap.trace snap.world why)
      | .refuse r => .inl (.definedFail snap.trace snap.world (.externalRefusal slicePulseName r))
      | .panic m => .inl (.definedFail snap.trace snap.world (.panic m)) := by
    dsimp only [Spec.step, Spec.advance, Spec.invoke]
    rw [show Program.findDecl? sliceSpecModule.program slicePulseName = some sliceProgram.decls[5]! from sliceProgram_find_pulse]
    dsimp only [Spec.need, Bind.bind, Except.bind]
    have hBind : Spec.bindParams (a := .bits32) [] sliceProgram.decls[5]!.params #[argVal] =
        .ok [(uFVar 1, argVal)] := rfl
    have hTy : ImpureType.ofExpr? sliceProgram.decls[5]!.type = some .tobject := rfl
    have hInit : (sliceSpecModule.metaOf slicePulseName).initClass = .regular := by decide +kernel
    have hPub : (sliceSpecModule.metaOf slicePulseName).publicIO = true := by decide +kernel
    have hResMode : (sliceSpecModule.metaOf slicePulseName).resultMode = .owned := by decide +kernel
    have hVal : sliceProgram.decls[5]!.value =
        .extern (match sliceProgram.decls[5]!.value with | .extern a => a | _ => { entries := [] }) := rfl
    rw [hBind, hTy, hInit, hPub, hResMode, hVal]
    dsimp only [Spec.need, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
    have hParamsMap :
        sliceProgram.decls[5]!.params.mapM
          (fun p => Spec.need (([(uFVar 1, argVal)] : List (FVarId × Spec.Value .bits32)).lookup p.fvarId)) =
        .ok #[argVal] :=
      array_mapM_singleton _ _ _ rfl
    rw [show (sliceProgram.decls[5]!.params.mapM _) = .ok #[argVal] from hParamsMap]
    dsimp only [Bind.bind, Except.bind, Spec.external]
    have hNotPanic : Spec.isPanicCore slicePulseName
        (match sliceProgram.decls[5]!.value with | .extern a => a | _ => { entries := [] }) = false := by
      decide +kernel
    rw [hNotPanic]
    simp only [show (!#[argVal].isEmpty) = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      pure, Except.pure]
    rw [show ({ name := slicePulseName, params := sliceProgram.decls[5]!.params, result := ImpureType.tobject, args := #[argVal], publicIO := true, attr := match sliceProgram.decls[5]!.value with | .extern a => a | _ => { entries := [] }, resultMode := .owned } : Spec.Request .bits32) = slicePulseRequest argVal from rfl]
    dsimp only [rt]
    cases srcOracle (slicePulseRequest argVal) snap.heap snap.world with
    | refuse r => rfl
    | panic m => rfl
    | ok result heap' world' report' =>
        dsimp only [Bind.bind, Except.bind, pure, Except.pure]
        cases hChk : Spec.checkedValue result .tobject with
        | error e => cases e <;> rfl
        | ok checked =>
            dsimp only
            by_cases hLe : snap.heap.size ≤ heap'.size
            · simp only [decide_eq_true hLe, Spec.ensure, ↓reduceIte]
              cases hObsA : (#[argVal] : Array (Spec.Value .bits32)).mapM (Spec.observe snap.heap) with
              | error e => cases e <;> rfl
              | ok oa =>
                  dsimp only
                  cases hObsR : Spec.observe heap' checked with
                  | error e => cases e <;> rfl
                  | ok or_ => rfl
            · simp only [decide_eq_false hLe, Spec.ensure, Bool.false_eq_true, ↓reduceIte]
  cases hRep : srcOracle (slicePulseRequest argVal) snap.heap snap.world with
  | refuse reason =>
      rw [pulseNext_refuse hOracle snap reason hRep]; dsimp only
      rw [specAtTime_succ h2, hStepPulse, hRep]
  | panic msg =>
      rw [pulseNext_panic hOracle snap msg hRep]; dsimp only
      rw [specAtTime_succ h2, hStepPulse, hRep]
  | ok resVal h' w' report =>
      obtain ⟨next, hPN, hResEq, hSizeLe, hHeapEq, hWorldEq, hTraceEq, _⟩ :=
        pulseNext_ok hOracle snap resVal h' w' report hRep
      rw [hPN]
      dsimp only
      let ev : Spec.Event .bits32 := ⟨slicePulseName, #[.tagged snap.payload], .tagged next.payload, w', report⟩
      let rt' : Spec.Runtime .bits32 := { heap := next.heap, globals := globals, world := next.world, trace := next.trace }
      let resV : Spec.Value .bits32 := .object (.tagged next.payload next.bound)
      have h3 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st 3 =
          .inr { control := .ret resV .owned,
                 frames := .bind sc1 d1.fvarId .tobject k1 :: frames, rt := rt' } := by
        rw [specAtTime_succ h2, hStepPulse, hRep, hResEq]
        have hChkRes : Spec.checkedValue resV .tobject = .ok resV := rfl
        have hSizeLe' : snap.heap.size ≤ h'.size := hHeapEq ▸ hSizeLe
        have hDec : decide (snap.heap.size ≤ h'.size) = true := decide_eq_true hSizeLe'
        have hObsArg : Spec.observe snap.heap argVal = .ok (.tagged snap.payload) := by
          simp [Spec.observe, Spec.observeAt, argVal]
        have hArgsMap : (#[argVal] : Array (Spec.Value .bits32)).mapM (Spec.observe snap.heap) =
            .ok #[.tagged snap.payload] := array_mapM_singleton _ _ _ hObsArg
        have hObsRes : Spec.observe h' resV = .ok (.tagged next.payload) := by
          simp [Spec.observe, Spec.observeAt, resV]
        change (match do
            let checked ← Spec.checkedValue resV .tobject
            Spec.ensure .fir (decide (snap.heap.size ≤ h'.size))
            let obsArgs ← (#[argVal] : Array (Spec.Value .bits32)).mapM (Spec.observe snap.heap)
            let obsRes ← Spec.observe h' checked
            pure (checked, { rt with heap := h', world := w', trace := snap.trace.push ⟨slicePulseName, obsArgs, obsRes, w', report⟩ }) with
          | Except.ok (checked, rtNew) =>
              Sum.inr ({ control := .ret checked .owned,
                         frames := .bind sc1 d1.fvarId .tobject k1 :: frames, rt := rtNew } : Spec.State .bits32)
          | Except.error Spec.Fault.invalid => Sum.inl (Behavior.goesWrong snap.trace)
          | Except.error (Spec.Fault.failure why) => Sum.inl (Behavior.definedFail snap.trace snap.world why)) = _
        rw [hChkRes]; dsimp only [Bind.bind, Except.bind]
        rw [hDec]; dsimp only [Spec.ensure, Bind.bind, Except.bind]
        rw [hArgsMap]; dsimp only [Bind.bind, Except.bind]
        rw [hObsRes]; dsimp only [Bind.bind, Except.bind, pure, Except.pure]
        simp [rt', rt, hHeapEq, hWorldEq, hTraceEq]
      let sc2 : Spec.Scope .bits32 := { sc1 with env := (d1.fvarId, resV) :: sc1.env }
      have h4 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st 4 =
          .inr { control := .code sc2 k1, frames := frames, rt := rt' } := by
        rw [Spec.atTime, h3]; rfl
      have h5 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st 5 =
          .inr { control := .call slicePulseLoopName #[resV],
                 frames := .bind sc2 d2.fvarId .tobject k2 :: frames, rt := rt' } := by
        rw [specAtTime_succ h4]
        exact specStep_let_fap_1 srcOracle sc2 d2 k2 frames rt' slicePulseLoopName (uFVar 2) .tobject resV rfl rfl rfl
      refine ⟨.bind sc2 d2.fvarId .tobject k2, h5, ?_⟩
      intro j hj
      have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl
      · exact ⟨st, rfl, fun _ => ⟨rfl, rfl⟩, by omega⟩
      · exact ⟨_, h1, fun _ => ⟨rfl, rfl⟩, by omega⟩
      · exact ⟨_, h2, fun _ => ⟨rfl, rfl⟩, by omega⟩
      · exact ⟨_, h3, by omega, fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨_, h4, by omega, fun _ => ⟨rfl, rfl⟩⟩

/-- Target execution of ONE `pulseLoop` iteration from entering `func 10` (`pulseLoop`):
either halts in 2 steps with `.definedFail` or advances in 5 steps to the next
`func 10` entry with the exact updated `(mem', world', trace')`! -/
private theorem target_pulse_one_iter
    {srcOracle : Spec.ExternalOracle .bits32} {tgtOracle : SliceTargetOracle}
    (hOracle : SliceOracleRel srcOracle tgtOracle)
    (snap : PulseSnapshot) (frames : List StructuredWasmFrame) (n0 : Nat) :
    let w := Word32.encodeImmediate snap.payload snap.bound
    let store : Wasm.Store SliceHostState :=
      { globals := { globals := [] }
        mem := { pages := 0, bytes := fun _ => 0 }
        host := { mem := snap.mem, world := snap.world, trace := snap.trace, lastTrap? := none } }
    let st : StructuredWasmState SliceHostState :=
      ⟨store,
       .running { params := [.i32 (UInt32.ofNat w.value)], locals := [.i32 0, .i32 0], values := [] }
         sliceExpectedWasm.funcs[4]!.body,
       frames⟩
    match pulseNext hOracle snap with
    | .inl fail =>
        ∃ s1,
          sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n0 st = .inr s1 ∧
          sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) (n0 + 1) s1 =
            .inl (.definedFail snap.trace snap.world fail)
    | .inr next =>
        let w' := Word32.encodeImmediate next.payload next.bound
        let store' : Wasm.Store SliceHostState :=
          { globals := { globals := [] }
            mem := { pages := 0, bytes := fun _ => 0 }
            host := { mem := next.mem, world := next.world, trace := next.trace, lastTrap? := none } }
        ∃ s1 s2 s3 s4 frame',
          sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n0 st = .inr s1 ∧
          s1.store.host.trace = snap.trace ∧ s1.store.host.world = snap.world ∧
          sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) (n0 + 1) s1 = .inr s2 ∧
          s2.store.host.trace = next.trace ∧ s2.store.host.world = next.world ∧
          sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) (n0 + 2) s2 = .inr s3 ∧
          s3.store.host.trace = next.trace ∧ s3.store.host.world = next.world ∧
          sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) (n0 + 3) s3 = .inr s4 ∧
          s4.store.host.trace = next.trace ∧ s4.store.host.world = next.world ∧
          sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) (n0 + 4) s4 =
            .inr ⟨store',
                  .running { params := [.i32 (UInt32.ofNat w'.value)], locals := [.i32 0, .i32 0], values := [] }
                    sliceExpectedWasm.funcs[4]!.body,
                  frame' :: frames⟩ := by
  dsimp only
  let w := Word32.encodeImmediate snap.payload snap.bound
  let store : Wasm.Store SliceHostState :=
    { globals := { globals := [] }
      mem := { pages := 0, bytes := fun _ => 0 }
      host := { mem := snap.mem, world := snap.world, trace := snap.trace, lastTrap? := none } }
  let st : StructuredWasmState SliceHostState :=
    ⟨store,
     .running { params := [.i32 (UInt32.ofNat w.value)], locals := [.i32 0, .i32 0], values := [] }
       sliceExpectedWasm.funcs[4]!.body,
     frames⟩
  let s1 : StructuredWasmState SliceHostState :=
    ⟨store,
     .running { params := [.i32 (UInt32.ofNat w.value)], locals := [.i32 0, .i32 0],
                values := [.i32 (UInt32.ofNat w.value)] }
       [.call 5, .localSet 1, .localGet 1, .call 10, .localSet 2, .localGet 2, .ret],
     frames⟩
  have hStep0 : sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) n0 st = .inr s1 :=
    targetStep_localGet tgtOracle n0 store _ 0 (.i32 (UInt32.ofNat w.value)) _ frames rfl
  have hSpec := hOracle snap.heap snap.mem snap.addrMap snap.payload snap.bound snap.world snap.heapRel
  cases hRep : srcOracle (slicePulseRequest (.object (.tagged snap.payload snap.bound))) snap.heap snap.world with
  | refuse reason =>
      rw [pulseNext_refuse hOracle snap reason hRep]
      have hTgt : tgtOracle w snap.mem snap.world = .refuse reason := by
        simpa only [hRep] using hSpec
      refine ⟨s1, hStep0, ?_⟩
      exact targetStep_call_pulse_refuse tgtOracle (n0 + 1) store _ _ frames w [] reason rfl hTgt
  | panic msg =>
      rw [pulseNext_panic hOracle snap msg hRep]
      have hTgt : tgtOracle w snap.mem snap.world = .panic msg := by
        simpa only [hRep] using hSpec
      refine ⟨s1, hStep0, ?_⟩
      exact targetStep_call_pulse_panic tgtOracle (n0 + 1) store _ _ frames w [] msg rfl hTgt
  | ok resVal h' w' report =>
      obtain ⟨next, hPN, _, _, _, hWorldEq, hTraceEq, hTgt⟩ :=
        pulseNext_ok hOracle snap resVal h' w' report hRep
      rw [hPN]
      dsimp only
      let w'Word := Word32.encodeImmediate next.payload next.bound
      let ev : Spec.Event .bits32 := ⟨slicePulseName, #[.tagged snap.payload], .tagged next.payload, w', report⟩
      let store' : Wasm.Store SliceHostState :=
        { globals := { globals := [] }
          mem := { pages := 0, bytes := fun _ => 0 }
          host := { mem := next.mem, world := next.world, trace := next.trace, lastTrap? := none } }
      let s2 : StructuredWasmState SliceHostState :=
        ⟨store',
         .running { params := [.i32 (UInt32.ofNat w.value)], locals := [.i32 0, .i32 0],
                    values := [.i32 (UInt32.ofNat w'Word.value)] }
           [.localSet 1, .localGet 1, .call 10, .localSet 2, .localGet 2, .ret],
         frames⟩
      let s3 : StructuredWasmState SliceHostState :=
        ⟨store',
         .running { params := [.i32 (UInt32.ofNat w.value)],
                    locals := [.i32 (UInt32.ofNat w'Word.value), .i32 0],
                    values := [] }
           [.localGet 1, .call 10, .localSet 2, .localGet 2, .ret],
         frames⟩
      let s4 : StructuredWasmState SliceHostState :=
        ⟨store',
         .running { params := [.i32 (UInt32.ofNat w.value)],
                    locals := [.i32 (UInt32.ofNat w'Word.value), .i32 0],
                    values := [.i32 (UInt32.ofNat w'Word.value)] }
           [.call 10, .localSet 2, .localGet 2, .ret],
         frames⟩
      have hStep1 : sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) (n0 + 1) s1 = .inr s2 := by
        have h1 := targetStep_call_pulse_ok tgtOracle (n0 + 1) store
          { params := [.i32 (UInt32.ofNat w.value)], locals := [.i32 0, .i32 0],
            values := [.i32 (UInt32.ofNat w.value)] }
          [.localSet 1, .localGet 1, .call 10, .localSet 2, .localGet 2, .ret]
          frames w w'Word [] next.mem ev rfl hTgt
        simpa only [s1, s2, store', ev, hWorldEq, hTraceEq] using h1
      have hStep2 : sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) (n0 + 2) s2 = .inr s3 := by
        dsimp only [s2, s3]
        exact targetStep_localSet tgtOracle (n0 + 2) store'
          { params := [.i32 (UInt32.ofNat w.value)], locals := [.i32 0, .i32 0],
            values := [.i32 (UInt32.ofNat w'Word.value)] }
          { params := [.i32 (UInt32.ofNat w.value)],
            locals := [.i32 (UInt32.ofNat w'Word.value), .i32 0],
            values := [.i32 (UInt32.ofNat w'Word.value)] }
          1 (.i32 (UInt32.ofNat w'Word.value)) [] _ frames rfl rfl
      have hStep3 : sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) (n0 + 3) s3 = .inr s4 := by
        dsimp only [s3, s4]
        exact targetStep_localGet tgtOracle (n0 + 3) store' _ 1 (.i32 (UInt32.ofNat w'Word.value)) _ frames rfl
      have hStep4 : sliceTargetStep sliceExpectedWasm (sliceHostEnv tgtOracle) (n0 + 4) s4 =
          .inr ⟨store',
                .running { params := [.i32 (UInt32.ofNat w'Word.value)], locals := [.i32 0, .i32 0], values := [] }
                  sliceExpectedWasm.funcs[4]!.body,
                .call 1 []
                  { params := [.i32 (UInt32.ofNat w.value)],
                    locals := [.i32 (UInt32.ofNat w'Word.value), .i32 0],
                    values := [.i32 (UInt32.ofNat w'Word.value)] }
                  [.localSet 2, .localGet 2, .ret] :: frames⟩ := by
        dsimp only [s4]
        exact targetStep_call_func10 tgtOracle (n0 + 4) store' _ (.i32 (UInt32.ofNat w'Word.value)) _ frames rfl
      exact ⟨s1, s2, s3, s4, _, hStep0, rfl, rfl, hStep1, rfl, rfl, hStep2, rfl, rfl, hStep3, rfl, rfl, hStep4⟩

private theorem specAtTime_add {a : WordSize} {m : Spec.Module} {policy : Spec.ExclusivityPolicy a}
    {oracle : Spec.ExternalOracle a} {st mid : Spec.State a} {n k : Nat}
    (h1 : Spec.atTime m policy oracle st n = .inr mid) :
    Spec.atTime m policy oracle st (n + k) = Spec.atTime m policy oracle mid k := by
  induction k with
  | zero => exact h1
  | succ k ih =>
      rw [← Nat.add_assoc, Spec.atTime, ih, Spec.atTime]

/-- Unified Mode 2 (`SliceMode.reactive`) theorem: for ANY related deterministic
oracle pair `(srcOracle, tgtOracle)`, EITHER both halt with the exact same
`.definedFail trace world fail` (external refusal or panic), OR both diverge
reactively emitting the exact same infinite public event stream `.reacts events`! -/
theorem slice_mode2_simulation
    {srcOracle : Spec.ExternalOracle .bits32} {tgtOracle : SliceTargetOracle}
    (hOracle : SliceOracleRel srcOracle tgtOracle)
    {h : Spec.Heap .bits32} {mem : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h mem addrMap)
    (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload) (world : Nat) :
    let rt : Spec.Runtime .bits32 := { heap := h, globals := [], world := world, trace := #[] }
    let w := Word32.encodeImmediate p bound
    let input : SliceSourceInput := ⟨2, .object (.tagged p bound), rt⟩
    let init : SliceTargetInit := ⟨2, w, mem, world⟩
    (∃ trace wFin fail,
      SliceSourceBehaves srcOracle input (.definedFail trace wFin fail) ∧
      SliceTargetBehaves tgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
        (.definedFail trace wFin fail)) ∨
    (∃ events : Nat → Spec.Event .bits32,
      (∀ i, (events i).name = slicePulseName) ∧
      SliceSourceBehaves srcOracle input (.reacts events) ∧
      SliceTargetBehaves tgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
        (.reacts events)) := by
  dsimp only
  let rt0 : Spec.Runtime .bits32 := { heap := h, globals := [], world := world, trace := #[] }
  let w0 := Word32.encodeImmediate p bound
  let input : SliceSourceInput := ⟨2, .object (.tagged p bound), rt0⟩
  let init : SliceTargetInit := ⟨2, w0, mem, world⟩
  let snap0 : PulseSnapshot :=
    { payload := p, bound := bound, heap := h, mem := mem, addrMap := addrMap,
      world := world, trace := #[], heapRel := hRel,
      traceAllPulse := fun _ hi => by simp at hi }
  -- Source reaches `call pulseLoop #[v]` at step 4
  let sEntry0 := Spec.start sliceSpecModule sliceEntryName #[.scalar (.uint8 2), .object (.tagged p bound)] rt0
  let sEntryFrame : Spec.Frame .bits32 :=
    match sliceEntryArm2 with
    | .let d k =>
        .bind { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .scalar (.uint8 2))],
                joins := [], result := some .tobject } d.fvarId .tobject k
    | _ => .ground
  have hSrc3 :
      Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle sEntry0 3 =
      .inr { control := .code
               { env := [(uFVar 2, .object (.tagged p bound)), (uFVar 1, .scalar (.uint8 2))]
                 joins := [], result := some .tobject }
               sliceEntryArm2
             frames := [], rt := rt0 } := rfl
  have hSrcEntry :
      Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle sEntry0 4 =
      .inr { control := .call slicePulseLoopName #[.object (.tagged p bound)],
             frames := [sEntryFrame], rt := rt0 } := by
    rw [specAtTime_succ hSrc3]
    let d : LCNF.LetDecl .impure := match sliceEntryArm2 with | .let d _ => d | _ => default
    let k : Spec.Code := match sliceEntryArm2 with | .let _ k => k | _ => .unreach default
    exact specStep_let_fap_1 srcOracle _ d k [] rt0
      slicePulseLoopName (uFVar 2) .tobject (.object (.tagged p bound)) rfl rfl rfl
  -- Target reaches `func 10` (`pulseLoop`) at step 14
  let tEntryFrames : List StructuredWasmFrame :=
    [ .call 1 []
        { params := [.i32 2, .i32 (UInt32.ofNat w0.value)]
          locals := [.i32 0, .i32 0, .i32 0, .i32 0]
          values := [.i32 (UInt32.ofNat w0.value)] }
        [.localSet 5, .localGet 5, .ret],
      .label 0 [] [],
      .label 0 [] [],
      .label 0 [] [.unreachable] ]
  have hTgtEntry :
      targetAtTime tgtOracle (sliceTargetStart init) 14 =
      .inr ⟨sliceInitialStore mem world,
            .running { params := [.i32 (UInt32.ofNat w0.value)], locals := [.i32 0, .i32 0], values := [] }
              sliceExpectedWasm.funcs[4]!.body,
            tEntryFrames⟩ := by
    let ts0 := sliceTargetStart init
    have t0 : targetAtTime tgtOracle ts0 0 =
        .inr ⟨sliceInitialStore mem world,
          .running
            { params := [.i32 2, .i32 (UInt32.ofNat w0.value)]
              locals := [.i32 0, .i32 0, .i32 0, .i32 0], values := [] }
            sliceExpectedWasm.funcs[0]!.body, []⟩ := rfl
    have t1 := (targetAtTime_succ tgtOracle ts0 _ 0 t0).trans (targetStep_localGet tgtOracle 0 _ _ 0 _ _ _ rfl)
    have t2 := (targetAtTime_succ tgtOracle ts0 _ 1 t1).trans (targetStep_const tgtOracle 1 _ _ _ _ _)
    have t3 := (targetAtTime_succ tgtOracle ts0 _ 2 t2).trans (targetStep_eq tgtOracle 2 _ _ 2 0 [] _ _ rfl)
    have t4 := (targetAtTime_succ tgtOracle ts0 _ 3 t3).trans (targetStep_iff_zero tgtOracle 3 _ _ [] _ _ _ _ rfl)
    have t5 := (targetAtTime_succ tgtOracle ts0 _ 4 t4).trans (targetStep_localGet tgtOracle 4 _ _ 0 _ _ _ rfl)
    have t6 := (targetAtTime_succ tgtOracle ts0 _ 5 t5).trans (targetStep_const tgtOracle 5 _ _ _ _ _)
    have t7 := (targetAtTime_succ tgtOracle ts0 _ 6 t6).trans (targetStep_eq tgtOracle 6 _ _ 2 1 [] _ _ rfl)
    have t8 := (targetAtTime_succ tgtOracle ts0 _ 7 t7).trans (targetStep_iff_zero tgtOracle 7 _ _ [] _ _ _ _ rfl)
    have t9 := (targetAtTime_succ tgtOracle ts0 _ 8 t8).trans (targetStep_localGet tgtOracle 8 _ _ 0 _ _ _ rfl)
    have t10 := (targetAtTime_succ tgtOracle ts0 _ 9 t9).trans (targetStep_const tgtOracle 9 _ _ _ _ _)
    have t11 := (targetAtTime_succ tgtOracle ts0 _ 10 t10).trans (targetStep_eq tgtOracle 10 _ _ 2 2 [] _ _ rfl)
    have t12 := (targetAtTime_succ tgtOracle ts0 _ 11 t11).trans (targetStep_iff_one tgtOracle 11 _ _ [] _ _ _ _ rfl)
    have t13 := (targetAtTime_succ tgtOracle ts0 _ 12 t12).trans (targetStep_localGet tgtOracle 12 _ _ 1 _ _ _ rfl)
    exact (targetAtTime_succ tgtOracle ts0 _ 13 t13).trans (targetStep_call_func10 tgtOracle 13 _ _ _ _ _ rfl)
  -- Induction invariant: for every `k` where `pulseIter k = .inr snap`, both sides
  -- reach `snap` cleanly at steps `4 + 5 * k` (source) and `14 + 5 * k` (target)!
  have hIterReach : ∀ k snap,
      pulseIter hOracle snap0 k = .inr snap →
      (∃ sFrames, Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle sEntry0 (4 + 5 * k) =
        .inr { control := .call slicePulseLoopName #[.object (.tagged snap.payload snap.bound)],
               frames := sFrames,
               rt := { heap := snap.heap, globals := [], world := snap.world, trace := snap.trace } }) ∧
      (∃ tFrames, targetAtTime tgtOracle (sliceTargetStart init) (14 + 5 * k) =
        .inr ⟨{ globals := { globals := [] }
                mem := { pages := 0, bytes := fun _ => 0 }
                host := { mem := snap.mem, world := snap.world, trace := snap.trace, lastTrap? := none } },
              .running { params := [.i32 (UInt32.ofNat (Word32.encodeImmediate snap.payload snap.bound).value)],
                         locals := [.i32 0, .i32 0], values := [] }
                sliceExpectedWasm.funcs[4]!.body,
              tFrames⟩) ∧
      snap.trace.size = k := by
    intro k
    induction k with
    | zero =>
        intro snap hEq
        simp only [pulseIter, Sum.inr.injEq] at hEq
        subst hEq
        exact ⟨⟨[sEntryFrame], hSrcEntry⟩, ⟨tEntryFrames, hTgtEntry⟩, rfl⟩
    | succ k ih =>
        intro snap hEq
        unfold pulseIter at hEq
        cases hPrev : pulseIter hOracle snap0 k with
        | inl _ => rw [hPrev] at hEq; cases hEq
        | inr prevSnap =>
            rw [hPrev] at hEq
            obtain ⟨⟨sFrames, hSrcK⟩, ⟨tFrames, hTgtK⟩, hSzK⟩ := ih prevSnap hPrev
            dsimp only at hEq
            cases hNxt : pulseNext hOracle prevSnap with
            | inl _ => rw [hNxt] at hEq; cases hEq
            | inr nextSnap =>
                rw [hNxt] at hEq
                injection hEq with hEq'; subst hEq'
                have hSrcStep := source_pulse_one_iter hOracle prevSnap sFrames []
                rw [hNxt] at hSrcStep
                obtain ⟨sFrame', hSrc5, _⟩ := hSrcStep
                have hTgtStep := target_pulse_one_iter hOracle prevSnap tFrames (14 + 5 * k)
                rw [hNxt] at hTgtStep
                obtain ⟨s1, s2, s3, s4, tFrame', hs0, _, _, hs1, _, _, hs2, _, _, hs3, _, _, hs4⟩ := hTgtStep
                have hSrcNext :
                    Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle sEntry0 (4 + 5 * (k + 1)) =
                    .inr { control := .call slicePulseLoopName #[.object (.tagged nextSnap.payload nextSnap.bound)],
                           frames := sFrame' :: sFrames,
                           rt := { heap := nextSnap.heap, globals := [], world := nextSnap.world, trace := nextSnap.trace } } := by
                  rw [show 4 + 5 * (k + 1) = (4 + 5 * k) + 5 by omega, specAtTime_add hSrcK]
                  exact hSrc5
                have hTgtNext :
                    targetAtTime tgtOracle (sliceTargetStart init) (14 + 5 * (k + 1)) =
                    .inr ⟨{ globals := { globals := [] }
                            mem := { pages := 0, bytes := fun _ => 0 }
                            host := { mem := nextSnap.mem, world := nextSnap.world, trace := nextSnap.trace, lastTrap? := none } },
                          .running { params := [.i32 (UInt32.ofNat (Word32.encodeImmediate nextSnap.payload nextSnap.bound).value)],
                                     locals := [.i32 0, .i32 0], values := [] }
                            sliceExpectedWasm.funcs[4]!.body,
                          tFrame' :: tFrames⟩ := by
                  have hT1 : targetAtTime tgtOracle (sliceTargetStart init) (14 + 5 * k + 1) = .inr s1 := by
                    rw [targetAtTime_succ_eq, hTgtK]; exact hs0
                  have hT2 : targetAtTime tgtOracle (sliceTargetStart init) (14 + 5 * k + 2) = .inr s2 := by
                    rw [targetAtTime_succ_eq, hT1]; exact hs1
                  have hT3 : targetAtTime tgtOracle (sliceTargetStart init) (14 + 5 * k + 3) = .inr s3 := by
                    rw [targetAtTime_succ_eq, hT2]; exact hs2
                  have hT4 : targetAtTime tgtOracle (sliceTargetStart init) (14 + 5 * k + 4) = .inr s4 := by
                    rw [targetAtTime_succ_eq, hT3]; exact hs3
                  rw [show 14 + 5 * (k + 1) = (14 + 5 * k + 4) + 1 by omega,
                    targetAtTime_succ_eq, hT4]
                  exact hs4
                have hSzNext : nextSnap.trace.size = k + 1 := by
                  rw [pulseNext_trace_size hNxt, hSzK]
                exact ⟨⟨sFrame' :: sFrames, hSrcNext⟩, ⟨tFrame' :: tFrames, hTgtNext⟩, hSzNext⟩
  -- Dichotomy: either some iteration stops with refusal/panic, or all iterations continue forever!
  by_cases hStops : ∃ k stop, pulseIter hOracle snap0 k = .inl stop
  · left
    -- Find the stopping iteration `(k, snap, fail)`
    obtain ⟨m, ⟨k, snap, fail⟩, hStopM⟩ := hStops
    -- By induction on `m`, extract `pulseIter k = .inr snap ∧ pulseNext snap = .inl fail`
    have hExtract : ∀ m k snap fail,
        pulseIter hOracle snap0 m = .inl (k, snap, fail) →
        pulseIter hOracle snap0 k = .inr snap ∧ pulseNext hOracle snap = .inl fail := by
      intro m
      induction m with
      | zero => intro _ _ _ h; simp [pulseIter] at h
      | succ m ih =>
          intro k snap fail h
          unfold pulseIter at h
          cases hPrev : pulseIter hOracle snap0 m with
          | inl stop =>
              rw [hPrev] at h; injection h with hEq; subst hEq
              exact ih k snap fail hPrev
          | inr prevSnap =>
              rw [hPrev] at h
              dsimp only at h
              cases hNxt : pulseNext hOracle prevSnap with
              | inr _ => rw [hNxt] at h; cases h
              | inl f =>
                  rw [hNxt] at h
                  injection h with hEq
                  cases hEq
                  exact ⟨hPrev, hNxt⟩
    obtain ⟨hIterK, hFailK⟩ := hExtract m k snap fail hStopM
    obtain ⟨⟨sFrames, hSrcK⟩, ⟨tFrames, hTgtK⟩, _⟩ := hIterReach k snap hIterK
    have hSrcStep := source_pulse_one_iter hOracle snap sFrames []
    rw [hFailK] at hSrcStep
    have hSrcFail : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle sEntry0 (4 + 5 * k + 3) =
        .inl (.definedFail snap.trace snap.world fail) := by
      rw [specAtTime_add hSrcK]
      exact hSrcStep
    have hTgtStep := target_pulse_one_iter hOracle snap tFrames (14 + 5 * k)
    rw [hFailK] at hTgtStep
    obtain ⟨s1, hs0, hs1⟩ := hTgtStep
    have hTgtFail : targetAtTime tgtOracle (sliceTargetStart init) (14 + 5 * k + 2) =
        .inl (.definedFail snap.trace snap.world fail) := by
      have hT1 : targetAtTime tgtOracle (sliceTargetStart init) (14 + 5 * k + 1) = .inr s1 := by
        rw [targetAtTime_succ_eq, hTgtK]; exact hs0
      rw [targetAtTime_succ_eq, hT1]; exact hs1
    refine ⟨snap.trace, snap.world, fail, ?_, (sliceTargetBehaves_compiled ..).mpr (.finite hTgtFail)⟩
    refine ⟨rfl, .definedFail snap.trace snap.world fail, .finite hSrcFail, ?_⟩
    simp only [Spec.publicBehavior]
    rw [sliceSpec_publicTrace_allPulse snap.trace snap.traceAllPulse]
  · right
    -- Every iteration `k` succeeds!
    have hLiveIter : ∀ k, ∃ snap, pulseIter hOracle snap0 k = .inr snap := by
      intro k
      cases hK : pulseIter hOracle snap0 k with
      | inl stop => exact False.elim (hStops ⟨k, stop, hK⟩)
      | inr snap => exact ⟨snap, rfl⟩
    let snapAt (k : Nat) : PulseSnapshot := (hLiveIter k).choose
    have hSnapSpec (k : Nat) : pulseIter hOracle snap0 k = .inr (snapAt k) := (hLiveIter k).choose_spec
    have hStepSnap (k : Nat) : pulseNext hOracle (snapAt k) = .inr (snapAt (k + 1)) := by
      have hNext := hSnapSpec (k + 1)
      unfold pulseIter at hNext
      rw [hSnapSpec k] at hNext
      dsimp only at hNext
      cases hN : pulseNext hOracle (snapAt k) with
      | inl _ => rw [hN] at hNext; cases hNext
      | inr s => rw [hN] at hNext; injection hNext with hEq; rw [hEq]
    -- Show both source and target NEVER halt at any time `n`!
    have hSrcNeverStops : ∀ n, ∃ s,
        Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle sEntry0 n = .inr s := by
      intro n
      by_cases hn : n < 4
      · have hCases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hCases with rfl | rfl | rfl | rfl
        · exact ⟨sEntry0, rfl⟩
        · exact ⟨_, specStep_init_to_call srcOracle 2 (.object (.tagged p bound)) rt0⟩
        · have hSrc1 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle sEntry0 1 = _ :=
            specStep_init_to_call srcOracle 2 (.object (.tagged p bound)) rt0
          exact ⟨_, (specAtTime_succ hSrc1).trans (specStep_invoke_entry srcOracle 2 p bound rt0)⟩
        · exact ⟨_, hSrc3⟩
      · let k := (n - 4) / 5
        let j := (n - 4) % 5
        obtain ⟨⟨sFrames, hSrcK⟩, _, _⟩ := hIterReach k (snapAt k) (hSnapSpec k)
        have hOne := source_pulse_one_iter hOracle (snapAt k) sFrames []
        rw [hStepSnap k] at hOne
        obtain ⟨_, _, hMid⟩ := hOne
        obtain ⟨s, hs, _⟩ := hMid j (Nat.mod_lt _ (by decide))
        refine ⟨s, ?_⟩
        rw [show n = (4 + 5 * k) + j by omega, specAtTime_add hSrcK]
        exact hs
    have hTgtNeverStops : ∀ n, ∃ s,
        targetAtTime tgtOracle (sliceTargetStart init) n = .inr s := by
      intro n
      by_cases hn : n < 14
      · have hC : ∀ m, m ≤ 14 → ∃ s, targetAtTime tgtOracle (sliceTargetStart init) m = .inr s := by
          intro m hm
          cases hM : targetAtTime tgtOracle (sliceTargetStart init) m with
          | inr s => exact ⟨s, rfl⟩
          | inl b =>
              have h14 := targetStopped hM hm
              rw [hTgtEntry] at h14
              cases h14
        exact hC n (by omega)
      · let k := (n - 14) / 5
        let j := (n - 14) % 5
        obtain ⟨_, ⟨tFrames, hTgtK⟩, _⟩ := hIterReach k (snapAt k) (hSnapSpec k)
        have hOne := target_pulse_one_iter hOracle (snapAt k) tFrames (14 + 5 * k)
        rw [hStepSnap k] at hOne
        obtain ⟨s1, s2, s3, s4, _, hs0, _, _, hs1, _, _, hs2, _, _, hs3, _, _, _⟩ := hOne
        have hT1 := (targetAtTime_succ tgtOracle (sliceTargetStart init) _ (14 + 5 * k) hTgtK).trans hs0
        have hT2 := (targetAtTime_succ tgtOracle (sliceTargetStart init) _ (14 + 5 * k + 1) hT1).trans hs1
        have hT3 := (targetAtTime_succ tgtOracle (sliceTargetStart init) _ (14 + 5 * k + 2) hT2).trans hs2
        have hT4 := (targetAtTime_succ tgtOracle (sliceTargetStart init) _ (14 + 5 * k + 3) hT3).trans hs3
        have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        have hEqN : n = 14 + 5 * k + j := by omega
        rw [hEqN]
        rcases hCases with hj | hj | hj | hj | hj <;> rw [hj]
        · exact ⟨_, by simpa using hTgtK⟩
        · exact ⟨s1, hT1⟩
        · exact ⟨s2, hT2⟩
        · exact ⟨s3, hT3⟩
        · exact ⟨s4, hT4⟩
    -- Construct the exact source and target infinite paths!
    let sPath (n : Nat) := (hSrcNeverStops n).choose
    have hsPathSpec (n : Nat) : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle sEntry0 n = .inr (sPath n) :=
      (hSrcNeverStops n).choose_spec
    have hsPath : Spec.Path sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle sEntry0 sPath := by
      refine ⟨Sum.inr.inj ((hsPathSpec 0).symm.trans rfl), fun n => ?_⟩
      have hNext := hsPathSpec (n + 1)
      rw [Spec.atTime, hsPathSpec n] at hNext
      exact hNext
    let tPath (n : Nat) := (hTgtNeverStops n).choose
    have htPathSpec (n : Nat) : targetAtTime tgtOracle (sliceTargetStart init) n = .inr (tPath n) :=
      (hTgtNeverStops n).choose_spec
    have htPath : TargetPath tgtOracle (sliceTargetStart init) tPath := by
      refine ⟨Sum.inr.inj ((htPathSpec 0).symm.trans rfl), fun n => ?_⟩
      have hNext := htPathSpec (n + 1)
      rw [targetAtTime_succ_eq, htPathSpec n] at hNext
      exact hNext
    -- Define the exact common stream `events i := (snapAt (i + 1)).trace[i]`!
    have hSzSnap (k : Nat) : (snapAt k).trace.size = k :=
      (hIterReach k (snapAt k) (hSnapSpec k)).2.2
    let events (i : Nat) : Spec.Event .bits32 :=
      (snapAt (i + 1)).trace[i]'(by rw [hSzSnap]; omega)
    have hEventsAllPulse : ∀ i, (events i).name = slicePulseName :=
      fun i => (snapAt (i + 1)).traceAllPulse i (by rw [hSzSnap]; omega)
    have hSrcAtK (k : Nat) : (sPath (4 + 5 * k)).rt.trace = (snapAt k).trace := by
      obtain ⟨⟨sFrames, hSrcK⟩, _, _⟩ := hIterReach k (snapAt k) (hSnapSpec k)
      have hEq : sPath (4 + 5 * k) = _ := Sum.inr.inj ((hsPathSpec (4 + 5 * k)).symm.trans hSrcK)
      rw [hEq]
    have hTgtAtK (k : Nat) : (tPath (14 + 5 * k)).store.host.trace = (snapAt k).trace := by
      obtain ⟨_, ⟨tFrames, hTgtK⟩, _⟩ := hIterReach k (snapAt k) (hSnapSpec k)
      have hEq : tPath (14 + 5 * k) = _ := Sum.inr.inj ((htPathSpec (14 + 5 * k)).symm.trans hTgtK)
      rw [hEq]
    have hSrcEmits : Spec.Emits sPath events := by
      refine ⟨?_, fun i => ⟨4 + 5 * (i + 1), by rw [hSrcAtK, hSzSnap]; omega⟩⟩
      intro n i hi
      let k := 4 + 5 * (i + 1)
      have hki : i < (sPath k).rt.trace.size := by rw [hSrcAtK, hSzSnap]; omega
      have hSame : (sPath n).rt.trace[i]? = (sPath k).rt.trace[i]? := by
        rcases Nat.le_total n k with le | le
        · exact ((hsPath.extendsTrace le).2.1 i hi).symm
        · exact (hsPath.extendsTrace le).2.1 i hki
      rw [hSame, hSrcAtK]
      exact Array.getElem?_eq_getElem (by rw [hSzSnap]; omega)
    have hTgtEmits : TargetEmits tPath events := by
      change (∀ n i, i < (tPath n).store.host.trace.size →
        (tPath n).store.host.trace[i]? = some (events i)) ∧
        (∀ i, ∃ n, i < (tPath n).store.host.trace.size)
      refine ⟨?_, fun i => ⟨14 + 5 * (i + 1), by rw [hTgtAtK, hSzSnap]; omega⟩⟩
      intro n i hi
      let k := 14 + 5 * (i + 1)
      have hki : i < (tPath k).store.host.trace.size := by rw [hTgtAtK, hSzSnap]; omega
      have hSame : (tPath n).store.host.trace[i]? = (tPath k).store.host.trace[i]? := by
        rcases Nat.le_total n k with le | le
        · exact ((htPath.extendsTrace le).2.1 i hi).symm
        · exact (htPath.extendsTrace le).2.1 i hki
      rw [hSame, hTgtAtK]
      exact Array.getElem?_eq_getElem (by rw [hSzSnap]; omega)
    refine ⟨events, hEventsAllPulse, ?_, (sliceTargetBehaves_compiled ..).mpr (.reactive htPath hTgtEmits)⟩
    refine ⟨rfl, .reacts events, .reactive hsPath hSrcEmits, ?_⟩
    exact sliceSpec_publicBehavior_reacts_allPulse world events hEventsAllPulse

/-! ### Mode ≥ 3 (`mode ≠ 0, 1, 2`): Source `goesWrong` & Target `unreachable` -/

theorem sliceSource_modeInvalid (srcOracle : Spec.ExternalOracle .bits32)
    (mode : UInt8) (hm0 : mode ≠ 0) (hm1 : mode ≠ 1) (hm2 : mode ≠ 2)
    (p : Nat) (bound : p ≤ WordSize.bits32.maxTaggedPayload)
    (rt : Spec.Runtime .bits32) (hTrace : rt.trace = #[]) :
    Spec.Executes sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
      sliceEntryName #[.scalar (.uint8 mode), .object (.tagged p bound)] rt
      (.goesWrong #[]) := by
  let st0 := Spec.start sliceSpecModule sliceEntryName #[.scalar (.uint8 mode), .object (.tagged p bound)] rt
  have hAt3 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 3 =
      .inl (.goesWrong rt.trace) := by
    have h1 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 1 = _ :=
      specStep_init_to_call srcOracle mode (.object (.tagged p bound)) rt
    have h2 : Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 2 = _ :=
      (specAtTime_succ h1).trans (specStep_invoke_entry srcOracle mode p bound rt)
    have h23 := specStep_entry_cases srcOracle mode p bound rt
    simp only [hm0, hm1, hm2, ↓reduceIte] at h23
    exact (specAtTime_succ h2).trans h23
  refine ⟨hTrace, .goesWrong rt.trace, .finite hAt3, ?_⟩
  simp [Spec.publicBehavior, Spec.publicTrace, hTrace]

theorem sliceTarget_modeInvalid (tgtOracle : SliceTargetOracle)
    (mode : UInt8) (hm0 : mode ≠ 0) (hm1 : mode ≠ 1) (hm2 : mode ≠ 2)
    (w : Word32) (mem : MemoryState) (world : Nat) :
    let init : SliceTargetInit := ⟨mode, w, mem, world⟩
    SliceTargetBehaves tgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
      (.goesWrong #[]) := by
  dsimp only
  rw [sliceTargetBehaves_compiled]
  let init : SliceTargetInit := ⟨mode, w, mem, world⟩
  have hSz32 : UInt32.size = 4294967296 := rfl
  have hLtMode : mode.toNat < UInt32.size := by have := mode.toNat_lt; omega
  have hU0 : UInt32.ofNat mode.toNat ≠ 0 := by
    intro h; apply hm0
    have h1 := congrArg UInt32.toNat h
    exact UInt8.toNat_inj.mp (by simpa [UInt32.toNat_ofNat_of_lt' hLtMode] using h1)
  have hU1 : UInt32.ofNat mode.toNat ≠ 1 := by
    intro h; apply hm1
    have h1 := congrArg UInt32.toNat h
    exact UInt8.toNat_inj.mp (by simpa [UInt32.toNat_ofNat_of_lt' hLtMode] using h1)
  have hU2 : UInt32.ofNat mode.toNat ≠ 2 := by
    intro h; apply hm2
    have h1 := congrArg UInt32.toNat h
    exact UInt8.toNat_inj.mp (by simpa [UInt32.toNat_ofNat_of_lt' hLtMode] using h1)
  apply TargetRuns.finite (n := 13)
  let s0 := sliceTargetStart init
  have h0 : targetAtTime tgtOracle s0 0 =
      .inr ⟨sliceInitialStore mem world,
        .running
          { params := [.i32 (UInt32.ofNat mode.toNat), .i32 (UInt32.ofNat w.value)]
            locals := [.i32 0, .i32 0, .i32 0, .i32 0], values := [] }
          sliceExpectedWasm.funcs[0]!.body, []⟩ := rfl
  have h1 := (targetAtTime_succ tgtOracle s0 _ 0 h0).trans (targetStep_localGet tgtOracle 0 _ _ 0 _ _ _ rfl)
  have h2 := (targetAtTime_succ tgtOracle s0 _ 1 h1).trans (targetStep_const tgtOracle 1 _ _ _ _ _)
  have h3 := (targetAtTime_succ tgtOracle s0 _ 2 h2).trans (targetStep_eq_ne tgtOracle 2 _ _ (UInt32.ofNat mode.toNat) 0 [] _ _ rfl hU0)
  have h4 := (targetAtTime_succ tgtOracle s0 _ 3 h3).trans (targetStep_iff_zero tgtOracle 3 _ _ [] _ _ _ _ rfl)
  have h5 := (targetAtTime_succ tgtOracle s0 _ 4 h4).trans (targetStep_localGet tgtOracle 4 _ _ 0 _ _ _ rfl)
  have h6 := (targetAtTime_succ tgtOracle s0 _ 5 h5).trans (targetStep_const tgtOracle 5 _ _ _ _ _)
  have h7 := (targetAtTime_succ tgtOracle s0 _ 6 h6).trans (targetStep_eq_ne tgtOracle 6 _ _ (UInt32.ofNat mode.toNat) 1 [] _ _ rfl hU1)
  have h8 := (targetAtTime_succ tgtOracle s0 _ 7 h7).trans (targetStep_iff_zero tgtOracle 7 _ _ [] _ _ _ _ rfl)
  have h9 := (targetAtTime_succ tgtOracle s0 _ 8 h8).trans (targetStep_localGet tgtOracle 8 _ _ 0 _ _ _ rfl)
  have h10 := (targetAtTime_succ tgtOracle s0 _ 9 h9).trans (targetStep_const tgtOracle 9 _ _ _ _ _)
  have h11 := (targetAtTime_succ tgtOracle s0 _ 10 h10).trans (targetStep_eq_ne tgtOracle 10 _ _ (UInt32.ofNat mode.toNat) 2 [] _ _ rfl hU2)
  have h12 := (targetAtTime_succ tgtOracle s0 _ 11 h11).trans (targetStep_iff_zero tgtOracle 11 _ _ [] _ _ _ _ rfl)
  exact (targetAtTime_succ tgtOracle s0 _ 12 h12).trans (targetStep_unreachable tgtOracle 12 _ _ _ _ rfl)

end Simulation

/-! ## Section 6: Headline Theorems (`ArtifactRefines` + `NoExhaustionWithinHeadroom`) -/

/-- **Headline Theorem 1 (`bits32-vertical-slice`):**
End-to-end backward behavioral refinement (`Fir.Compiler.ArtifactRefines`) for
the real compiled `sliceEntry` artifact (`Lcnf.compileEntry` → `Fir.Wasm.lower`
→ `FirTalos.adapt`) connecting `Fir.LeanIR.Spec.Executes` at `arch = .bits32`
to concrete Talos Wasm32 execution across all related deterministic oracle pairs
and all five behavioral classes (normal return, silent divergence, reactive I/O
streams, external refusal / panic, source `goesWrong`, and evidenced `.heapMemory`
exhaustion). -/
theorem slice_artifactRefines
    (srcOracle : Spec.ExternalOracle .bits32) (tgtOracle : SliceTargetOracle)
    (hOracle : SliceOracleRel srcOracle tgtOracle) :
    Fir.Compiler.ArtifactRefines sliceCompiledArtifact
      Eq SliceResultRel (SliceValidCut tgtOracle)
      SliceLegalInput SliceRelatedStart
      (SliceSourceBehaves srcOracle) (SliceTargetBehaves tgtOracle) := by
  refine Fir.Compiler.artifactRefines_of_forward_oracle
    sliceCompiledArtifact Eq SliceResultRel (SliceValidCut tgtOracle)
    SliceLegalInput SliceRelatedStart SliceOracleRel
    SliceSourceBehaves SliceTargetBehaves
    srcOracle tgtOracle hOracle ?_ ?_ ?_ ?_ ?_
  · -- startExists: non-vacuous start existence for every legal input
    intro input ⟨_, _, _, ⟨p, bound, hArg⟩, ⟨mem, addrMap, hHeapRel⟩⟩
    exact ⟨⟨input.mode, Word32.encodeImmediate p bound, mem, input.rt.world⟩,
      rfl, rfl, addrMap, hHeapRel, hArg ▸ .tagged p bound⟩
  · -- sourceTotal: directly from `Spec.executes_unique`
    intro input ⟨_, hTrace, _, _, _⟩
    obtain ⟨sBeh, hExec, _⟩ :=
      Spec.executes_unique sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
        sliceEntryName #[.scalar (.uint8 input.mode), input.arg] input.rt hTrace
    exact ⟨sBeh, hExec⟩
  · -- targetTotal: directly from `targetRuns_total`
    intro _ init _ _
    obtain ⟨b, hRun⟩ := targetRuns_total tgtOracle (sliceTargetStart init)
    exact ⟨b, (sliceTargetBehaves_compiled tgtOracle init b).mpr hRun⟩
  · -- targetDet: directly from `TargetRuns.unique`
    intro _ init _ _ _ _ h1 h2
    exact ((sliceTargetBehaves_compiled tgtOracle init _).mp h1).unique
      ((sliceTargetBehaves_compiled tgtOracle init _).mp h2)
  · -- forward simulation over all 4 dispatch cases
    intro input init sBeh ⟨_, hTrace, hGlobals, ⟨p, bound, hArg⟩, _⟩ ⟨hMode, hWorld, addrMap, hHeapRel, hObjRel⟩ hSrc
    rcases input with ⟨imode, iarg, ⟨iheap, iglobals, iworld, itrace⟩⟩
    rcases init with ⟨tmode, targWord, tmem, tworld⟩
    dsimp only at hTrace hGlobals hArg hMode hWorld hHeapRel hObjRel
    subst hTrace; subst hGlobals; subst hArg; subst hMode; subst hWorld
    cases hObjRel
    have hSrcUniq : ∀ s', SliceSourceBehaves srcOracle ⟨tmode, .object (.tagged p bound), ⟨iheap, [], tworld, #[]⟩⟩ s' → sBeh = s' := by
      intro s' hS'
      obtain ⟨b0, _, hUniq⟩ :=
        Spec.executes_unique sliceSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
          sliceEntryName #[.scalar (.uint8 tmode), .object (.tagged p bound)] ⟨iheap, [], tworld, #[]⟩ rfl
      exact (hUniq sBeh hSrc).symm.trans (hUniq s' hS')
    by_cases hm0 : tmode = 0
    · subst hm0
      have hS0 : SliceSourceBehaves srcOracle ⟨0, .object (.tagged p bound), ⟨iheap, [], tworld, #[]⟩⟩
          (.terminates #[] tworld (.tagged p)) :=
        sliceSource_mode0 srcOracle p bound ⟨iheap, [], tworld, #[]⟩ rfl
      have hsEq := hSrcUniq _ hS0; subst hsEq
      by_cases hRoom :
          tmem.heapCursor + (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes ≤ wordModulus
      · obtain ⟨memFinal, hTgt, hRes⟩ :=
          sliceTarget_mode0_ok tgtOracle hHeapRel p bound tworld hRoom
        exact ⟨.terminates #[] tworld (memFinal, Word32.encodeImmediate p bound), hTgt, TraceRel.refl _, rfl, hRes⟩
      · have hNoRoom :
            wordModulus < tmem.heapCursor + (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes := by
          omega
        obtain ⟨ev, _, _, _, _, hTgt, hCut⟩ :=
          sliceTarget_mode0_exhausted tgtOracle hHeapRel p bound tworld hNoRoom
        exact ⟨.exhausted #[] tworld ev, hTgt, hCut, (TraceRel.refl _).toPrefix, fun _ => rfl⟩
    · by_cases hm1 : tmode = 1
      · subst hm1
        have hS1 : SliceSourceBehaves srcOracle ⟨1, .object (.tagged p bound), ⟨iheap, [], tworld, #[]⟩⟩
            (.silentDiverges #[] tworld) :=
          sliceSource_mode1 srcOracle p bound ⟨iheap, [], tworld, #[]⟩ rfl
        have hsEq := hSrcUniq _ hS1; subst hsEq
        have hT1 := sliceTarget_mode1 tgtOracle (Word32.encodeImmediate p bound) tmem tworld
        exact ⟨.silentDiverges #[] tworld, hT1, TraceRel.refl _, rfl⟩
      · by_cases hm2 : tmode = 2
        · subst hm2
          have hSim := slice_mode2_simulation hOracle hHeapRel p bound tworld
          rcases hSim with ⟨tr, wFin, fail, hS2, hT2⟩ | ⟨events, _, hS2, hT2⟩
          · have hsEq := hSrcUniq _ hS2; subst hsEq
            exact ⟨.definedFail tr wFin fail, hT2, TraceRel.refl _, rfl, rfl⟩
          · have hsEq := hSrcUniq _ hS2; subst hsEq
            exact ⟨.reacts events, hT2, fun _ => rfl⟩
        · have hSInv : SliceSourceBehaves srcOracle ⟨tmode, .object (.tagged p bound), ⟨iheap, [], tworld, #[]⟩⟩
              (.goesWrong #[]) :=
            sliceSource_modeInvalid srcOracle tmode hm0 hm1 hm2 p bound ⟨iheap, [], tworld, #[]⟩ rfl
          have hsEq := hSrcUniq _ hSInv; subst hsEq
          have hTInv := sliceTarget_modeInvalid tgtOracle tmode hm0 hm1 hm2
            (Word32.encodeImmediate p bound) tmem tworld
          exact ⟨.goesWrong #[], hTInv, (TraceRel.refl _).toPrefix⟩

/-- **Headline Theorem 2 (`NoExhaustionWithinHeadroom`):**
Whenever initial linear-memory headroom covers the 40-byte `SliceBox.wrap`
constructor allocation (`SliceFitsHeadroom`), the compiled Wasm32 artifact
CANNOT terminate in `.exhausted` on any legal input and related target start. -/
theorem slice_noExhaustionWithinHeadroom
    (srcOracle : Spec.ExternalOracle .bits32) (tgtOracle : SliceTargetOracle)
    (hOracle : SliceOracleRel srcOracle tgtOracle) :
    Fir.Compiler.NoExhaustionWithinHeadroom sliceCompiledArtifact
      SliceLegalInput SliceRelatedStart SliceFitsHeadroom
      (SliceTargetBehaves tgtOracle) := by
  intro input init ⟨_, hTrace, hGlobals, ⟨p, bound, hArg⟩, _⟩
    ⟨hMode, hWorld, addrMap, hHeapRel, hObjRel⟩ hFits tTrace tWorld tEv hEx
  rcases input with ⟨imode, iarg, ⟨iheap, iglobals, iworld, itrace⟩⟩
  rcases init with ⟨tmode, targWord, tmem, tworld⟩
  dsimp only at hTrace hGlobals hArg hMode hWorld hHeapRel hObjRel hFits
  subst hTrace; subst hGlobals; subst hArg; subst hMode; subst hWorld
  cases hObjRel
  by_cases hm0 : tmode = 0
  · subst hm0
    obtain ⟨memFinal, hTgt, _⟩ :=
      sliceTarget_mode0_ok tgtOracle hHeapRel p bound tworld hFits
    cases ((sliceTargetBehaves_compiled ..).mp hEx).unique ((sliceTargetBehaves_compiled ..).mp hTgt)
  · by_cases hm1 : tmode = 1
    · subst hm1
      have hT1 := sliceTarget_mode1 tgtOracle (Word32.encodeImmediate p bound) tmem tworld
      cases ((sliceTargetBehaves_compiled ..).mp hEx).unique ((sliceTargetBehaves_compiled ..).mp hT1)
    · by_cases hm2 : tmode = 2
      · subst hm2
        rcases slice_mode2_simulation hOracle hHeapRel p bound tworld with
          ⟨_, _, _, _, hT2⟩ | ⟨_, _, _, hT2⟩
        · cases ((sliceTargetBehaves_compiled ..).mp hEx).unique ((sliceTargetBehaves_compiled ..).mp hT2)
        · cases ((sliceTargetBehaves_compiled ..).mp hEx).unique ((sliceTargetBehaves_compiled ..).mp hT2)
      · have hTInv := sliceTarget_modeInvalid tgtOracle tmode hm0 hm1 hm2
          (Word32.encodeImmediate p bound) tmem tworld
        cases ((sliceTargetBehaves_compiled ..).mp hEx).unique ((sliceTargetBehaves_compiled ..).mp hTInv)

/-! ## Section 7: Concrete Non-Vacuity Witnesses (All 5 Behaviors + Headroom) -/

section ConcreteWitnesses

/-- Concrete counting oracle for `slicePulse`: maps `p ↦ (p + 1) % 1024`,
advances `world ↦ world + 1`, and leaves the heap untouched. -/
def countingSrcOracle : Spec.ExternalOracle .bits32 :=
  fun req h world =>
    match (req.args[0]? : Option (Spec.Value .bits32)) with
    | some (Spec.Value.object (Spec.ObjectRef.tagged p _)) =>
        let p' := (p + 1) % 1024
        have b' : p' ≤ WordSize.bits32.maxTaggedPayload := by
          have : p' < 1024 := Nat.mod_lt _ (by decide)
          have : WordSize.bits32.maxTaggedPayload = 2147483647 := rfl
          omega
        .ok (.object (.tagged p' b')) h (world + 1) none
    | _ => .refuse "unexpected non-tagged argument"

def countingTgtOracle : SliceTargetOracle :=
  fun w mem world =>
    match w.decodeImmediate? with
    | some p =>
        let p' := (p + 1) % 1024
        have b' : p' ≤ WordSize.bits32.maxTaggedPayload := by
          have : p' < 1024 := Nat.mod_lt _ (by decide)
          have : WordSize.bits32.maxTaggedPayload = 2147483647 := rfl
          omega
        .ok (Word32.encodeImmediate p' b') mem
          ⟨slicePulseName, #[.tagged p], .tagged p', world + 1, none⟩
    | none => .refuse "unexpected non-immediate word"

theorem countingOracleRel : SliceOracleRel countingSrcOracle countingTgtOracle := by
  intro h mem addrMap p bound world hRel
  dsimp only [countingSrcOracle, countingTgtOracle, slicePulseRequest]
  have hGet0 : (#[Spec.Value.object (Spec.ObjectRef.tagged p bound)] : Array (Spec.Value .bits32))[0]? =
      some (.object (.tagged p bound)) := rfl
  rw [hGet0]
  dsimp only
  rw [decode_encodeImmediate_bits32]
  exact ⟨(p + 1) % 1024, _, mem, addrMap, rfl, Nat.le_refl _, hRel, rfl⟩

/-- Concrete refusing oracle for `slicePulse`: refuses every call cleanly with
`"host refused slicePulse"`. -/
def refusingSrcOracle : Spec.ExternalOracle .bits32 :=
  fun _ _ _ => .refuse "host refused slicePulse"

def refusingTgtOracle : SliceTargetOracle :=
  fun _ _ _ => .refuse "host refused slicePulse"

theorem refusingOracleRel : SliceOracleRel refusingSrcOracle refusingTgtOracle := by
  intro _ _ _ _ _ _ _
  rfl

/-- Concrete near-ceiling `MemoryState` (`heapCursor = wordModulus - 16`, only
16 bytes of remaining 32-bit address space, whereas `SliceBox.wrap` requires
40 bytes). Constructed symbolically so `SpecHeapRel #[] nearCeilingMemoryState
AddrMap.empty` holds without materializing a 4 GiB array at elaboration time. -/
def nearCeilingMemoryState : MemoryState :=
  { memory := Array.replicate (wordModulus - 16) 0
    heapCursor := wordModulus - 16 }

theorem nearCeilingMemoryState_specHeapRel :
    SpecHeapRel #[] nearCeilingMemoryState AddrMap.empty := by
  refine {
    frontier := {
      cursorAligned := by decide
      cursorInBounds := by simp [nearCeilingMemoryState, Array.size_replicate]
      unusedZero := fun addr hLo hHi => by
        simp [nearCeilingMemoryState, Array.size_replicate] at hLo hHi
        omega }
    cursorPos := by decide
    domainBound := fun _ _ h => by simp [AddrMap.empty] at h
    liveMapped := fun _ _ h => by simp at h
    disjoint := fun _ _ _ _ _ _ _ _ _ h => by simp at h }

private theorem bound42 : 42 ≤ WordSize.bits32.maxTaggedPayload := by decide
private theorem bound7 : 7 ≤ WordSize.bits32.maxTaggedPayload := by decide
private theorem bound0 : 0 ≤ WordSize.bits32.maxTaggedPayload := by decide

/-- **Witness 1 (Normal Return — `.terminates`):**
On `mode = 0`, `v = 42`, `MemoryState.initial`, the compiled artifact executes
constructor allocation, tag check, projection, `inc`/`dec`, and terminates with
value `42`, refining the source `.terminates #[] 0 (.tagged 42)` through
`slice_artifactRefines`. -/
theorem slice_witness_return :
    let input : SliceSourceInput := ⟨0, .object (.tagged 42 bound42), { heap := #[], globals := [], world := 0, trace := #[] }⟩
    let init : SliceTargetInit := ⟨0, Word32.encodeImmediate 42 bound42, MemoryState.initial, 0⟩
    SliceLegalInput sliceCompiledArtifact.abi input ∧
    SliceRelatedStart sliceCompiledArtifact input init ∧
    ∃ memFinal,
      SliceTargetBehaves countingTgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
        (.terminates #[] 0 (memFinal, Word32.encodeImmediate 42 bound42)) ∧
      SliceSourceBehaves countingSrcOracle input (.terminates #[] 0 (.tagged 42)) ∧
      Behavior.Refines (X₂ := Empty) Eq SliceResultRel (SliceValidCut countingTgtOracle init)
        (.terminates #[] 0 (memFinal, Word32.encodeImmediate 42 bound42))
        (.terminates #[] 0 (.tagged 42)) := by
  dsimp only
  let input : SliceSourceInput := ⟨0, .object (.tagged 42 bound42), { heap := #[], globals := [], world := 0, trace := #[] }⟩
  let init : SliceTargetInit := ⟨0, Word32.encodeImmediate 42 bound42, MemoryState.initial, 0⟩
  have hLegal : SliceLegalInput sliceCompiledArtifact.abi input :=
    ⟨rfl, rfl, rfl, ⟨42, bound42, rfl⟩, ⟨MemoryState.initial, AddrMap.empty, SpecHeapRel.initial⟩⟩
  have hRel : SliceRelatedStart sliceCompiledArtifact input init :=
    ⟨rfl, rfl, AddrMap.empty, SpecHeapRel.initial, .tagged 42 bound42⟩
  have hRoom : MemoryState.initial.heapCursor +
      (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes ≤ wordModulus := by
    rw [sliceWrapCtorInfo_allocBytes]; decide
  obtain ⟨memFinal, hTgt, _⟩ :=
    sliceTarget_mode0_ok countingTgtOracle SpecHeapRel.initial 42 bound42 0 hRoom
  have hRef := slice_artifactRefines countingSrcOracle countingTgtOracle countingOracleRel
  obtain ⟨sBeh, hSrc, hBehRef⟩ :=
    hRef.allRelatedRefine input init hLegal hRel _ hTgt
  have hSrc0 : SliceSourceBehaves countingSrcOracle input (.terminates #[] 0 (.tagged 42)) :=
    sliceSource_mode0 countingSrcOracle 42 bound42 _ rfl
  obtain ⟨_, _, hUniq⟩ :=
    Spec.executes_unique sliceSpecModule (Spec.stickyRcPolicy .bits32) countingSrcOracle
      sliceEntryName #[.scalar (.uint8 0), .object (.tagged 42 bound42)] input.rt rfl
  have hEq : sBeh = .terminates #[] 0 (.tagged 42) := (hUniq sBeh hSrc).symm.trans (hUniq _ hSrc0)
  subst hEq
  exact ⟨hLegal, hRel, memFinal, hTgt, hSrc, hBehRef⟩

/-- **Witness 2 (Silent Loop — `.silentDiverges`):**
On `mode = 1`, `v = 42`, `MemoryState.initial`, both source and compiled Talos
Wasm32 target execute infinite silent recursion in `spinSilent` with zero
visible events (`#[]`, world `0`), refining through `slice_artifactRefines`. -/
theorem slice_witness_silent_loop :
    let input : SliceSourceInput := ⟨1, .object (.tagged 42 bound42), { heap := #[], globals := [], world := 0, trace := #[] }⟩
    let init : SliceTargetInit := ⟨1, Word32.encodeImmediate 42 bound42, MemoryState.initial, 0⟩
    SliceLegalInput sliceCompiledArtifact.abi input ∧
    SliceRelatedStart sliceCompiledArtifact input init ∧
    SliceTargetBehaves countingTgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
      (.silentDiverges #[] 0) ∧
    SliceSourceBehaves countingSrcOracle input (.silentDiverges #[] 0) ∧
    Behavior.Refines (X₂ := Empty) Eq SliceResultRel (SliceValidCut countingTgtOracle init)
      (.silentDiverges #[] 0) (.silentDiverges #[] 0) := by
  dsimp only
  let input : SliceSourceInput := ⟨1, .object (.tagged 42 bound42), { heap := #[], globals := [], world := 0, trace := #[] }⟩
  let init : SliceTargetInit := ⟨1, Word32.encodeImmediate 42 bound42, MemoryState.initial, 0⟩
  have hLegal : SliceLegalInput sliceCompiledArtifact.abi input :=
    ⟨rfl, rfl, rfl, ⟨42, bound42, rfl⟩, ⟨MemoryState.initial, AddrMap.empty, SpecHeapRel.initial⟩⟩
  have hRel : SliceRelatedStart sliceCompiledArtifact input init :=
    ⟨rfl, rfl, AddrMap.empty, SpecHeapRel.initial, .tagged 42 bound42⟩
  have hTgt := sliceTarget_mode1 countingTgtOracle (Word32.encodeImmediate 42 bound42) MemoryState.initial 0
  have hRef := slice_artifactRefines countingSrcOracle countingTgtOracle countingOracleRel
  obtain ⟨sBeh, hSrc, hBehRef⟩ :=
    hRef.allRelatedRefine input init hLegal hRel _ hTgt
  have hSrc1 : SliceSourceBehaves countingSrcOracle input (.silentDiverges #[] 0) :=
    sliceSource_mode1 countingSrcOracle 42 bound42 _ rfl
  obtain ⟨_, _, hUniq⟩ :=
    Spec.executes_unique sliceSpecModule (Spec.stickyRcPolicy .bits32) countingSrcOracle
      sliceEntryName #[.scalar (.uint8 1), .object (.tagged 42 bound42)] input.rt rfl
  have hEq : sBeh = .silentDiverges #[] 0 := (hUniq sBeh hSrc).symm.trans (hUniq _ hSrc1)
  subst hEq
  exact ⟨hLegal, hRel, hTgt, hSrc, hBehRef⟩

/-- **Witness 3 (Repeated Visible Host I/O — `.reacts`):**
On `mode = 2`, `v = 0`, `MemoryState.initial` with `countingSrcOracle` /
`countingTgtOracle`, both source and target emit the exact same infinite stream
of visible `slicePulse` host I/O events (`events i` with `name = slicePulseName`
and strictly advancing world `i + 1`), refining through `slice_artifactRefines`. -/
theorem slice_witness_reactive_io :
    let input : SliceSourceInput := ⟨2, .object (.tagged 0 bound0), { heap := #[], globals := [], world := 0, trace := #[] }⟩
    let init : SliceTargetInit := ⟨2, Word32.encodeImmediate 0 bound0, MemoryState.initial, 0⟩
    SliceLegalInput sliceCompiledArtifact.abi input ∧
    SliceRelatedStart sliceCompiledArtifact input init ∧
    ∃ events : Nat → Spec.Event .bits32,
      (∀ i, (events i).name = slicePulseName) ∧
      SliceTargetBehaves countingTgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
        (.reacts events) ∧
      SliceSourceBehaves countingSrcOracle input (.reacts events) ∧
      Behavior.Refines (X₂ := Empty) Eq SliceResultRel (SliceValidCut countingTgtOracle init)
        (.reacts events) (.reacts events) := by
  dsimp only
  let input : SliceSourceInput := ⟨2, .object (.tagged 0 bound0), { heap := #[], globals := [], world := 0, trace := #[] }⟩
  let init : SliceTargetInit := ⟨2, Word32.encodeImmediate 0 bound0, MemoryState.initial, 0⟩
  have hLegal : SliceLegalInput sliceCompiledArtifact.abi input :=
    ⟨rfl, rfl, rfl, ⟨0, bound0, rfl⟩, ⟨MemoryState.initial, AddrMap.empty, SpecHeapRel.initial⟩⟩
  have hRel : SliceRelatedStart sliceCompiledArtifact input init :=
    ⟨rfl, rfl, AddrMap.empty, SpecHeapRel.initial, .tagged 0 bound0⟩
  rcases slice_mode2_simulation countingOracleRel SpecHeapRel.initial 0 bound0 0 with
    ⟨tr, wFin, fail, hSrcFail, _⟩ | ⟨events, hAllPulse, hSrc, hTgt⟩
  · -- Impossible: `countingSrcOracle` never refuses or panics on tagged values!
    exfalso
    let snap0 : PulseSnapshot :=
      { payload := 0, bound := bound0, heap := #[], mem := MemoryState.initial,
        addrMap := AddrMap.empty, world := 0, trace := #[], heapRel := SpecHeapRel.initial,
        traceAllPulse := fun _ hi => by simp at hi }
    have hNeverFail : ∀ snap : PulseSnapshot,
        ∃ next, pulseNext countingOracleRel snap = .inr next := by
      intro snap
      have hRep : countingSrcOracle (slicePulseRequest (.object (.tagged snap.payload snap.bound)))
          snap.heap snap.world =
          .ok (.object (.tagged ((snap.payload + 1) % 1024) (by
            have : (snap.payload + 1) % 1024 < 1024 := Nat.mod_lt _ (by decide)
            have : WordSize.bits32.maxTaggedPayload = 2147483647 := rfl
            omega))) snap.heap (snap.world + 1) none := rfl
      obtain ⟨next, hPN, _⟩ := pulseNext_ok countingOracleRel snap _ _ _ _ hRep
      exact ⟨next, hPN⟩
    obtain ⟨_, raw, hRun, hPub⟩ := hSrcFail
    cases hRun with
    | silent _ _ => simp [Spec.publicBehavior] at hPub
    | @reactive states f _ _ =>
        by_cases hInf : Spec.InfinitelyPublic sliceSpecModule f <;>
          simp [Spec.publicBehavior, hInf] at hPub
    | finite hAt =>
        rename_i n
        let sEntry0 := Spec.start sliceSpecModule sliceEntryName #[.scalar (.uint8 2), .object (.tagged 0 bound0)] input.rt
        have hSrc3 :
            Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) countingSrcOracle sEntry0 3 =
            .inr { control := .code
                     { env := [(uFVar 2, .object (.tagged 0 bound0)), (uFVar 1, .scalar (.uint8 2))]
                       joins := [], result := some .tobject }
                     sliceEntryArm2
                   frames := [], rt := input.rt } := rfl
        have hSrc4 :
            Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) countingSrcOracle sEntry0 4 =
            .inr { control := .call slicePulseLoopName #[.object (.tagged 0 bound0)],
                   frames := [match sliceEntryArm2 with
                     | .let d k =>
                         .bind { env := [(uFVar 2, .object (.tagged 0 bound0)), (uFVar 1, .scalar (.uint8 2))],
                                 joins := [], result := some .tobject } d.fvarId .tobject k
                     | _ => .ground],
                   rt := input.rt } := by
          rw [specAtTime_succ hSrc3]
          let d : LCNF.LetDecl .impure := match sliceEntryArm2 with | .let d _ => d | _ => default
          let k : Spec.Code := match sliceEntryArm2 with | .let _ k => k | _ => .unreach default
          exact specStep_let_fap_1 countingSrcOracle _ d k [] input.rt
            slicePulseLoopName (uFVar 2) .tobject (.object (.tagged 0 bound0)) rfl rfl rfl
        have hIterSrc : ∀ k, ∃ sFrames snap,
            pulseIter countingOracleRel snap0 k = .inr snap ∧
            Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) countingSrcOracle sEntry0 (4 + 5 * k) =
            .inr { control := .call slicePulseLoopName #[.object (.tagged snap.payload snap.bound)],
                   frames := sFrames,
                   rt := { heap := snap.heap, globals := [], world := snap.world, trace := snap.trace } } := by
          intro k
          induction k with
          | zero => exact ⟨_, snap0, rfl, hSrc4⟩
          | succ k ih =>
              obtain ⟨sFrames, prev, hPrev, hAtK⟩ := ih
              obtain ⟨nxt, hNxt⟩ := hNeverFail prev
              have hOne := source_pulse_one_iter countingOracleRel prev sFrames []
              rw [hNxt] at hOne
              obtain ⟨f', h5, _⟩ := hOne
              refine ⟨f' :: sFrames, nxt, by simp [pulseIter, hPrev, hNxt], ?_⟩
              rw [show 4 + 5 * (k + 1) = (4 + 5 * k) + 5 by omega, specAtTime_add hAtK]
              exact h5
        obtain ⟨_, _, _, hAtBig⟩ := hIterSrc n
        have hStopAll : ∀ m, n ≤ m →
            Spec.atTime sliceSpecModule (Spec.stickyRcPolicy .bits32) countingSrcOracle sEntry0 m = .inl raw := by
          intro m hm
          induction hm with
          | refl => exact hAt
          | step _ ih => rw [Spec.atTime, ih]
        rw [hStopAll (4 + 5 * n) (by omega)] at hAtBig
        cases hAtBig
  · have hRef := slice_artifactRefines countingSrcOracle countingTgtOracle countingOracleRel
    obtain ⟨sBeh, hSrc', hBehRef⟩ :=
      hRef.allRelatedRefine input init hLegal hRel _ hTgt
    obtain ⟨_, _, hUniq⟩ :=
      Spec.executes_unique sliceSpecModule (Spec.stickyRcPolicy .bits32) countingSrcOracle
        sliceEntryName #[.scalar (.uint8 2), .object (.tagged 0 bound0)] input.rt rfl
    have hEq : sBeh = .reacts events := (hUniq sBeh hSrc').symm.trans (hUniq _ hSrc)
    subst hEq
    exact ⟨hLegal, hRel, events, hAllPulse, hTgt, hSrc', hBehRef⟩

/-- **Witness 4 (External Refusal — `.definedFail (.externalRefusal ...)`):**
On `mode = 2`, `v = 7`, `world = 5` with `refusingSrcOracle` / `refusingTgtOracle`,
both source and compiled Talos Wasm32 target fail cleanly with
`.definedFail #[] 5 (.externalRefusal slicePulseName "host refused slicePulse")`,
preserving the exact pre-call trace `#[]` and world `5`, refining through
`slice_artifactRefines`. -/
theorem slice_witness_external_refusal :
    let input : SliceSourceInput := ⟨2, .object (.tagged 7 bound7), { heap := #[], globals := [], world := 5, trace := #[] }⟩
    let init : SliceTargetInit := ⟨2, Word32.encodeImmediate 7 bound7, MemoryState.initial, 5⟩
    let fail := DefinedFailure.externalRefusal slicePulseName "host refused slicePulse"
    SliceLegalInput sliceCompiledArtifact.abi input ∧
    SliceRelatedStart sliceCompiledArtifact input init ∧
    SliceTargetBehaves refusingTgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
      (.definedFail #[] 5 fail) ∧
    SliceSourceBehaves refusingSrcOracle input (.definedFail #[] 5 fail) ∧
    Behavior.Refines (X₂ := Empty) Eq SliceResultRel (SliceValidCut refusingTgtOracle init)
      (.definedFail #[] 5 fail) (.definedFail #[] 5 fail) := by
  dsimp only
  let input : SliceSourceInput := ⟨2, .object (.tagged 7 bound7), { heap := #[], globals := [], world := 5, trace := #[] }⟩
  let init : SliceTargetInit := ⟨2, Word32.encodeImmediate 7 bound7, MemoryState.initial, 5⟩
  let fail := DefinedFailure.externalRefusal slicePulseName "host refused slicePulse"
  have hLegal : SliceLegalInput sliceCompiledArtifact.abi input :=
    ⟨rfl, rfl, rfl, ⟨7, bound7, rfl⟩, ⟨MemoryState.initial, AddrMap.empty, SpecHeapRel.initial⟩⟩
  have hRel : SliceRelatedStart sliceCompiledArtifact input init :=
    ⟨rfl, rfl, AddrMap.empty, SpecHeapRel.initial, .tagged 7 bound7⟩
  have hTgt : SliceTargetBehaves refusingTgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
      (.definedFail #[] 5 fail) := by
    rw [sliceTargetBehaves_compiled]
    apply TargetRuns.finite (n := 16)
    let s0 := sliceTargetStart init
    have t0 : targetAtTime refusingTgtOracle s0 0 =
        .inr ⟨sliceInitialStore MemoryState.initial 5,
          .running
            { params := [.i32 2, .i32 (UInt32.ofNat (Word32.encodeImmediate 7 bound7).value)]
              locals := [.i32 0, .i32 0, .i32 0, .i32 0], values := [] }
            sliceExpectedWasm.funcs[0]!.body, []⟩ := rfl
    have t1 := (targetAtTime_succ refusingTgtOracle s0 _ 0 t0).trans (targetStep_localGet refusingTgtOracle 0 _ _ 0 _ _ _ rfl)
    have t2 := (targetAtTime_succ refusingTgtOracle s0 _ 1 t1).trans (targetStep_const refusingTgtOracle 1 _ _ _ _ _)
    have t3 := (targetAtTime_succ refusingTgtOracle s0 _ 2 t2).trans (targetStep_eq refusingTgtOracle 2 _ _ 2 0 [] _ _ rfl)
    have t4 := (targetAtTime_succ refusingTgtOracle s0 _ 3 t3).trans (targetStep_iff_zero refusingTgtOracle 3 _ _ [] _ _ _ _ rfl)
    have t5 := (targetAtTime_succ refusingTgtOracle s0 _ 4 t4).trans (targetStep_localGet refusingTgtOracle 4 _ _ 0 _ _ _ rfl)
    have t6 := (targetAtTime_succ refusingTgtOracle s0 _ 5 t5).trans (targetStep_const refusingTgtOracle 5 _ _ _ _ _)
    have t7 := (targetAtTime_succ refusingTgtOracle s0 _ 6 t6).trans (targetStep_eq refusingTgtOracle 6 _ _ 2 1 [] _ _ rfl)
    have t8 := (targetAtTime_succ refusingTgtOracle s0 _ 7 t7).trans (targetStep_iff_zero refusingTgtOracle 7 _ _ [] _ _ _ _ rfl)
    have t9 := (targetAtTime_succ refusingTgtOracle s0 _ 8 t8).trans (targetStep_localGet refusingTgtOracle 8 _ _ 0 _ _ _ rfl)
    have t10 := (targetAtTime_succ refusingTgtOracle s0 _ 9 t9).trans (targetStep_const refusingTgtOracle 9 _ _ _ _ _)
    have t11 := (targetAtTime_succ refusingTgtOracle s0 _ 10 t10).trans (targetStep_eq refusingTgtOracle 10 _ _ 2 2 [] _ _ rfl)
    have t12 := (targetAtTime_succ refusingTgtOracle s0 _ 11 t11).trans (targetStep_iff_one refusingTgtOracle 11 _ _ [] _ _ _ _ rfl)
    have t13 := (targetAtTime_succ refusingTgtOracle s0 _ 12 t12).trans (targetStep_localGet refusingTgtOracle 12 _ _ 1 _ _ _ rfl)
    have t14 := (targetAtTime_succ refusingTgtOracle s0 _ 13 t13).trans (targetStep_call_func10 refusingTgtOracle 13 _ _ _ _ _ rfl)
    have t15 := (targetAtTime_succ refusingTgtOracle s0 _ 14 t14).trans (targetStep_localGet refusingTgtOracle 14 _ _ 0 _ _ _ rfl)
    exact (targetAtTime_succ refusingTgtOracle s0 _ 15 t15).trans
      (targetStep_call_pulse_refuse refusingTgtOracle 15 (sliceInitialStore MemoryState.initial 5)
        _ _ _ (Word32.encodeImmediate 7 bound7) [] "host refused slicePulse" rfl rfl)
  have hRef := slice_artifactRefines refusingSrcOracle refusingTgtOracle refusingOracleRel
  obtain ⟨sBeh, hSrc, hBehRef⟩ :=
    hRef.allRelatedRefine input init hLegal hRel _ hTgt
  -- From `Behavior.Refines` on target `.definedFail #[] 5 fail`, source MUST be `.definedFail #[] 5 fail`!
  have hSrcEq : sBeh = .definedFail #[] 5 fail := by
    cases sBeh with
    | definedFail sTr sW sF =>
        obtain ⟨hTr, hW, hF⟩ := hBehRef
        have hSz : sTr.size = 0 := hTr.1.symm
        have hTrNil : sTr = #[] := Array.eq_empty_of_size_eq_zero hSz
        rw [hTrNil, ← hW, ← hF]
    | goesWrong sTr =>
        -- Impossible: `refusingSrcOracle` returns `.definedFail`, not `.goesWrong`
        exfalso
        rcases slice_mode2_simulation refusingOracleRel SpecHeapRel.initial 7 bound7 5 with
          ⟨_, _, _, hS2, _⟩ | ⟨_, _, hS2, _⟩
        all_goals
          obtain ⟨_, _, hUniq⟩ :=
            Spec.executes_unique sliceSpecModule (Spec.stickyRcPolicy .bits32) refusingSrcOracle
              sliceEntryName #[.scalar (.uint8 2), .object (.tagged 7 bound7)] input.rt rfl
          have hEq := (hUniq _ hSrc).symm.trans (hUniq _ hS2)
          cases hEq
    | _ => exact False.elim hBehRef
  subst hSrcEq
  exact ⟨hLegal, hRel, hTgt, hSrc, hBehRef⟩

/-- **Witness 5 (Reached Heap Capacity Limit — `.exhausted` with Concrete `ValidCut`):**
On `mode = 0`, `v = 42`, `nearCeilingMemoryState` (`heapCursor = wordModulus - 16`,
only 16 bytes free vs 40 bytes required by `SliceBox.wrap`), the source terminates
normally with `.tagged 42`, while the compiled Talos Wasm32 target reaches the
actual failing `allocateConstructor` call at step 9 and terminates in
`.exhausted #[] 0 ev` with `ev.kind = .heapMemory`, `ev.requested = 40`,
`ev.available = 16`, and a genuine `SliceValidCut`, refining through
`slice_artifactRefines`. -/
theorem slice_witness_heap_exhaustion :
    let input : SliceSourceInput := ⟨0, .object (.tagged 42 bound42), { heap := #[], globals := [], world := 0, trace := #[] }⟩
    let init : SliceTargetInit := ⟨0, Word32.encodeImmediate 42 bound42, nearCeilingMemoryState, 0⟩
    SliceLegalInput sliceCompiledArtifact.abi input ∧
    SliceRelatedStart sliceCompiledArtifact input init ∧
    ∃ ev : ExhaustionWitness,
      ev.kind = .heapMemory ∧
      ev.stepIndex = 9 ∧
      ev.requested = 40 ∧
      ev.available = 16 ∧
      SliceValidCut countingTgtOracle init #[] 0 ev ∧
      SliceTargetBehaves countingTgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
        (.exhausted #[] 0 ev) ∧
      SliceSourceBehaves countingSrcOracle input (.terminates #[] 0 (.tagged 42)) ∧
      Behavior.Refines (X₂ := Empty) Eq SliceResultRel (SliceValidCut countingTgtOracle init)
        (.exhausted #[] 0 ev) (.terminates #[] 0 (.tagged 42)) := by
  dsimp only
  let input : SliceSourceInput := ⟨0, .object (.tagged 42 bound42), { heap := #[], globals := [], world := 0, trace := #[] }⟩
  let init : SliceTargetInit := ⟨0, Word32.encodeImmediate 42 bound42, nearCeilingMemoryState, 0⟩
  have hLegal : SliceLegalInput sliceCompiledArtifact.abi input :=
    ⟨rfl, rfl, rfl, ⟨42, bound42, rfl⟩,
      ⟨nearCeilingMemoryState, AddrMap.empty, nearCeilingMemoryState_specHeapRel⟩⟩
  have hRel : SliceRelatedStart sliceCompiledArtifact input init :=
    ⟨rfl, rfl, AddrMap.empty, nearCeilingMemoryState_specHeapRel, .tagged 42 bound42⟩
  have hNoRoom :
      wordModulus < nearCeilingMemoryState.heapCursor +
        (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes := by
    rw [sliceWrapCtorInfo_allocBytes]
    decide
  obtain ⟨ev, hKind, hStepIdx, hReq, hAvail, hTgt, hCut⟩ :=
    sliceTarget_mode0_exhausted countingTgtOracle nearCeilingMemoryState_specHeapRel 42 bound42 0 hNoRoom
  have hRef := slice_artifactRefines countingSrcOracle countingTgtOracle countingOracleRel
  obtain ⟨sBeh, hSrc, hBehRef⟩ :=
    hRef.allRelatedRefine input init hLegal hRel _ hTgt
  have hSrc0 : SliceSourceBehaves countingSrcOracle input (.terminates #[] 0 (.tagged 42)) :=
    sliceSource_mode0 countingSrcOracle 42 bound42 _ rfl
  obtain ⟨_, _, hUniq⟩ :=
    Spec.executes_unique sliceSpecModule (Spec.stickyRcPolicy .bits32) countingSrcOracle
      sliceEntryName #[.scalar (.uint8 0), .object (.tagged 42 bound42)] input.rt rfl
  have hEq : sBeh = .terminates #[] 0 (.tagged 42) := (hUniq sBeh hSrc).symm.trans (hUniq _ hSrc0)
  subst hEq
  refine ⟨hLegal, hRel, ev, hKind, hStepIdx,
    by rw [hReq, sliceWrapCtorInfo_allocBytes],
    by rw [hAvail]; decide,
    hCut, hTgt, hSrc, hBehRef⟩

/-- **Witness 6 (Non-Vacuous `NoExhaustionWithinHeadroom` Discharge):**
Demonstrates that `SliceFitsHeadroom` holds concretely on `MemoryState.initial`
for `mode = 0, v = 42`, so `slice_noExhaustionWithinHeadroom` non-vacuously
rules out any `.exhausted` target behavior. -/
theorem slice_witness_headroom_non_vacuous :
    let input : SliceSourceInput := ⟨0, .object (.tagged 42 bound42), { heap := #[], globals := [], world := 0, trace := #[] }⟩
    let init : SliceTargetInit := ⟨0, Word32.encodeImmediate 42 bound42, MemoryState.initial, 0⟩
    SliceLegalInput sliceCompiledArtifact.abi input ∧
    SliceRelatedStart sliceCompiledArtifact input init ∧
    SliceFitsHeadroom input init ∧
    ∀ tTrace tWorld tEv,
      ¬ SliceTargetBehaves countingTgtOracle sliceCompiledArtifact.artifact sliceCompiledArtifact.exportSymbol init
          (.exhausted tTrace tWorld tEv) := by
  dsimp only
  let input : SliceSourceInput := ⟨0, .object (.tagged 42 bound42), { heap := #[], globals := [], world := 0, trace := #[] }⟩
  let init : SliceTargetInit := ⟨0, Word32.encodeImmediate 42 bound42, MemoryState.initial, 0⟩
  have hLegal : SliceLegalInput sliceCompiledArtifact.abi input :=
    ⟨rfl, rfl, rfl, ⟨42, bound42, rfl⟩, ⟨MemoryState.initial, AddrMap.empty, SpecHeapRel.initial⟩⟩
  have hRel : SliceRelatedStart sliceCompiledArtifact input init :=
    ⟨rfl, rfl, AddrMap.empty, SpecHeapRel.initial, .tagged 42 bound42⟩
  have hFits : SliceFitsHeadroom input init := by
    unfold SliceFitsHeadroom
    rw [sliceWrapCtorInfo_allocBytes]
    decide
  exact ⟨hLegal, hRel, hFits,
    slice_noExhaustionWithinHeadroom countingSrcOracle countingTgtOracle countingOracleRel
      input init hLegal hRel hFits⟩

end ConcreteWitnesses

end FirTalos.VerticalSliceBits32

import Fir.Compiler.ControlReusePreservedScalar
import Fir.Compiler.Target
import Fir.LeanIR.Spec.Execution
import Fir.Wasm.Concrete.SpecBridge
import FirTalos.Adapter
import FirTalos.ValidateLaws
import FirTalos.Correctness.StructuredWasmMachine
import FirTalos.GenericTargetMachine
import Batteries.Tactic.OpenPrivate

/-!
# End-to-End `control-reuse-preserved-scalar` Proof (`ArtifactRefines` + `NoExhaustionWithinHeadroom`)

Instantiates `Fir.Compiler.ArtifactRefines` and
`Fir.Compiler.NoExhaustionWithinHeadroom` end-to-end on the real Lean record
update `Fir.Compiler.ControlReusePreservedScalar.updateReuseBox`, captured via
`Fir.Compiler.Lcnf.compileEntry`, checked via `Spec.checkModule .bits32`,
lowered via `Fir.Wasm.lower`, symbolically validated via
`Fir.Wasm.validateModule`, and adapted into a Talos-validated Wasm32 module via
`FirTalos.adapt`.

Connects `Fir.LeanIR.Spec.Executes` at `arch = .bits32` (`stickyRcPolicy`) to
actual Talos Wasm32 small-step execution (`StructuredWasmStep` + concrete Pure
Wasm32 `Fir.Wasm.Concrete` host imports via `SpecBridge`), covering:
1. **Exclusive in-place reuse (`rc = 1`, non-persistent, non-frozen):**
   `isShared` returns `0`; self-`oset` on slot 0 (`obj`), unchanged `uset` on
   slot 1 (`keepU`), and unchanged `sset` on `(2, 0)` (`keepS`) are all omitted;
   only `modS` at `(2, 4)` is updated in place with zero heap allocation
   (`heapCursor` unchanged, 0 bytes of extra headroom required!).
2. **Shared fresh allocation (`rc > 1`, non-persistent, non-frozen):**
   `isShared` returns `1`; retains `obj`, decrements original `rc → rc - 1`,
   allocates a fresh 48-byte `ReuseBox.mk` cell, copies preserved `keepU` and
   `keepS`, and writes `newMod`.
3. **Sticky-frozen shared allocation (`frozen = true` / `m_rc = 0x80000000`):**
   `isShared` returns `1`; leaves the sticky-frozen original completely
   untouched at `0x80000000`, allocates a fresh 48-byte `ReuseBox.mk` cell, and
   writes all preserved and modified fields.
4. **Shared-path heap exhaustion (`ReuseValidCut`):**
   when `isShared = 1` and remaining 32-bit address space is `< 48` bytes,
   terminates in `.exhausted` at the exact reached failing allocation call
   (`.call 6`, `reuseCtorInfo`) with a genuine `ReuseValidCut` (`requested = 48`,
   `available < 48`).
5. **Non-vacuous `NoExhaustionWithinHeadroom`:**
   requires 0 extra bytes on the exclusive path and 48 bytes on the shared path.
-/

open Lean Lean.Compiler
open Fir.LeanIR Fir.Compiler Fir.Compiler.ControlReusePreservedScalar
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Correctness FirTalos.ValidateLaws

open private firstDuplicateIndexed? hashSetOfArray validateModuleShapeWithIndex
  validateLazyCacheInitializers validateFunctionWithIndex insertDeclarationCall
  checkBinaryPhysical from Fir.Wasm.Validate
open private reuseCollectRuntimeOps from Fir.Compiler.ControlReusePreservedScalar
open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape
  from Init.Data.ToString.Name

namespace FirTalos.ControlReusePreservedScalar

/-! ## Section 0: Data Types & Total Deterministic Small-Step Machine (Top-of-File) -/

/-- Typed trap causes surfaced by concrete runtime host imports. -/
inductive ReuseTrapReason where
  | heapExhausted (info : LCNF.CtorInfo) (fields : Array Word32) (requestedEnd : Nat)
  | runtimeFault (message : String)

/-- Host store state threaded through Talos `Wasm.Store ReuseHostState`. -/
structure ReuseHostState where
  mem : MemoryState
  world : Nat
  trace : Array (Spec.Event .bits32) := #[]
  lastTrap? : Option ReuseTrapReason := none

/-- Source input to `updateReuseBox` in `Fir.LeanIR.Spec`. -/
structure ReuseSourceInput where
  boxLoc : Spec.Location
  newMod : UInt32
  rt : Spec.Runtime .bits32

/-- Concrete Talos Wasm32 start configuration for `updateReuseBox`. -/
structure ReuseTargetInit where
  boxWord : Word32
  newMod : UInt32
  mem : MemoryState
  world : Nat

private inductive SmallWasmInstr where
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | const (v : UInt32)
  | eq
  | call (id : Nat)
  | br (l : Nat)
  | ret
  | unreachable
  | block (p r : Nat) (body : List SmallWasmInstr) (pt rt : List Wasm.ValueType)
  | iff (p r : Nat) (t e : List SmallWasmInstr) (pt rt : List Wasm.ValueType)

private def word32OfUInt32 (u : UInt32) : Word32 :=
  Word32.ofUInt32 u

private def reuseHostFunc0 : Wasm.HostFn ReuseHostState :=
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

private def reuseHostFunc1 : Wasm.HostFn ReuseHostState :=
  { params := [.i32], results := [.i32]
    invoke := fun st args =>
      match args with
      | [.i32 w] =>
          match readUSizeSlot st.host.mem (word32OfUInt32 w) 1 with
          | .ok u => .Return [.i32 u] st
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "uproj failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "uproj arity") } }
            "uproj arity" }

private def reuseHostFunc2 : Wasm.HostFn ReuseHostState :=
  { params := [.i32], results := [.i32]
    invoke := fun st args =>
      match args with
      | [.i32 w] =>
          match readScalarUInt32Field st.host.mem (word32OfUInt32 w) 2 0 with
          | .ok v => .Return [.i32 v] st
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "sproj failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "sproj arity") } }
            "sproj arity" }

private def reuseHostFunc3 : Wasm.HostFn ReuseHostState :=
  { params := [.i32], results := [.i32]
    invoke := fun st args =>
      match args with
      | [.i32 w] =>
          match readIsShared st.host.mem (word32OfUInt32 w) with
          | .ok flag => .Return [.i32 (UInt32.ofNat flag.toNat)] st
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "isShared failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "isShared arity") } }
            "isShared arity" }

private def reuseHostFunc4 : Wasm.HostFn ReuseHostState :=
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

private def reuseHostFunc5 : Wasm.HostFn ReuseHostState :=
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

private def reuseHostFunc6 : Wasm.HostFn ReuseHostState :=
  { params := [.i32], results := [.i32]
    invoke := fun st args =>
      match args with
      | [.i32 w] =>
          let fieldWord := word32OfUInt32 w
          match allocateConstructor st.host.mem reuseCtorInfo #[fieldWord] with
          | .ok (mem', addr) =>
              .Return [.i32 (UInt32.ofNat addr.value)]
                { st with host := { st.host with mem := mem', lastTrap? := none } }
          | .error (.target (.addressSpaceExhausted requestedEnd)) =>
              .Trap
                { st with host := { st.host with
                    lastTrap? := some (.heapExhausted reuseCtorInfo #[fieldWord] requestedEnd) } }
                "heap exhausted"
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "alloc_ctor failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "alloc arity") } }
            "alloc arity" }

private def reuseHostFunc7 : Wasm.HostFn ReuseHostState :=
  { params := [.i32, .i32], results := []
    invoke := fun st args =>
      match args with
      | [.i32 obj, .i32 u] =>
          match writeUSizeSlot st.host.mem (word32OfUInt32 obj) 1 u with
          | .ok mem' =>
              .Return [] { st with host := { st.host with mem := mem', lastTrap? := none } }
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "uset failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "uset arity") } }
            "uset arity" }

private def reuseHostFunc8 : Wasm.HostFn ReuseHostState :=
  { params := [.i32, .i32], results := []
    invoke := fun st args =>
      match args with
      | [.i32 obj, .i32 v] =>
          match writeScalarUInt32Field st.host.mem (word32OfUInt32 obj) 2 0 v with
          | .ok mem' =>
              .Return [] { st with host := { st.host with mem := mem', lastTrap? := none } }
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "sset[2,0] failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "sset[2,0] arity") } }
            "sset[2,0] arity" }

private def reuseHostFunc9 : Wasm.HostFn ReuseHostState :=
  { params := [.i32, .i32], results := []
    invoke := fun st args =>
      match args with
      | [.i32 obj, .i32 v] =>
          match writeScalarUInt32Field st.host.mem (word32OfUInt32 obj) 2 4 v with
          | .ok mem' =>
              .Return [] { st with host := { st.host with mem := mem', lastTrap? := none } }
          | .error e =>
              .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault (reprStr e)) } }
                "sset[2,4] failed"
      | _ =>
          .Trap { st with host := { st.host with lastTrap? := some (.runtimeFault "sset[2,4] arity") } }
            "sset[2,4] arity" }

/-- Concrete Pure Wasm32 Talos `HostEnv` backing all 10 runtime imports of
`reuseExpectedWasm` directly via `Fir.Wasm.Concrete` operations. -/
def reuseHostEnv : Wasm.HostEnv ReuseHostState where
  funcs :=
    [ reuseHostFunc0, reuseHostFunc1, reuseHostFunc2, reuseHostFunc3, reuseHostFunc4,
      reuseHostFunc5, reuseHostFunc6, reuseHostFunc7, reuseHostFunc8, reuseHostFunc9 ]

/-- Initial Talos `Wasm.Store` for a concrete `(mem, world)` start. -/
def reuseInitialStore (mem : MemoryState) (world : Nat) : Wasm.Store ReuseHostState :=
  { globals := { globals := [] }
    mem := { pages := 0, bytes := fun _ => 0 }
    host := { mem := mem, world := world, trace := #[], lastTrap? := none } }

/-- Target behavior type for the `updateReuseBox` Wasm32 machine. -/
abbrev ReuseTargetBehavior :=
  Fir.Compiler.Behavior (Spec.Event .bits32) (MemoryState × Word32) ExhaustionWitness

/-- Classify a Talos trap store into `.exhausted` or `.goesWrong`. -/
def classifyReuseTrap (stepIdx : Nat) (trapStore : Wasm.Store ReuseHostState) : ReuseTargetBehavior :=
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
  | _ =>
      .goesWrong trapStore.host.trace

/-- Atomic Wasm instructions executed via Talos `Wasm.execOne` in `updateReuseBox`. -/
def isReuseAtomic : Wasm.Instruction → Bool
  | .localGet _ | .localSet _ | .const _ | .eq | .unreachable => true
  | _ => false

/-- Shared total deterministic stepper specialized to the reuse control's
host state, terminal result, accepted atomic instructions, and trap classifier. -/
def reuseTargetStep (mod : Wasm.Module) (env : Wasm.HostEnv ReuseHostState)
    (stepIdx : Nat) (st : StructuredWasmState ReuseHostState) :
    Sum ReuseTargetBehavior (StructuredWasmState ReuseHostState) :=
  FirTalos.GenericTargetMachine.targetStep isReuseAtomic
    (fun store => store.host.trace)
    (fun store w => .terminates store.host.trace store.host.world
      (store.host.mem, word32OfUInt32 w))
    classifyReuseTrap mod env stepIdx st

/-- Indexed finite prefix of deterministic Talos execution on an arbitrary
compiled module `mod`. -/
def reuseTargetAtTimeFor (mod : Wasm.Module)
    (st : StructuredWasmState ReuseHostState) :
    Nat → Sum ReuseTargetBehavior (StructuredWasmState ReuseHostState)
  | 0 => .inr st
  | n + 1 =>
      match reuseTargetAtTimeFor mod st n with
      | .inl b => .inl b
      | .inr s => reuseTargetStep mod reuseHostEnv n s

/-- Infinite path of deterministic Talos execution on an arbitrary module `mod`. -/
structure ReuseTargetPathFor (mod : Wasm.Module)
    (st : StructuredWasmState ReuseHostState)
    (states : Nat → StructuredWasmState ReuseHostState) : Prop where
  start : states 0 = st
  follows : ∀ n, reuseTargetStep mod reuseHostEnv n (states n) = .inr (states (n + 1))

/-- Maximal-run behavioral semantics on an arbitrary compiled module `mod`. -/
inductive ReuseTargetRunsFor (mod : Wasm.Module)
    (st : StructuredWasmState ReuseHostState) : ReuseTargetBehavior → Prop where
  | finite {n b} : reuseTargetAtTimeFor mod st n = .inl b → ReuseTargetRunsFor mod st b
  | silent {states} : ReuseTargetPathFor mod st states →
      ReuseTargetRunsFor mod st (.silentDiverges st.store.host.trace st.store.host.world)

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

theorem reuseEntryName_toString :
    reuseEntryName.toString = "Fir.Compiler.ControlReusePreservedScalar.updateReuseBox" :=
  name_toString_4 "Fir" "Compiler" "ControlReusePreservedScalar" "updateReuseBox"
    (escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel))
    (escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel))
    (escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel))
    (escapePart_of_toList _ (by decide) (by decide +kernel) (by decide +kernel))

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

private theorem reuseNoDupImportKeys :
    firstDuplicateIndexed? (reuseExpectedWasmModule.imports.map (·.key)) = none := by
  apply firstDuplicateIndexed_eq_none_of_nodup
  have hList : (reuseExpectedWasmModule.imports.map (·.key)).toList =
      [ .runtime (.objectProj 0 .tobject),
        .runtime (.usizeProj 1),
        .runtime (.scalarProj 2 0 .uint32),
        .runtime .isShared,
        .runtime (.inc 1 true),
        .runtime (.dec 1 true none),
        .runtime (.allocCtor reuseCtorInfo #[.tobject] .object),
        .runtime (.usizeSet 1),
        .runtime (.scalarSet 2 0 .uint32),
        .runtime (.scalarSet 2 4 .uint32) ] :=
    listEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  rw [hList]
  simp [List.nodup_cons]

private theorem reuseNoDupFunctionNames :
    firstDuplicateIndexed? (reuseExpectedWasmModule.functions.map (·.name)) = none := by
  apply firstDuplicateIndexed_eq_none_of_nodup
  have hList : (reuseExpectedWasmModule.functions.map (·.name)).toList = [reuseEntryName] :=
    listEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  rw [hList]
  simp [List.nodup_cons]

private theorem reuseNoDupExports :
    firstDuplicateIndexed? reuseExpectedWasmModule.exports = none := by
  apply firstDuplicateIndexed_eq_none_of_nodup
  have hList : reuseExpectedWasmModule.exports.toList = [reuseEntryName] := rfl
  rw [hList]
  simp [List.nodup_cons]

private theorem reuseNoDupInitializers :
    firstDuplicateIndexed? reuseExpectedWasmModule.initializers = none := by
  apply firstDuplicateIndexed_eq_none_of_nodup
  simp [reuseExpectedWasmModule]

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

private theorem firstDuplicateIndexed_empty [BEq α] [Hashable α] :
    firstDuplicateIndexed? (#[] : Array α) = none := by
  unfold firstDuplicateIndexed?
  rfl

private theorem reuseShapeValid :
    validateModuleShapeWithIndex reuseExpectedWasmModule.checkIndex reuseExpectedWasmModule = .ok () := by
  have noDupEmptyName : firstDuplicateIndexed? (#[] : Array Name) = none :=
    firstDuplicateIndexed_empty
  have noDupEmptyDesc : firstDuplicateIndexed? (#[] : Array (Array AbiKind)) = none :=
    firstDuplicateIndexed_empty
  have hImpNames : (reuseExpectedWasmModule.imports.map fun imp => (imp.moduleName, imp.itemName)) =
      #[("fir", "oproj_0"), ("fir", "uproj_1"), ("fir", "sproj_2"), ("fir", "is_shared_3"),
        ("fir", "inc_4"), ("fir", "dec_5"), ("fir", "alloc_ctor_6"), ("fir", "uset_7"),
        ("fir", "sset_8"), ("fir", "sset_9")] :=
    arrayEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  have noDupImpNames : firstDuplicateIndexed?
      #[("fir", "oproj_0"), ("fir", "uproj_1"), ("fir", "sproj_2"), ("fir", "is_shared_3"),
        ("fir", "inc_4"), ("fir", "dec_5"), ("fir", "alloc_ctor_6"), ("fir", "uset_7"),
        ("fir", "sset_8"), ("fir", "sset_9")] = none :=
    firstDuplicateIndexed_eq_none_of_nodup _ (by simp [List.nodup_cons])
  have hExtNames : reuseExpectedWasmModule.imports.filterMap (·.declaration?) = #[] :=
    arrayEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  have hDeclNames : (#[] ++ reuseExpectedWasmModule.functions.map (·.name)) = #[reuseEntryName] :=
    arrayEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  have noDupDecls : firstDuplicateIndexed? #[reuseEntryName] = none :=
    firstDuplicateIndexed_eq_none_of_nodup _ (by simp [List.nodup_cons])
  have hFnNames : (reuseExpectedWasmModule.functions.map (·.name)).toList = [reuseEntryName] :=
    listEqBy_eq (fun h => LawfulBEq.eq_of_beq h) (by decide +kernel)
  have hExpContains : (hashSetOfArray (reuseExpectedWasmModule.functions.map (·.name))).contains reuseEntryName = true :=
    hashSetOfArray_contains_of_mem _ _ (by rw [hFnNames]; simp)
  have hClosCheck :
      (forIn reuseExpectedWasmModule.runtimeOperations () fun (operation : RuntimeOp) () =>
        (do
          if let some name := operation.closureTarget? then
            unless (hashSetOfArray reuseExpectedWasmModule.closureDispatch).contains name do
              throw (SymbolicError.missingClosureTarget name)
          if let some descriptor := operation.closureDescriptor? then
            unless (hashSetOfArray reuseExpectedWasmModule.closureDescriptors).contains descriptor do
              throw (SymbolicError.missingClosureDescriptor descriptor)
          pure (ForInStep.yield ()) : Except SymbolicError (ForInStep Unit))) = Except.ok () := by
    rw [← Array.forIn_toList]
    have hOps : reuseExpectedWasmModule.runtimeOperations.toList.all
        (fun op => op.closureTarget?.isNone && op.closureDescriptor?.isNone) = true := by
      decide +kernel
    have go : ∀ (ops : List RuntimeOp),
        ops.all (fun op => op.closureTarget?.isNone && op.closureDescriptor?.isNone) = true →
        (forIn ops () fun (operation : RuntimeOp) () =>
          (do
            if let some name := operation.closureTarget? then
              unless (hashSetOfArray reuseExpectedWasmModule.closureDispatch).contains name do
                throw (SymbolicError.missingClosureTarget name)
            if let some descriptor := operation.closureDescriptor? then
              unless (hashSetOfArray reuseExpectedWasmModule.closureDescriptors).contains descriptor do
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
  simp only [reuseNoDupImportKeys, reuseNoDupFunctionNames, reuseNoDupExports,
    reuseNoDupInitializers, hImpNames, noDupImpNames, hExtNames, hDeclNames, noDupDecls]
  have hCD : reuseExpectedWasmModule.closureDispatch = #[] := rfl
  have hCDesc : reuseExpectedWasmModule.closureDescriptors = #[] := rfl
  simp only [hCD, hCDesc, noDupEmptyName, noDupEmptyDesc, Bind.bind, Except.bind,
    pure, Except.pure]
  erw [hClosCheck]
  have hExpLoop :
      (forIn reuseExpectedWasmModule.exports () fun (name : Name) () =>
        (do
          unless (hashSetOfArray (reuseExpectedWasmModule.functions.map (·.name))).contains name do
            throw (SymbolicError.unknownExport name)
          pure (ForInStep.yield ()) : Except SymbolicError (ForInStep Unit))) = Except.ok () := by
    rw [← Array.forIn_toList]
    have hExpList : reuseExpectedWasmModule.exports.toList = [reuseEntryName] := rfl
    rw [hExpList]
    simp only [List.forIn_cons, List.forIn_nil, hExpContains, ↓reduceIte,
      pure, Except.pure, Bind.bind, Except.bind]
  erw [hExpLoop]
  have hOpsEq : collectRuntimeOps reuseExpectedWasmModule.functions =
      reuseExpectedWasmModule.runtimeOperations := reuseCollectRuntimeOps
  rw [hOpsEq]
  exact except_eq_ok_unit (by decide +kernel)

private theorem reuseCacheValid :
    validateLazyCacheInitializers reuseExpectedWasmModule = .ok () :=
  except_eq_ok_unit (by decide +kernel)

private def uFVar (n : Nat) : FVarId := ⟨Name.num `_uniq n⟩

private theorem uFVar_ne {a b : Nat} (h : a ≠ b) : uFVar a ≠ uFVar b := by
  intro heq
  have hn : Name.num `_uniq a = Name.num `_uniq b := congrArg FVarId.name heq
  injection hn with _ hab
  exact h hab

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

private theorem foldl_insertDecl_get?
    (rows : List (Name × Signature)) (m : Std.HashMap Name Signature) (n : Name) :
    (rows.foldl (fun calls (name, sig) => insertDeclarationCall calls name sig) m).get? n =
      (m.get? n <|> (rows.find? (·.1 == n)).map (·.2)) := by
  induction rows generalizing m with
  | nil => simp
  | cons p rest ih =>
      rcases p with ⟨k, sig⟩
      simp only [List.foldl_cons, List.find?_cons]
      rw [ih]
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
        · have hBeq : (k == n) = false := beq_false_of_ne hkn
          simp [hBeq, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]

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

private def fvarEq (a b : FVarId) : Bool := a.name == b.name

private theorem fvarEq_eq {a b : FVarId} (h : fvarEq a b = true) : a = b := by
  cases a; cases b
  exact congrArg FVarId.mk (LawfulBEq.eq_of_beq h)

private theorem reuseFn0Valid :
    validateFunctionWithIndex reuseExpectedWasmModule.checkIndex reuseExpectedWasmModule
      reuseExpectedWasmModule.functions[0]! = .ok () := by
  have hVars : ((reuseExpectedWasmModule.functions[0]!.params ++
      reuseExpectedWasmModule.functions[0]!.locals).map (·.fst)) =
      #[uFVar 1, uFVar 2, uFVar 3, uFVar 4, uFVar 5, uFVar 6, uFVar 7, uFVar 8, uFVar 10, uFVar 12] :=
    arrayEqBy_eq fvarEq_eq (by decide +kernel)
  have noDupVars : firstDuplicateIndexed?
      #[uFVar 1, uFVar 2, uFVar 3, uFVar 4, uFVar 5, uFVar 6, uFVar 7, uFVar 8, uFVar 10, uFVar 12] = none :=
    firstDuplicateFVarIds_eq_none_of_nodup _ (by simp [List.nodup_cons, uFVar_ne])
  have hLabels : (collectLabels reuseExpectedWasmModule.functions[0]!.body).toArray =
      #[uFVar 11, uFVar 9] :=
    arrayEqBy_eq fvarEq_eq (by decide +kernel)
  have noDupLabels : firstDuplicateIndexed? #[uFVar 11, uFVar 9] = none :=
    firstDuplicateFVarIds_eq_none_of_nodup _ (by simp [List.nodup_cons, uFVar_ne])
  unfold validateFunctionWithIndex
  simp only [hVars, noDupVars, hLabels, noDupLabels]
  have hCheckEq :
      checkInstructions
        (validationContext reuseExpectedWasmModule.checkIndex reuseExpectedWasmModule
          reuseExpectedWasmModule.functions[0]!)
        (some []) reuseExpectedWasmModule.functions[0]!.body =
      checkInstructions
        { module := reuseExpectedWasmModule
          function := reuseExpectedWasmModule.functions[0]!
          locals := (reuseExpectedWasmModule.functions[0]!.params ++
            reuseExpectedWasmModule.functions[0]!.locals).toList }
        (some []) reuseExpectedWasmModule.functions[0]!.body := by
    apply checkInstructions_eq_of_used (c₁ := validationContext reuseExpectedWasmModule.checkIndex
        reuseExpectedWasmModule reuseExpectedWasmModule.functions[0]!)
      (c₂ := { module := reuseExpectedWasmModule
               function := reuseExpectedWasmModule.functions[0]!
               locals := (reuseExpectedWasmModule.functions[0]!.params ++
                 reuseExpectedWasmModule.functions[0]!.locals).toList }) rfl rfl
    · intro id
      simp only [validationContext, CheckContext.localKind?]
      rw [← Array.foldl_toList, foldl_localIndex_eq]
      · rw [findLocalKind_eq_find]
        simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_emptyWithCapacity]
      · have hN : ((reuseExpectedWasmModule.functions[0]!.params ++
            reuseExpectedWasmModule.functions[0]!.locals).toList.map (·.1.name)) =
            [Name.num `_uniq 1, Name.num `_uniq 2, Name.num `_uniq 3, Name.num `_uniq 4,
             Name.num `_uniq 5, Name.num `_uniq 6, Name.num `_uniq 7, Name.num `_uniq 8,
             Name.num `_uniq 10, Name.num `_uniq 12] := by decide +kernel
        rw [hN]; simp [List.nodup_cons]
      · intro p _; simp
    · intro tgt
      simp only [validationContext, CheckContext.callSignature?]
      exact checkIndex_callSignature_eq reuseExpectedWasmModule tgt
    · decide +kernel
  rw [hCheckEq]
  exact except_eq_ok_unit (by decide +kernel)

/-- Symbolic Wasm validation succeeds for the lowered `updateReuseBox` module. -/
theorem reuseWasmModule_valid :
    Fir.Wasm.validateModule reuseWasmModule = .ok () := by
  rw [reuseWasmModule_eq]
  unfold Fir.Wasm.validateModule
  simp only [reuseShapeValid, reuseCacheValid, Bind.bind, Except.bind]
  change reuseExpectedWasmModule.functions.toList.forM
    (validateFunctionWithIndex reuseExpectedWasmModule.checkIndex reuseExpectedWasmModule) = .ok ()
  have hList : reuseExpectedWasmModule.functions.toList =
      [reuseExpectedWasmModule.functions[0]!] := rfl
  rw [hList]
  simp only [List.forM, Bind.bind, Except.bind, reuseFn0Valid]
  rfl

/-- Concrete Talos Wasm32 module adapted directly from `reuseWasmModule`. -/
def reuseAdaptedModule : AdaptedModule :=
  match FirTalos.adapt reuseWasmModule with
  | .ok m => m
  | .error _ => { wasmModule := default, sourceMap := default }

/-- Explicit Talos `Wasm.Module` produced by adapting `reuseWasmModule`. -/
def reuseExpectedWasm : Wasm.Module :=
  { imports :=
      [ { module := "fir", name := "oproj_0", params := [.i32], results := [.i32] },
        { module := "fir", name := "uproj_1", params := [.i32], results := [.i32] },
        { module := "fir", name := "sproj_2", params := [.i32], results := [.i32] },
        { module := "fir", name := "is_shared_3", params := [.i32], results := [.i32] },
        { module := "fir", name := "inc_4", params := [.i32], results := [] },
        { module := "fir", name := "dec_5", params := [.i32], results := [] },
        { module := "fir", name := "alloc_ctor_6", params := [.i32], results := [.i32] },
        { module := "fir", name := "uset_7", params := [.i32, .i32], results := [] },
        { module := "fir", name := "sset_8", params := [.i32, .i32], results := [] },
        { module := "fir", name := "sset_9", params := [.i32, .i32], results := [] } ]
    funcs :=
      [ { params := [.i32, .i32]
          locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
          results := [.i32]
          body :=
            [ .localGet 0, .call 0, .localSet 2,
              .localGet 0, .call 1, .localSet 3,
              .localGet 0, .call 2, .localSet 4,
              .block 0 0
                [ .localGet 0, .call 3, .localSet 9,
                  .localGet 9, .const 0, .eq,
                  .iff 0 0
                    [ .localGet 0, .localGet 9, .localSet 6, .localSet 5, .br 1 ]
                    [ .localGet 9, .const 1, .eq,
                      .iff 0 0
                        [ .localGet 2, .call 4,
                          .localGet 0, .call 5,
                          .const 0, .localGet 9, .localSet 6, .localSet 5, .br 2 ]
                        [ .unreachable ] ] ],
              .block 0 0
                [ .localGet 6, .const 0, .eq,
                  .iff 0 0
                    [ .localGet 5, .localSet 7, .br 1 ]
                    [ .localGet 6, .const 1, .eq,
                      .iff 0 0
                        [ .localGet 2, .call 6, .localSet 8,
                          .localGet 8, .localGet 3, .call 7,
                          .localGet 8, .localGet 4, .call 8,
                          .localGet 8, .localSet 7, .br 2 ]
                        [ .unreachable ] ] ],
              .localGet 7, .localGet 1, .call 9,
              .localGet 7, .ret ] } ]
    exports :=
      [ { name := "Fir.Compiler.ControlReusePreservedScalar.updateReuseBox", funcIdx := 10 } ]
    memory := none
    memoryExports := []
    globals := [] }

mutual
private def toSmallWasmInstr : Wasm.Instruction → Option SmallWasmInstr
  | .localGet a => some (.localGet a)
  | .localSet a => some (.localSet a)
  | .const a => some (.const a)
  | .eq => some .eq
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
  | .eq, .eq => true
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
  | .eq => .eq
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

theorem reuseExpectedWasm_valid : reuseExpectedWasm.validate = .ok () :=
  except_eq_ok_unit (by decide +kernel)

theorem reuseAdaptedModule_eq_expected :
    FirTalos.adapt reuseWasmModule = .ok
      { wasmModule := reuseExpectedWasm
        sourceMap := {
          functionOrigins :=
            reuseExpectedWasmModule.imports.map (FunctionOrigin.import ·.key) ++
            reuseExpectedWasmModule.functions.map (FunctionOrigin.definition ·.name) } } := by
  unfold FirTalos.adapt
  rw [reuseWasmModule_valid]
  rw [reuseWasmModule_eq]
  have hFuncs :
      reuseExpectedWasmModule.functions.toList.mapM (FirTalos.function reuseExpectedWasmModule) =
      .ok reuseExpectedWasm.funcs :=
    exceptOkEq_eq (listEqBy_eq wasmFuncEq_eq) (by decide +kernel)
  simp only [hFuncs, Bind.bind, Except.bind, pure, Except.pure]
  have hImports :
      reuseExpectedWasmModule.imports.toList.map importDecl = reuseExpectedWasm.imports :=
    listEqBy_eq wasmImportEq_eq (by decide +kernel)
  have hExports :
      (reuseExpectedWasmModule.exports.toList.filterMap fun name =>
        (reuseExpectedWasmModule.functions.findIdx? (·.name == name)).map fun index =>
          { name := name.toString, funcIdx := reuseExpectedWasmModule.imports.size + index : Wasm.Export }) =
      reuseExpectedWasm.exports := by
    have hList : reuseExpectedWasmModule.exports.toList = [reuseEntryName] := rfl
    rw [hList]
    simp only [List.filterMap_cons, List.filterMap_nil, reuseEntryName_toString]
    exact listEqBy_eq wasmExportEq_eq (by decide +kernel)
  have hMod :
      ({ funcs := reuseExpectedWasm.funcs
         imports := reuseExpectedWasmModule.imports.toList.map importDecl
         exports := reuseExpectedWasmModule.exports.toList.filterMap fun name =>
           (reuseExpectedWasmModule.functions.findIdx? (·.name == name)).map fun index =>
             { name := name.toString, funcIdx := reuseExpectedWasmModule.imports.size + index : Wasm.Export }
         memory := reuseExpectedWasmModule.memory.map fun memory =>
           { pagesMin := memory.pagesMin
             pagesMax := memory.pagesMax
             data := reuseExpectedWasmModule.dataSegments.toList.map dataSegment }
         memoryExports := reuseExpectedWasmModule.memory.toList.filterMap fun memory =>
           memory.exportName.map fun name => (name, 0)
         globals := globalDecls reuseExpectedWasmModule } : Wasm.Module) = reuseExpectedWasm := by
    have hGlobals : globalDecls reuseExpectedWasmModule = [] := rfl
    rw [hImports, hExports, hGlobals]
    rfl
  rw [hMod, reuseExpectedWasm_valid]

theorem reuseAdaptedModule_adapted :
    FirTalos.adapt reuseWasmModule = .ok reuseAdaptedModule := by
  simp [reuseAdaptedModule, reuseAdaptedModule_eq_expected]

theorem reuseAdaptedModule_wasm_eq :
    reuseAdaptedModule.wasmModule = reuseExpectedWasm := by
  simp [reuseAdaptedModule, reuseAdaptedModule_eq_expected]

end Adaptation

/-- Real Wasm32-to-Talos `TargetBackend .bits32` running `Fir.Wasm.lower` and
`FirTalos.adapt` (enforcing both `Fir.Wasm.validateModule` and Talos
`Wasm.Module.validate`). -/
def reuseWasm32Backend : Fir.Compiler.TargetBackend .bits32 where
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

/-- Fixed compiled artifact for `updateReuseBox` through `Lcnf.compileEntry` →
`Fir.Wasm.lower` → `FirTalos.adapt`. -/
def reuseCompiledArtifact :
    Fir.Compiler.CompiledArtifact reuseWasm32Backend reuseProgram #[reuseEntryName] reuseEntryName where
  artifact := reuseAdaptedModule
  exportSymbol := (10 : Nat)
  abi := (([.i32, .i32], [.i32]) : List Wasm.ValueType × List Wasm.ValueType)
  compiled := by
    change (match Fir.Wasm.lower reuseProgram with
      | Except.error e => Except.error (reprStr e)
      | Except.ok wasmMod =>
          match FirTalos.adapt wasmMod with
          | Except.error e => Except.error (reprStr e)
          | Except.ok adapted =>
              if (#[reuseEntryName].all fun name =>
                  adapted.wasmModule.exports.any (·.name == name.toString)) then
                Except.ok adapted
              else
                Except.error "missing requested export") = Except.ok reuseAdaptedModule
    rw [reuseWasmModule_lowered]; dsimp only
    rw [reuseAdaptedModule_adapted]; dsimp only
    rw [reuseAdaptedModule_wasm_eq]
    have hAll : (#[reuseEntryName].all fun name =>
        reuseExpectedWasm.exports.any (·.name == name.toString)) = true := by
      simp [reuseExpectedWasm, reuseEntryName_toString]
    rw [hAll]
    rfl
  exported := by
    change (match reuseAdaptedModule.wasmModule.exports.find? (·.name == reuseEntryName.toString) with
      | none => none
      | some exp =>
          match reuseAdaptedModule.wasmModule.funcs[exp.funcIdx - reuseAdaptedModule.wasmModule.imports.length]? with
          | none => none
          | some fn => some (exp.funcIdx, (fn.params, fn.results))) =
      some (10, ([.i32, .i32], [.i32]))
    rw [reuseAdaptedModule_wasm_eq]
    simp [reuseExpectedWasm, reuseEntryName_toString]

/-! ## Section 2: Concrete Pure Wasm32 Talos Host Accessors -/

@[simp] theorem word32OfUInt32_ofNat (w : Word32) :
    word32OfUInt32 (UInt32.ofNat w.value) = w := by
  rcases w with ⟨val, hLt⟩
  have hLt' : val < UInt32.size := hLt
  simp [word32OfUInt32, Word32.ofUInt32, UInt32.toNat_ofNat_of_lt' hLt']

private theorem reuseExpectedWasm_imp0 :
    reuseExpectedWasm.imports[0]? = some { module := "fir", name := "oproj_0", params := [.i32], results := [.i32] } := rfl
private theorem reuseExpectedWasm_imp1 :
    reuseExpectedWasm.imports[1]? = some { module := "fir", name := "uproj_1", params := [.i32], results := [.i32] } := rfl
private theorem reuseExpectedWasm_imp2 :
    reuseExpectedWasm.imports[2]? = some { module := "fir", name := "sproj_2", params := [.i32], results := [.i32] } := rfl
private theorem reuseExpectedWasm_imp3 :
    reuseExpectedWasm.imports[3]? = some { module := "fir", name := "is_shared_3", params := [.i32], results := [.i32] } := rfl
private theorem reuseExpectedWasm_imp4 :
    reuseExpectedWasm.imports[4]? = some { module := "fir", name := "inc_4", params := [.i32], results := [] } := rfl
private theorem reuseExpectedWasm_imp5 :
    reuseExpectedWasm.imports[5]? = some { module := "fir", name := "dec_5", params := [.i32], results := [] } := rfl
private theorem reuseExpectedWasm_imp6 :
    reuseExpectedWasm.imports[6]? = some { module := "fir", name := "alloc_ctor_6", params := [.i32], results := [.i32] } := rfl
private theorem reuseExpectedWasm_imp7 :
    reuseExpectedWasm.imports[7]? = some { module := "fir", name := "uset_7", params := [.i32, .i32], results := [] } := rfl
private theorem reuseExpectedWasm_imp8 :
    reuseExpectedWasm.imports[8]? = some { module := "fir", name := "sset_8", params := [.i32, .i32], results := [] } := rfl
private theorem reuseExpectedWasm_imp9 :
    reuseExpectedWasm.imports[9]? = some { module := "fir", name := "sset_9", params := [.i32, .i32], results := [] } := rfl

private theorem reuseHostEnv_func0 : reuseHostEnv.funcs[0]? = some reuseHostFunc0 := rfl
private theorem reuseHostEnv_func1 : reuseHostEnv.funcs[1]? = some reuseHostFunc1 := rfl
private theorem reuseHostEnv_func2 : reuseHostEnv.funcs[2]? = some reuseHostFunc2 := rfl
private theorem reuseHostEnv_func3 : reuseHostEnv.funcs[3]? = some reuseHostFunc3 := rfl
private theorem reuseHostEnv_func4 : reuseHostEnv.funcs[4]? = some reuseHostFunc4 := rfl
private theorem reuseHostEnv_func5 : reuseHostEnv.funcs[5]? = some reuseHostFunc5 := rfl
private theorem reuseHostEnv_func6 : reuseHostEnv.funcs[6]? = some reuseHostFunc6 := rfl
private theorem reuseHostEnv_func7 : reuseHostEnv.funcs[7]? = some reuseHostFunc7 := rfl
private theorem reuseHostEnv_func8 : reuseHostEnv.funcs[8]? = some reuseHostFunc8 := rfl
private theorem reuseHostEnv_func9 : reuseHostEnv.funcs[9]? = some reuseHostFunc9 := rfl

/-! ## Section 3: Small-Step Soundness, Trace Preservation & Maximal-Run Semantics -/

private theorem isReuseAtomic_emitted {inst : Wasm.Instruction} (h : isReuseAtomic inst = true) :
    IsEmittedAtomicInstruction inst := by
  unfold isReuseAtomic at h
  split at h <;> first | trivial | cases h

/-- Soundness: every non-terminal transition of `reuseTargetStep` is a genuine
Talos `StructuredWasmStep`. -/
theorem reuseTargetStep_sound
    {mod : Wasm.Module} {env : Wasm.HostEnv ReuseHostState} {stepIdx : Nat}
    {st next : StructuredWasmState ReuseHostState}
    (hStep : reuseTargetStep mod env stepIdx st = .inr next) :
    StructuredWasmStep mod env st next :=
  FirTalos.GenericTargetMachine.targetStep_sound isReuseAtomic_emitted hStep

private theorem execOne_reuseAtomic_preserves_host
    {mod : Wasm.Module} {env : Wasm.HostEnv ReuseHostState}
    {st nextStore : Wasm.Store ReuseHostState} {locals nextLocals : Wasm.Locals}
    {inst : Wasm.Instruction}
    (hAt : isReuseAtomic inst = true)
    (hExec : Wasm.execOne 1 mod st locals inst env = .Fallthrough nextStore nextLocals) :
    nextStore.host = st.host := by
  unfold isReuseAtomic at hAt
  split at hAt
  · rename_i idx
    unfold Wasm.execOne at hExec
    cases h : locals.get idx <;> rw [h] at hExec <;> cases hExec; rfl
  · rename_i idx
    unfold Wasm.execOne at hExec
    cases hv : locals.values with
    | nil => rw [hv] at hExec; cases hExec
    | cons v vs =>
        rw [hv] at hExec; dsimp only at hExec
        cases hs : locals.set? idx v <;> rw [hs] at hExec <;> cases hExec; rfl
  · unfold Wasm.execOne at hExec; cases hExec; rfl
  · unfold Wasm.execOne at hExec
    cases hv : locals.values with
    | nil => rw [hv] at hExec; cases hExec
    | cons v1 rest1 =>
        rw [hv] at hExec
        cases v1 <;> try cases hExec
        cases rest1 with
        | nil => cases hExec
        | cons v2 rest2 =>
            cases v2 <;> cases hExec; rfl
  · unfold Wasm.execOne at hExec; cases hExec
  · cases hAt

/-- Every non-terminal step of `reuseTargetStep` on `reuseExpectedWasm` and
`reuseHostEnv` preserves both `trace` and `world` (pure runtime imports only). -/
theorem reuseTargetStep_preserves_trace_world
    {stepIdx : Nat} {st next : StructuredWasmState ReuseHostState}
    (hStep : reuseTargetStep reuseExpectedWasm reuseHostEnv stepIdx st = .inr next) :
    next.store.host.trace = st.store.host.trace ∧ next.store.host.world = st.store.host.world := by
  refine FirTalos.GenericTargetMachine.targetStep_store_rel
    (P := fun s₁ s₂ => s₂.host.trace = s₁.host.trace ∧ s₂.host.world = s₁.host.world)
    (fun _ => ⟨rfl, rfl⟩) ?_ ?_ hStep
  · intro id imp locals nextStore nextLocals hImp hExec
    unfold Wasm.execOne at hExec
    cases hRun : Wasm.run 0 reuseExpectedWasm id st.store locals.values reuseHostEnv <;>
      rw [hRun] at hExec <;> try cases hExec
    have hLt : id < 10 := by
      have := (List.getElem?_eq_some_iff.mp hImp).1
      simpa [reuseExpectedWasm] using this
    have hCases : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨
        id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold Wasm.run at hRun
      rw [reuseExpectedWasm_imp0, reuseHostEnv_func0] at hRun
      dsimp only [reuseHostFunc0, List.length] at hRun
      cases hA : (locals.values.take 1).reverse with
      | nil => rw [hA] at hRun; cases hRun
      | cons a as =>
          rw [hA] at hRun; cases a <;> cases as <;> try cases hRun
          dsimp only at hRun
          cases hOp : readObjectField st.store.host.mem _ 0 <;> rw [hOp] at hRun <;> cases hRun
          exact ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [reuseExpectedWasm_imp1, reuseHostEnv_func1] at hRun
      dsimp only [reuseHostFunc1, List.length] at hRun
      cases hA : (locals.values.take 1).reverse with
      | nil => rw [hA] at hRun; cases hRun
      | cons a as =>
          rw [hA] at hRun; cases a <;> cases as <;> try cases hRun
          dsimp only at hRun
          cases hOp : readUSizeSlot st.store.host.mem _ 1 <;> rw [hOp] at hRun <;> cases hRun
          exact ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [reuseExpectedWasm_imp2, reuseHostEnv_func2] at hRun
      dsimp only [reuseHostFunc2, List.length] at hRun
      cases hA : (locals.values.take 1).reverse with
      | nil => rw [hA] at hRun; cases hRun
      | cons a as =>
          rw [hA] at hRun; cases a <;> cases as <;> try cases hRun
          dsimp only at hRun
          cases hOp : readScalarUInt32Field st.store.host.mem _ 2 0 <;> rw [hOp] at hRun <;> cases hRun
          exact ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [reuseExpectedWasm_imp3, reuseHostEnv_func3] at hRun
      dsimp only [reuseHostFunc3, List.length] at hRun
      cases hA : (locals.values.take 1).reverse with
      | nil => rw [hA] at hRun; cases hRun
      | cons a as =>
          rw [hA] at hRun; cases a <;> cases as <;> try cases hRun
          dsimp only at hRun
          cases hOp : readIsShared st.store.host.mem _ <;> rw [hOp] at hRun <;> cases hRun
          exact ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [reuseExpectedWasm_imp4, reuseHostEnv_func4] at hRun
      dsimp only [reuseHostFunc4, List.length] at hRun
      cases hA : (locals.values.take 1).reverse with
      | nil => rw [hA] at hRun; cases hRun
      | cons a as =>
          rw [hA] at hRun; cases a <;> cases as <;> try cases hRun
          dsimp only at hRun
          cases hOp : incrementReference st.store.host.mem _ 1 true <;> rw [hOp] at hRun <;> cases hRun
          exact ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [reuseExpectedWasm_imp5, reuseHostEnv_func5] at hRun
      dsimp only [reuseHostFunc5, List.length] at hRun
      cases hA : (locals.values.take 1).reverse with
      | nil => rw [hA] at hRun; cases hRun
      | cons a as =>
          rw [hA] at hRun; cases a <;> cases as <;> try cases hRun
          dsimp only at hRun
          cases hOp : decrementReferenceOnce st.store.host.mem _ true <;> rw [hOp] at hRun <;> cases hRun
          exact ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [reuseExpectedWasm_imp6, reuseHostEnv_func6] at hRun
      dsimp only [reuseHostFunc6, List.length] at hRun
      cases hA : (locals.values.take 1).reverse with
      | nil => rw [hA] at hRun; cases hRun
      | cons a as =>
          rw [hA] at hRun; cases a <;> cases as <;> try cases hRun
          dsimp only at hRun
          cases hOp : allocateConstructor st.store.host.mem reuseCtorInfo _ with
          | ok res => rw [hOp] at hRun; cases hRun; exact ⟨rfl, rfl⟩
          | error err =>
              rw [hOp] at hRun
              cases err with
              | target tf => cases tf <;> cases hRun
              | _ => cases hRun
    · unfold Wasm.run at hRun
      rw [reuseExpectedWasm_imp7, reuseHostEnv_func7] at hRun
      dsimp only [reuseHostFunc7, List.length] at hRun
      cases hA : (locals.values.take 2).reverse with
      | nil => rw [hA] at hRun; cases hRun
      | cons a as =>
          rw [hA] at hRun; cases a <;> try cases hRun
          cases as with
          | nil => cases hRun
          | cons b bs =>
              cases b <;> cases bs <;> try cases hRun
              dsimp only at hRun
              cases hOp : writeUSizeSlot st.store.host.mem _ 1 _ <;> rw [hOp] at hRun <;> cases hRun
              exact ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [reuseExpectedWasm_imp8, reuseHostEnv_func8] at hRun
      dsimp only [reuseHostFunc8, List.length] at hRun
      cases hA : (locals.values.take 2).reverse with
      | nil => rw [hA] at hRun; cases hRun
      | cons a as =>
          rw [hA] at hRun; cases a <;> try cases hRun
          cases as with
          | nil => cases hRun
          | cons b bs =>
              cases b <;> cases bs <;> try cases hRun
              dsimp only at hRun
              cases hOp : writeScalarUInt32Field st.store.host.mem _ 2 0 _ <;> rw [hOp] at hRun <;> cases hRun
              exact ⟨rfl, rfl⟩
    · unfold Wasm.run at hRun
      rw [reuseExpectedWasm_imp9, reuseHostEnv_func9] at hRun
      dsimp only [reuseHostFunc9, List.length] at hRun
      cases hA : (locals.values.take 2).reverse with
      | nil => rw [hA] at hRun; cases hRun
      | cons a as =>
          rw [hA] at hRun; cases a <;> try cases hRun
          cases as with
          | nil => cases hRun
          | cons b bs =>
              cases b <;> cases bs <;> try cases hRun
              dsimp only at hRun
              cases hOp : writeScalarUInt32Field st.store.host.mem _ 2 4 _ <;> rw [hOp] at hRun <;> cases hRun
              exact ⟨rfl, rfl⟩
  · intro inst locals nextStore nextLocals hAt hExec
    have hHost := execOne_reuseAtomic_preserves_host hAt hExec
    exact ⟨by rw [hHost], by rw [hHost]⟩

/-- Shared executable step family for this control and host environment. -/
def reuseTargetMachineStep (n : Nat) (st : StructuredWasmState ReuseHostState) :=
  reuseTargetStep reuseExpectedWasm reuseHostEnv n st

/-- Indexed finite prefix supplied by the generic target machine. -/
def reuseTargetAtTime (st : StructuredWasmState ReuseHostState) :=
  FirTalos.GenericTargetMachine.atTime reuseTargetMachineStep st

/-- Completeness for the reuse client is inherited from the generic
i32 specialization of list-terminal machine completeness. -/
private theorem reuseTargetMachine_complete {mod env} :
    FirTalos.GenericTargetMachine.Complete isReuseAtomic
      (fun store => store.host.trace)
      (fun store w => .terminates store.host.trace store.host.world
        (store.host.mem, word32OfUInt32 w))
      classifyReuseTrap mod env :=
  FirTalos.GenericTargetMachine.complete isReuseAtomic
    (fun store => store.host.trace)
    (fun store w => .terminates store.host.trace store.host.world
      (store.host.mem, word32OfUInt32 w))
    classifyReuseTrap

@[simp] theorem reuseTargetAtTime_zero (st : StructuredWasmState ReuseHostState) :
    reuseTargetAtTime st 0 = .inr st := by
  simp [reuseTargetAtTime]

@[simp] theorem reuseTargetAtTime_succ_eq (st : StructuredWasmState ReuseHostState) (n : Nat) :
    reuseTargetAtTime st (n + 1) =
      match reuseTargetAtTime st n with
      | .inl b => .inl b
      | .inr s => reuseTargetMachineStep n s := by
  cases h : FirTalos.GenericTargetMachine.atTime reuseTargetMachineStep st n with
  | inl b => simp [reuseTargetAtTime, FirTalos.GenericTargetMachine.atTime_succ, h]
  | inr s => simp [reuseTargetAtTime, FirTalos.GenericTargetMachine.atTime_succ, h]

/-- Every live configuration reached at step `n` has a genuine `FinitePath` of
length `n` in Talos's `StructuredWasmStep`. -/
theorem reuseTargetAtTime_to_finitePath
    {st st' : StructuredWasmState ReuseHostState} {n : Nat}
    (hAt : reuseTargetAtTime st n = .inr st') :
    FinitePath (StructuredWasmStep reuseExpectedWasm reuseHostEnv) n st st' := by
  induction n generalizing st' with
  | zero =>
      rw [reuseTargetAtTime_zero] at hAt
      cases hAt
      exact .refl st
  | succ n ih =>
      rw [reuseTargetAtTime_succ_eq] at hAt
      cases hPrev : reuseTargetAtTime st n with
      | inl _ => rw [hPrev] at hAt; cases hAt
      | inr mid =>
          rw [hPrev] at hAt
          exact (ih hPrev).trans (.single (reuseTargetStep_sound hAt))

/-- Reuse path and run relations are the generic Talos path and run semantics. -/
abbrev ReuseTargetPath (st : StructuredWasmState ReuseHostState)
    (states : Nat → StructuredWasmState ReuseHostState) : Prop :=
  FirTalos.GenericTargetMachine.Path reuseTargetMachineStep st states

abbrev ReuseTargetRuns (st : StructuredWasmState ReuseHostState) :
    ReuseTargetBehavior → Prop :=
  FirTalos.GenericTargetMachine.Runs reuseTargetMachineStep
    (fun s => .silentDiverges s.store.host.trace s.store.host.world) st

namespace ReuseTargetPath

theorem atTime_eq {st states} (p : ReuseTargetPath st states) (n : Nat) :
    reuseTargetAtTime st n = .inr (states n) := by
  simpa [reuseTargetAtTime] using
    FirTalos.GenericTargetMachine.Path.atTime_eq p n

end ReuseTargetPath

namespace ReuseTargetRuns

export FirTalos.GenericTargetMachine.Runs (finite infinite)

theorem silent {st states} (p : ReuseTargetPath st states) :
    ReuseTargetRuns st (.silentDiverges st.store.host.trace st.store.host.world) :=
  FirTalos.GenericTargetMachine.Runs.infinite p

end ReuseTargetRuns

theorem reuseTargetRuns_total (st : StructuredWasmState ReuseHostState) :
    ∃ b, ReuseTargetRuns st b :=
  FirTalos.GenericTargetMachine.Runs.total st

theorem ReuseTargetRuns.unique {st b c}
    (x : ReuseTargetRuns st b) (y : ReuseTargetRuns st c) : b = c :=
  FirTalos.GenericTargetMachine.Runs.unique x y

/-! ## Section 4: Source/Target Contract Definitions & Strict `ReuseValidCut` -/

/-- Canonical Talos entry state for `updateReuseBox` (function index 10 = `funcs[0]`).
Wasm calling convention pushes parameters in order so stack top is `newMod`
above `boxWord`; `functionEntry` reverses `args.take 2` into locals `[boxWord, newMod]`. -/
def reuseTargetStart (init : ReuseTargetInit) : StructuredWasmState ReuseHostState :=
  StructuredWasmState.functionEntry
    reuseExpectedWasm.funcs[0]!
    (reuseInitialStore init.mem init.world)
    [.i32 init.newMod, .i32 (UInt32.ofNat init.boxWord.value)]

/-- Resolve export index `exp` in `mod` and construct the canonical Talos entry
state for `init`. Returns `none` if `exp` is an import or out of range. -/
def reuseTargetStartFor (mod : Wasm.Module) (exp : Nat)
    (init : ReuseTargetInit) : Option (StructuredWasmState ReuseHostState) :=
  if exp < mod.imports.length then none
  else
    (mod.funcs[exp - mod.imports.length]?).map fun fn =>
      StructuredWasmState.functionEntry fn
        (reuseInitialStore init.mem init.world)
        [.i32 init.newMod, .i32 (UInt32.ofNat init.boxWord.value)]

/-- Target behavioral relation for `updateReuseBox`, bound syntactically to the
compiled artifact `art` and export index `exp`: executes `art.wasmModule`
starting at its exported function `exp`. -/
def ReuseTargetBehaves (art : AdaptedModule) (exp : Nat)
    (init : ReuseTargetInit) (b : ReuseTargetBehavior) : Prop :=
  match reuseTargetStartFor art.wasmModule exp init with
  | none => b = .goesWrong #[]
  | some st => ReuseTargetRunsFor art.wasmModule st b

private theorem reuseTargetAtTimeFor_expected
    (st : StructuredWasmState ReuseHostState) (n : Nat) :
    reuseTargetAtTimeFor reuseExpectedWasm st n = reuseTargetAtTime st n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [reuseTargetAtTimeFor, reuseTargetAtTime_succ_eq, ih]
      rfl

private theorem reuseTargetRunsFor_expected_iff
    (st : StructuredWasmState ReuseHostState) (b : ReuseTargetBehavior) :
    ReuseTargetRunsFor reuseExpectedWasm st b ↔ ReuseTargetRuns st b := by
  constructor
  · intro h
    cases h with
    | finite hAt =>
        rw [reuseTargetAtTimeFor_expected] at hAt
        exact .finite hAt
    | silent p => exact .infinite ⟨p.start, p.follows⟩
  · intro h
    cases h with
    | @finite n b hAt =>
        change reuseTargetAtTime st n = .inl b at hAt
        rw [← reuseTargetAtTimeFor_expected] at hAt
        exact .finite hAt
    | infinite p hp =>
        cases hp
        exact .silent ⟨p.start, p.follows⟩

theorem reuseTargetBehaves_compiled
    (init : ReuseTargetInit) (b : ReuseTargetBehavior) :
    ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol init b ↔
      ReuseTargetRuns (reuseTargetStart init) b := by
  unfold ReuseTargetBehaves reuseTargetStartFor
  change (match (if (10 : Nat) < reuseAdaptedModule.wasmModule.imports.length then none
    else (reuseAdaptedModule.wasmModule.funcs[10 - reuseAdaptedModule.wasmModule.imports.length]?).map
      fun fn => StructuredWasmState.functionEntry fn (reuseInitialStore init.mem init.world)
        [.i32 init.newMod, .i32 (UInt32.ofNat init.boxWord.value)]) with
    | none => b = .goesWrong #[]
    | some st => ReuseTargetRunsFor reuseAdaptedModule.wasmModule st b) ↔ _
  rw [reuseAdaptedModule_wasm_eq]
  simpa [reuseExpectedWasm, reuseTargetStart] using
    reuseTargetRunsFor_expected_iff (reuseTargetStart init) b

/-- Source behavioral relation (`Fir.LeanIR.Spec.Executes` at `arch = .bits32`,
`stickyRcPolicy .bits32`). Works for every `srcOracle` (zero extern calls). -/
def ReuseSourceBehaves (srcOracle : Spec.ExternalOracle .bits32)
    (input : ReuseSourceInput) (b : Spec.Outcome .bits32) : Prop :=
  Spec.Executes reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
    reuseEntryName #[.object (.heap input.boxLoc), .scalar (.uint32 input.newMod)] input.rt b

/-- Shallow acyclic object-field invariant for `ReuseBox.obj`: admits both
tagged `Nat` immediates and live non-self heap constructors whose own object
fields are tagged immediates. -/
abbrev ShallowObjValue (h : Spec.Heap .bits32) (boxLoc : Spec.Location) : Spec.Value .bits32 → Prop
  | Spec.Value.object (.tagged _ _) => True
  | Spec.Value.object (.heap l) =>
      l ≠ boxLoc ∧
      ∃ cell c, h[l]? = some cell ∧ cell.live = true ∧ cell.object = .ctor c ∧
        ∀ (i : Nat) (v : Spec.Value .bits32), c.objectFields[i]? = some v →
          ∃ p b, v = Spec.Value.object (.tagged p b)
  | _ => False

/-- Legal `bits32` inputs to `updateReuseBox`: empty initial trace & globals,
a live `ReuseBox.mk` heap constructor at `input.boxLoc` (admitting exclusive
`rc = 1`, shared `rc > 1`, persistent, and sticky-frozen `frozen = true` cells!)
with initialized `obj`, `keepU`, and `keepS`, and a `SpecHeapRel`-realizable heap. -/
def ReuseLegalInput (abi : reuseWasm32Backend.EntryAbi) (input : ReuseSourceInput) : Prop :=
  abi = ([.i32, .i32], [.i32]) ∧
  input.rt.trace = #[] ∧
  input.rt.globals = [] ∧
  (∃ cell c objVal keepU keepS,
    input.rt.heap[input.boxLoc]? = some cell ∧
    cell.live = true ∧
    cell.object = .ctor c ∧
    c.tag = 0 ∧
    c.objectFields = #[objVal] ∧
    ShallowObjValue input.rt.heap input.boxLoc objVal ∧
    c.usizeFields = #[some keepU] ∧
    c.scalarBytes.size = 8 ∧
    c.read 2 0 .uint32 = .ok (.uint32 keepS)) ∧
  (∃ mem addrMap, SpecHeapRel input.rt.heap mem addrMap)

/-- Start-state relation between source `ReuseSourceInput` and target `ReuseTargetInit`. -/
def ReuseRelatedStart
    (_art : CompiledArtifact reuseWasm32Backend reuseProgram #[reuseEntryName] reuseEntryName)
    (input : ReuseSourceInput) (init : ReuseTargetInit) : Prop :=
  init.newMod = input.newMod ∧
  init.world = input.rt.world ∧
  ∃ addrMap, SpecHeapRel input.rt.heap init.mem addrMap ∧
    SpecObjectRel addrMap init.boxWord (.object (.heap input.boxLoc))

/-- Result relation connecting concrete `(MemoryState × Word32)` return values
to `Spec.ObservableValue .bits32` via `SpecHeapRel` and `SpecObjectRel`. -/
def ReuseResultRel (tRes : MemoryState × Word32) (sRes : Spec.ObservableValue .bits32) : Prop :=
  ∃ h addrMap v,
    SpecHeapRel h tRes.1 addrMap ∧
    SpecObjectRel addrMap tRes.2 v ∧
    Spec.observe h v = .ok sRes

/-- Strict run-indexed `ValidCut` for `.heapMemory` exhaustion: asserts an
actual `FinitePath` of exact length `ev.stepIndex` in Talos's
`StructuredWasmStep` from `reuseTargetStart init` to a reached Talos state `st`
whose next instruction is the exact constructor-allocation import (`.call 6`)
and where `SpecAllocExhaustedCut` holds for the FIXED `reuseCtorInfo` and its
operand on the stack. -/
def ReuseValidCut (init : ReuseTargetInit)
    (tTrace : Array (Spec.Event .bits32)) (tWorld : Nat) (ev : ExhaustionWitness) : Prop :=
  ∃ (st : StructuredWasmState ReuseHostState) (locals : Wasm.Locals)
      (rest : Wasm.Program) (field : Word32) (values : List Wasm.Value),
    FinitePath (StructuredWasmStep reuseExpectedWasm reuseHostEnv)
      ev.stepIndex (reuseTargetStart init) st ∧
    st.control = .running locals (.call 6 :: rest) ∧
    locals.values = .i32 (UInt32.ofNat field.value) :: values ∧
    SpecAllocExhaustedCut st.store.host.mem reuseCtorInfo #[field]
      st.store.host.trace st.store.host.world ev.stepIndex tTrace tWorld ev

/-- Non-vacuous cut soundness: every `ReuseValidCut` necessarily requests the
exact 48-byte `ReuseBox.mk` allocation and occurs in a reached state with fewer
than 48 bytes of remaining 32-bit address space. -/
theorem reuseValidCut_sound
    {init : ReuseTargetInit} {tTrace : Array (Spec.Event .bits32)}
    {tWorld : Nat} {ev : ExhaustionWitness}
    (hCut : ReuseValidCut init tTrace tWorld ev) :
    ev.requested = 48 ∧ ev.available < 48 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hReq, _, _⟩ := hCut
  rw [reuseCtorInfo_allocBytes] at hReq
  exact ⟨hReq, hReq ▸ ev.exceeded⟩

/-- Convert the control's allocation witness into the shared generic cut. The
trap state is reconstructed directly from the failed `allocateConstructor`
operation carried by `SpecAllocExhaustedCut`. -/
private theorem reuseValidCut_to_generic
    {init : ReuseTargetInit} {tTrace : Array (Spec.Event .bits32)}
    {tWorld : Nat} {ev : ExhaustionWitness}
    (hCut : ReuseValidCut init tTrace tWorld ev) :
    ∃ cut : FirTalos.GenericTargetMachine.ValidCut classifyReuseTrap
        reuseExpectedWasm reuseHostEnv (reuseTargetStart init) ev.stepIndex,
      classifyReuseTrap ev.stepIndex cut.trapStore =
        .exhausted tTrace tWorld { ev with operation := "allocateConstructor" } := by
  obtain ⟨st, locals, rest, field, values, path, control, valuesEq, allocCut⟩ := hCut
  obtain ⟨traceEq, worldEq, kindEq, indexEq, requestedEq, availableEq, alloc⟩ := allocCut
  obtain ⟨requestedEnd, failedAlloc⟩ := alloc
  let trapStore : Wasm.Store ReuseHostState :=
    { st.store with host := { st.store.host with
        lastTrap? := some (.heapExhausted reuseCtorInfo #[field] requestedEnd) } }
  have execTrap : Wasm.execOne 1 reuseExpectedWasm st.store locals (.call 6) reuseHostEnv =
      .Trap trapStore "heap exhausted" := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp6, reuseHostEnv_func6, valuesEq]
    simp [reuseHostFunc6, failedAlloc, trapStore]
  have availableLt : wordModulus - st.store.host.mem.heapCursor <
      (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes := by
    simpa [availableEq, requestedEq] using ev.exceeded
  let cut : FirTalos.GenericTargetMachine.ValidCut classifyReuseTrap
      reuseExpectedWasm reuseHostEnv (reuseTargetStart init) ev.stepIndex :=
    { state := st
      locals := locals
      rest := rest
      id := 6
      imp := { module := "fir", name := "alloc_ctor_6", params := [.i32], results := [.i32] }
      trapStore := trapStore
      message := "heap exhausted"
      path := path
      control := control
      imported := reuseExpectedWasm_imp6
      failed := execTrap }
  refine ⟨cut, ?_⟩
  change classifyReuseTrap ev.stepIndex trapStore =
    .exhausted tTrace tWorld { ev with operation := "allocateConstructor" }
  cases ev with
  | mk kind operation index requested available exceeded =>
      simp [classifyReuseTrap, trapStore, availableLt, failedAlloc, traceEq, worldEq]
      exact ⟨kindEq.symm, requestedEq.symm, availableEq.symm⟩

/-- Shared strict-cut theorem specialized to the reusable control machine. -/
private theorem reuseGenericCut_is_real
    {init : ReuseTargetInit} {ev : ExhaustionWitness}
    (cut : FirTalos.GenericTargetMachine.ValidCut classifyReuseTrap
      reuseExpectedWasm reuseHostEnv (reuseTargetStart init) ev.stepIndex)
    (noWrong : ∀ tr, FirTalos.GenericTargetMachine.atTime
      (fun n st => FirTalos.GenericTargetMachine.targetStep isReuseAtomic
        (fun store => store.host.trace)
        (fun store w => .terminates store.host.trace store.host.world
          (store.host.mem, word32OfUInt32 w))
        classifyReuseTrap reuseExpectedWasm reuseHostEnv n st)
      (reuseTargetStart init) ev.stepIndex ≠ .inl (.goesWrong tr)) :
    FirTalos.GenericTargetMachine.Runs
      (fun n st => FirTalos.GenericTargetMachine.targetStep isReuseAtomic
        (fun store => store.host.trace)
        (fun store w => .terminates store.host.trace store.host.world
          (store.host.mem, word32OfUInt32 w))
        classifyReuseTrap reuseExpectedWasm reuseHostEnv n st)
      (fun st => .silentDiverges st.store.host.trace st.store.host.world)
      (reuseTargetStart init) (classifyReuseTrap ev.stepIndex cut.trapStore) := by
  exact FirTalos.GenericTargetMachine.cut_is_real
    isReuseAtomic
    (fun store => store.host.trace)
    (fun store w => .terminates store.host.trace store.host.world
      (store.host.mem, word32OfUInt32 w))
    classifyReuseTrap
    (fun st => .silentDiverges st.store.host.trace st.store.host.world)
    (mod := reuseExpectedWasm) (env := reuseHostEnv)
    (start := reuseTargetStart init) (stepIdx := ev.stepIndex)
    (reuseTargetMachine_complete (mod := reuseExpectedWasm) (env := reuseHostEnv))
    cut noWrong

/-- Headroom sufficiency predicate for `NoExhaustionWithinHeadroom`:
- On the **exclusive in-place reuse path** (`cell.exclusive = true`): **0 extra
  bytes** of linear memory are required!
- On the **shared / persistent / sticky-frozen path**: remaining 32-bit address
  space covers the 48-byte `ReuseBox.mk` constructor allocation. -/
def ReuseFitsHeadroom (input : ReuseSourceInput) (init : ReuseTargetInit) : Prop :=
  (∃ cell, input.rt.heap[input.boxLoc]? = some cell ∧ cell.exclusive = true) ∨
  init.mem.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus

/-! ## Section 5: Source and Target Operational Simulation -/

section Simulation

private theorem reuseProgram_find_entry :
    reuseProgram.findDecl? reuseEntryName = some reuseProgram.decls[0]! := rfl

private theorem array_mapM_singleton {α β ε : Type} (f : α → Except ε β) (a : α) (b : β)
    (h : f a = .ok b) : (#[a]).mapM f = .ok #[b] := by
  simp [Array.mapM_eq_mapM_toList, h, Bind.bind, Except.bind, pure, Except.pure]; rfl

private theorem array_mapM_pair {α β ε : Type} (f : α → Except ε β) (a₁ a₂ : α) (b₁ b₂ : β)
    (h₁ : f a₁ = .ok b₁) (h₂ : f a₂ = .ok b₂) : (#[a₁, a₂]).mapM f = .ok #[b₁, b₂] := by
  simp [Array.mapM_eq_mapM_toList, h₁, h₂, Bind.bind, Except.bind, pure, Except.pure]; rfl

private theorem specAtTime_succ {srcOracle : Spec.ExternalOracle .bits32}
    {st mid : Spec.State .bits32} {n : Nat}
    (hPrev : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st n = .inr mid) :
    Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st (n + 1) =
      Spec.step reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle mid := by
  rw [Spec.atTime, hPrev]

/-- Unpack `ShallowObjValue` into an explicit `Spec.ObjectRef .bits32`. -/
private theorem shallowObjValue_isObject {h : Spec.Heap .bits32} {boxLoc : Spec.Location}
    {v : Spec.Value .bits32} (hSh : ShallowObjValue h boxLoc v) :
    ∃ ref : Spec.ObjectRef .bits32, v = .object ref := by
  cases v with
  | object ref => exact ⟨ref, rfl⟩
  | scalar _ => exact False.elim hSh
  | erased => exact False.elim hSh

/-- `ShallowObjValue` implies `Spec.retains h objVal 1 true` always succeeds and
preserves the `boxLoc` cell's liveness, exclusivity, and constructor payload. -/
private theorem shallowObjValue_retains {h : Spec.Heap .bits32} {boxLoc : Spec.Location}
    {objVal : Spec.Value .bits32} (hSh : ShallowObjValue h boxLoc objVal) :
    ∃ h', Spec.retains h objVal 1 true = .ok h' ∧
      h'.size = h.size ∧
      h'[boxLoc]? = h[boxLoc]? ∧
      ShallowObjValue h' boxLoc objVal := by
  cases objVal with
  | scalar _ => exact False.elim hSh
  | erased => exact False.elim hSh
  | object ref =>
      cases ref with
      | tagged p b =>
          exact ⟨h, rfl, rfl, rfl, trivial⟩
      | heap l =>
          obtain ⟨hNe, cell, c, hAt, hLive, hObj, hFields⟩ := hSh
          have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
          have hLv : Spec.live h l = .ok cell := spec_live_iff.mpr ⟨hAt, hLive⟩
          refine ⟨h.setIfInBounds l (cell.retain 1), ?_, array_size_setIfInBounds _ _ _,
            array_getElem?_setIfInBounds_other _ _ (Ne.symm hNe), hNe, cell.retain 1, c,
            array_getElem?_setIfInBounds_same _ _ hLt, ?_, ?_, hFields⟩
          · unfold Spec.retains Spec.ensure
            simp [hLv, Bind.bind, Except.bind, pure, Except.pure]
          · unfold Spec.HeapCell.retain
            split
            · exact hLive
            · split <;> exact hLive
          · unfold Spec.HeapCell.retain
            split
            · exact hObj
            · split <;> exact hObj

/-- `Spec.observeAt` succeeds on any `ShallowObjValue` at depth ≥ 1 (or any depth for tagged). -/
private theorem observeAt_shallowObjValue {h : Spec.Heap .bits32} {boxLoc : Spec.Location}
    {objVal : Spec.Value .bits32} (hSh : ShallowObjValue h boxLoc objVal)
    {d : Nat} (hd : ∀ l, objVal = .object (.heap l) → 1 ≤ d) :
    ∃ obs, Spec.observeAt d h objVal = .ok obs := by
  cases objVal with
  | scalar _ => exact False.elim hSh
  | erased => exact False.elim hSh
  | object ref =>
      cases ref with
      | tagged p b => exact ⟨.tagged p, by simp [Spec.observeAt]⟩
      | heap l =>
          obtain ⟨_, cell, c, hAt, hLive, hObj, hFields⟩ := hSh
          have hDPos : 1 ≤ d := hd l rfl
          obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hDPos
          have hLv : Spec.live h l = .ok cell := spec_live_iff.mpr ⟨hAt, hLive⟩
          have hMap : ∃ obsList, c.objectFields.toList.mapM (Spec.observeAt d' h) = .ok obsList := by
            have hAll : ∀ x ∈ c.objectFields.toList, ∃ o, Spec.observeAt d' h x = .ok o := by
              intro x hx
              obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hx
              have hArr : c.objectFields[i]? = some x := by
                rw [Array.getElem?_eq_getElem (by simpa using hi)]
                exact congrArg some hEq
              obtain ⟨p, b, rfl⟩ := hFields i x hArr
              exact ⟨.tagged p, by simp [Spec.observeAt]⟩
            generalize hListEq : c.objectFields.toList = xs at hAll
            clear hListEq hFields hAt hLive hObj hLv
            induction xs with
            | nil => exact ⟨[], rfl⟩
            | cons x xs ih =>
                obtain ⟨o, ho⟩ := hAll x (List.mem_cons_self ..)
                obtain ⟨os, hos⟩ := ih (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
                exact ⟨o :: os, by simp [ho, hos, Bind.bind, Except.bind, pure, Except.pure]⟩
          obtain ⟨obsList, hObsList⟩ := hMap
          refine ⟨.ctor c.tag obsList c.usizeFields c.scalarBytes, ?_⟩
          simp [Spec.observeAt, hLv, hObj, hObsList, Bind.bind, Except.bind, pure, Except.pure]

/-- `Spec.observe` succeeds on a live `ReuseBox.mk` constructor with a `ShallowObjValue` field. -/
private theorem observe_reuseBox {h : Spec.Heap .bits32} {loc : Spec.Location}
    {cell : Spec.HeapCell .bits32} {c : Spec.Constructor .bits32} {objVal : Spec.Value .bits32}
    (hAt : h[loc]? = some cell) (hLive : cell.live = true) (hObj : cell.object = .ctor c)
    (hFields : c.objectFields = #[objVal]) (hSh : ShallowObjValue h loc objVal) :
    ∃ obs, Spec.observe h (.object (.heap loc)) = .ok obs := by
  have hLt : loc < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
  have hSizePos : 1 ≤ h.size := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hLt)
  obtain ⟨d, hSzEq⟩ := Nat.exists_eq_add_of_le' hSizePos
  have hDGe1 : ∀ l, objVal = .object (.heap l) → 1 ≤ d := by
    intro l hEq
    rw [hEq] at hSh
    obtain ⟨hNe, cell', _, hAt', _, _, _⟩ := hSh
    have hLt' : l < d + 1 := hSzEq ▸ (Array.getElem?_eq_some_iff.mp hAt').1
    have hLt0 : loc < d + 1 := hSzEq ▸ hLt
    cases d with
    | zero =>
        have hl0 : l = 0 := Nat.lt_one_iff.mp hLt'
        have hloc0 : loc = 0 := Nat.lt_one_iff.mp hLt0
        exact False.elim (hNe (hl0.trans hloc0.symm))
    | succ d' => exact Nat.succ_le_succ (Nat.zero_le d')
  obtain ⟨objObs, hObjObs⟩ := observeAt_shallowObjValue hSh hDGe1
  have hLv : Spec.live h loc = .ok cell := spec_live_iff.mpr ⟨hAt, hLive⟩
  refine ⟨.ctor c.tag [objObs] c.usizeFields c.scalarBytes, ?_⟩
  unfold Spec.observe
  rw [hSzEq]
  simp [Spec.observeAt, hLv, hObj, hFields, hObjObs, Bind.bind, Except.bind, pure, Except.pure]

/-- Exact 4-iteration unrolling of `forIn [:4]` in `Spec.Exec` for `UInt32` scalar writes. -/
private theorem forIn_range4_exec_yield {α : Type} (init : α) (f : Nat → α → α) :
    (forIn (m := Spec.Exec) [:4] init fun i s => .ok (ForInStep.yield (f i s))) =
    .ok (f 3 (f 2 (f 1 (f 0 init)))) := by
  simp [List.range'_succ]
  rfl

/-- Exact 4-iteration unrolling of `forIn [:4]` in `Spec.Exec` when each step yields `s0..s3`. -/
private theorem forIn_range4_exec_ok {α : Type} {init : α} {step : Nat → α → Spec.Exec (ForInStep α)}
    {s0 s1 s2 s3 : α}
    (h0 : step 0 init = .ok (ForInStep.yield s0))
    (h1 : step 1 s0 = .ok (ForInStep.yield s1))
    (h2 : step 2 s1 = .ok (ForInStep.yield s2))
    (h3 : step 3 s2 = .ok (ForInStep.yield s3)) :
    forIn (m := Spec.Exec) [:4] init step = .ok s3 := by
  simp [List.range'_succ, h0, h1, h2, h3, Bind.bind, Except.bind]
  rfl

/-- Helper: `c.write 2 4 (.uint32 newMod)` succeeds whenever `c` is a `ReuseBox.mk`
(`objectFields.size = 1`, `usizeFields.size = 1`, `scalarBytes.size = 8`). -/
private theorem reuseBox_write_modS_ok (c : Spec.Constructor .bits32)
    (hObjSz : c.objectFields.size = 1) (hUSz : c.usizeFields.size = 1) (hSSz : c.scalarBytes.size = 8)
    (newMod : UInt32) :
    ∃ c', c.write 2 4 (.uint32 newMod) = .ok c' ∧
      c'.tag = c.tag ∧ c'.objectFields = c.objectFields ∧ c'.usizeFields = c.usizeFields ∧
      c'.scalarBytes.size = 8 := by
  unfold Spec.Constructor.write
  dsimp only [Spec.ScalarValue.type]
  have hW : c.width 2 4 .uint32 = .ok 4 := by
    unfold Spec.Constructor.width Spec.ensure
    simp [ScalarType.byteWidth, hObjSz, hUSz, hSSz, Functor.map, Except.map]
    rfl
  rw [hW]
  dsimp only [Bind.bind, Except.bind, pure, Except.pure]
  let f : Nat → Array (Option UInt8) → Array (Option UInt8) :=
    fun i arr => arr.setIfInBounds (4 + i)
      (some ((Spec.ScalarValue.uint32 (a := .bits32) newMod).bits / 256 ^ i).toUInt8)
  have hLoop := forIn_range4_exec_yield c.scalarBytes f
  refine ⟨{ c with scalarBytes := f 3 (f 2 (f 1 (f 0 c.scalarBytes))) }, ?_, rfl, rfl, rfl, ?_⟩
  · rw [hLoop]
  · simp [f, hSSz]

/-- Helper: `c.write 2 0 (.uint32 keepS)` succeeds on a freshly allocated `ReuseBox.mk`. -/
private theorem reuseBox_write_keepS_ok (c : Spec.Constructor .bits32)
    (hObjSz : c.objectFields.size = 1) (hUSz : c.usizeFields.size = 1) (hSSz : c.scalarBytes.size = 8)
    (keepS : UInt32) :
    ∃ c', c.write 2 0 (.uint32 keepS) = .ok c' ∧
      c'.tag = c.tag ∧ c'.objectFields = c.objectFields ∧ c'.usizeFields = c.usizeFields ∧
      c'.scalarBytes.size = 8 := by
  unfold Spec.Constructor.write
  dsimp only [Spec.ScalarValue.type]
  have hW : c.width 2 0 .uint32 = .ok 4 := by
    unfold Spec.Constructor.width Spec.ensure
    simp [ScalarType.byteWidth, hObjSz, hUSz, hSSz, Functor.map, Except.map]
    rfl
  rw [hW]
  dsimp only [Bind.bind, Except.bind, pure, Except.pure]
  let f : Nat → Array (Option UInt8) → Array (Option UInt8) :=
    fun i arr => arr.setIfInBounds (0 + i)
      (some ((Spec.ScalarValue.uint32 (a := .bits32) keepS).bits / 256 ^ i).toUInt8)
  have hLoop := forIn_range4_exec_yield c.scalarBytes f
  refine ⟨{ c with scalarBytes := f 3 (f 2 (f 1 (f 0 c.scalarBytes))) }, ?_, rfl, rfl, rfl, ?_⟩
  · rw [hLoop]
  · simp [f, hSSz]

/-- Helper: concrete `readScalarField` for `.uint32` recovers `readScalarUInt32Field`. -/
private theorem readScalarUInt32Field_of_readScalarField
    {state : MemoryState} {obj : Word32} {slot off : Nat} {v : UInt32}
    {cv : ConcreteValue} {addrMap : AddrMap}
    (hRd : readScalarField state obj slot off .uint32 = .ok cv)
    (hRel : SpecValueRel addrMap cv (.scalar (.uint32 v))) :
    readScalarUInt32Field state obj slot off = .ok v := by
  cases hRel
  simp only [readScalarField, Except.map] at hRd
  cases hU : readScalarUInt32Field state obj slot off with
  | error e => rw [hU] at hRd; cases hRd
  | ok v' =>
      rw [hU] at hRd
      simp only [Except.ok.injEq, ConcreteValue.word32.injEq] at hRd
      have hEq : v' = v := by
        apply UInt32.toNat_inj.mp
        have hVal := congrArg Word32.value hRd
        simpa [Word32.ofUInt32] using hVal
      rw [hEq]

/-- Helper: concrete `writeScalarField` for `.uint32` unfolds directly to `writeScalarUInt32Field`. -/
private theorem writeScalarUInt32Field_of_writeScalarField
    {state state' : MemoryState} {obj : Word32} {slot off : Nat} {v : UInt32}
    (hWr : writeScalarField state obj slot off (.word32 (Word32.ofUInt32 v)) .uint32 = .ok state') :
    writeScalarUInt32Field state obj slot off v = .ok state' := by
  have hOf : UInt32.ofNat (Word32.ofUInt32 v).value = v := by
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt32]
  simpa [writeScalarField, hOf] using hWr

/-- Helper: `Spec.release` on a non-exclusive live cell (shared `rc > 1`,
persistent, or sticky-frozen) always succeeds without deallocating any cell! -/
private theorem spec_release_nonExclusive
    {h : Spec.Heap .bits32} {loc : Spec.Location} {cell : Spec.HeapCell .bits32}
    (hAt : h[loc]? = some cell) (hLive : cell.live = true) (hNotExcl : cell.exclusive = false)
    (hRcPos : cell.persistent = false → cell.frozen = false → 0 < cell.rc) :
    ∃ h', Spec.release h (.object (.heap loc)) true none = .ok h' ∧
      h'.size = h.size ∧
      (∀ l' cell', l' ≠ loc → (h'[l']? = some cell' ↔ h[l']? = some cell')) ∧
      (h'[loc]? = some (if cell.persistent || cell.frozen then cell else { cell with rc := cell.rc - 1 })) := by
  have hLt : loc < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
  have hSzPos : 1 ≤ h.size := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hLt)
  obtain ⟨d, hSzEq⟩ := Nat.exists_eq_add_of_le' hSzPos
  have hLv : Spec.live h loc = .ok cell := spec_live_iff.mpr ⟨hAt, hLive⟩
  by_cases hPF : cell.persistent || cell.frozen
  · refine ⟨h, ?_, rfl, ?_, by simp [hPF, hAt]⟩
    · unfold Spec.release
      dsimp only
      rw [hSzEq]
      unfold Spec.releaseAt
      simp [hLv, hPF, Bind.bind, Except.bind, pure, Except.pure]
    · intro l' cell' _; exact Iff.rfl
  · have hPersF : cell.persistent = false := by
      cases hp : cell.persistent <;> simp [hp] at hPF ⊢
    have hFrozF : cell.frozen = false := by
      cases hf : cell.frozen <;> simp [hf] at hPF ⊢
    have hPos : 0 < cell.rc := hRcPos hPersF hFrozF
    have hNe1 : cell.rc ≠ 1 := by
      intro h1
      have hEx : cell.exclusive = true := by
        simp [Spec.HeapCell.exclusive, hLive, hPersF, hFrozF, h1]
      rw [hEx] at hNotExcl; cases hNotExcl
    have hGt1 : 1 < cell.rc := by omega
    refine ⟨h.setIfInBounds loc { cell with rc := cell.rc - 1 }, ?_, array_size_setIfInBounds _ _ _, ?_,
      by simp [hPF, array_getElem?_setIfInBounds_same _ _ hLt]⟩
    · unfold Spec.release
      dsimp only
      rw [hSzEq]
      unfold Spec.releaseAt
      simp [hLv, hPersF, hFrozF, hPos, hGt1, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
    · intro l' cell' hNe
      rw [array_getElem?_setIfInBounds_other _ _ hNe]

/-! #### Fast O(1) Target Helper Steps -/

private theorem reuseTargetAtTime_succ
    (st mid : StructuredWasmState ReuseHostState) (n : Nat)
    (hPrev : reuseTargetAtTime st n = .inr mid) :
    reuseTargetAtTime st (n + 1) =
      reuseTargetStep reuseExpectedWasm reuseHostEnv n mid := by
  rw [reuseTargetAtTime_succ_eq, hPrev]
  rfl

private theorem reuseStep_localGet (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals) (idx : Nat) (v : Wasm.Value)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hGet : locals.get idx = some v) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.localGet idx :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := v :: locals.values } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isReuseAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.localGet idx) reuseHostEnv =
      .Fallthrough st { locals with values := v :: locals.values } := by
    unfold Wasm.execOne; rw [hGet]
  rw [hEx]

private theorem reuseStep_localSet (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals s' : Wasm.Locals) (idx : Nat)
    (v : Wasm.Value) (vs : List Wasm.Value) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame)
    (hVals : locals.values = v :: vs) (hSet : locals.set? idx v = some s') :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.localSet idx :: rest), frames⟩ =
    .inr ⟨st, .running { s' with values := vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isReuseAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.localSet idx) reuseHostEnv =
      .Fallthrough st { s' with values := vs } := by
    unfold Wasm.execOne; rw [hVals]; dsimp only; rw [hSet]
  rw [hEx]

private theorem reuseStep_const (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals) (c : UInt32)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.const c :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 c :: locals.values } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isReuseAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.const c) reuseHostEnv =
      .Fallthrough st { locals with values := .i32 c :: locals.values } := by
    unfold Wasm.execOne; rfl
  rw [hEx]

private theorem reuseStep_eq (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals) (a b : UInt32)
    (vs : List Wasm.Value) (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = .i32 b :: .i32 a :: vs) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.eq :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 (if a = b then 1 else 0) :: vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, isReuseAtomic]
  simp only [↓reduceIte]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals .eq reuseHostEnv =
      .Fallthrough st { locals with values := .i32 (if a = b then 1 else 0) :: vs } := by
    unfold Wasm.execOne; rw [hVals]
  rw [hEx]

private theorem reuseStep_block (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (body rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.block 0 0 body [] [] :: rest), frames⟩ =
    .inr ⟨st, .running locals body, .label 0 locals.values rest :: frames⟩ := by
  simp [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]

private theorem reuseStep_iff_zero (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals) (vs : List Wasm.Value)
    (thenBody elseBody rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = .i32 0 :: vs) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.iff 0 0 thenBody elseBody [] [] :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := vs } elseBody, .label 0 vs rest :: frames⟩ := by
  simp [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, hVals]

private theorem reuseStep_iff_one (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals) (vs : List Wasm.Value)
    (thenBody elseBody rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hVals : locals.values = .i32 1 :: vs) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.iff 0 0 thenBody elseBody [] [] :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := vs } thenBody, .label 0 vs rest :: frames⟩ := by
  simp [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal, hVals]

private theorem reuseStep_br (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals) (level : Nat)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.br level :: rest), frames⟩ =
    .inr ⟨st, .breaking level locals, frames⟩ := rfl

private theorem reuseStep_break_succ (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals) (level r : Nat)
    (below : List Wasm.Value) (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .breaking (level + 1) locals, .label r below rest :: frames⟩ =
    .inr ⟨st, .breaking level locals, frames⟩ := rfl

private theorem reuseStep_break_zero (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (below : List Wasm.Value) (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .breaking 0 locals, .label 0 below rest :: frames⟩ =
    .inr ⟨st, .running { locals with values := below } rest, frames⟩ := rfl

private theorem reuseStep_ret (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.ret :: rest), frames⟩ =
    .inr ⟨st, .returning locals.values, frames⟩ := rfl

private theorem reuseStep_haltReturn (n : Nat)
    (st : Wasm.Store ReuseHostState) (vs : List Wasm.Value) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n ⟨st, .returning vs, []⟩ =
    .inr ⟨st, .halted vs, []⟩ := rfl

private theorem reuseStep_halted_ok (n : Nat)
    (st : Wasm.Store ReuseHostState) (w : Word32) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n ⟨st, .halted [.i32 (UInt32.ofNat w.value)], []⟩ =
    .inl (.terminates st.host.trace st.host.world (st.host.mem, w)) := by
  simp [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]

/-! #### Fast O(1) Target Import Call Lemmas (`call 0` .. `call 9`) -/

private theorem reuseStep_call0_oproj (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (objW fieldW : Word32) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 (UInt32.ofNat objW.value) :: vs)
    (hOp : readObjectField st.host.mem objW 0 = .ok fieldW) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 0 :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 (UInt32.ofNat fieldW.value) :: vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp0]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.call 0) reuseHostEnv =
      .Fallthrough st { locals with values := .i32 (UInt32.ofNat fieldW.value) :: vs } := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp0, reuseHostEnv_func0, hVals]
    simp [reuseHostFunc0, hOp]
  rw [hEx]

private theorem reuseStep_call1_uproj (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (objW : Word32) (u : UInt32) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 (UInt32.ofNat objW.value) :: vs)
    (hOp : readUSizeSlot st.host.mem objW 1 = .ok u) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 1 :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 u :: vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp1]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.call 1) reuseHostEnv =
      .Fallthrough st { locals with values := .i32 u :: vs } := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp1, reuseHostEnv_func1, hVals]
    simp [reuseHostFunc1, hOp]
  rw [hEx]

private theorem reuseStep_call2_sproj (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (objW : Word32) (v : UInt32) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 (UInt32.ofNat objW.value) :: vs)
    (hOp : readScalarUInt32Field st.host.mem objW 2 0 = .ok v) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 2 :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 v :: vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp2]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.call 2) reuseHostEnv =
      .Fallthrough st { locals with values := .i32 v :: vs } := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp2, reuseHostEnv_func2, hVals]
    simp [reuseHostFunc2, hOp]
  rw [hEx]

private theorem reuseStep_call3_isShared (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (objW : Word32) (flag : UInt8) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 (UInt32.ofNat objW.value) :: vs)
    (hOp : readIsShared st.host.mem objW = .ok flag) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 3 :: rest), frames⟩ =
    .inr ⟨st, .running { locals with values := .i32 (UInt32.ofNat flag.toNat) :: vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp3]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.call 3) reuseHostEnv =
      .Fallthrough st { locals with values := .i32 (UInt32.ofNat flag.toNat) :: vs } := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp3, reuseHostEnv_func3, hVals]
    simp [reuseHostFunc3, hOp]
  rw [hEx]

private theorem reuseStep_call4_inc (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (objW : Word32) (mem' : MemoryState) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 (UInt32.ofNat objW.value) :: vs)
    (hOp : incrementReference st.host.mem objW 1 true = .ok mem') :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 4 :: rest), frames⟩ =
    .inr ⟨{ st with host := { st.host with mem := mem', lastTrap? := none } },
      .running { locals with values := vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp4]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.call 4) reuseHostEnv =
      .Fallthrough { st with host := { st.host with mem := mem', lastTrap? := none } }
        { locals with values := vs } := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp4, reuseHostEnv_func4, hVals]
    simp [reuseHostFunc4, hOp]
  rw [hEx]

private theorem reuseStep_call5_dec (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (objW : Word32) (mem' : MemoryState) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 (UInt32.ofNat objW.value) :: vs)
    (hOp : decrementReferenceOnce st.host.mem objW true = .ok mem') :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 5 :: rest), frames⟩ =
    .inr ⟨{ st with host := { st.host with mem := mem', lastTrap? := none } },
      .running { locals with values := vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp5]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.call 5) reuseHostEnv =
      .Fallthrough { st with host := { st.host with mem := mem', lastTrap? := none } }
        { locals with values := vs } := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp5, reuseHostEnv_func5, hVals]
    simp [reuseHostFunc5, hOp]
  rw [hEx]

private theorem reuseStep_call6_alloc_ok (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (fieldW addr : Word32) (mem' : MemoryState) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 (UInt32.ofNat fieldW.value) :: vs)
    (hOp : allocateConstructor st.host.mem reuseCtorInfo #[fieldW] = .ok (mem', addr)) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 6 :: rest), frames⟩ =
    .inr ⟨{ st with host := { st.host with mem := mem', lastTrap? := none } },
      .running { locals with values := .i32 (UInt32.ofNat addr.value) :: vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp6]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.call 6) reuseHostEnv =
      .Fallthrough { st with host := { st.host with mem := mem', lastTrap? := none } }
        { locals with values := .i32 (UInt32.ofNat addr.value) :: vs } := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp6, reuseHostEnv_func6, hVals]
    simp [reuseHostFunc6, hOp]
  rw [hEx]

private theorem reuseStep_call6_alloc_exhausted (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (fieldW : Word32) (requestedEnd : Nat) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 (UInt32.ofNat fieldW.value) :: vs)
    (hOp : allocateConstructor st.host.mem reuseCtorInfo #[fieldW] =
      .error (.target (.addressSpaceExhausted requestedEnd)))
    (hEx : wordModulus - st.host.mem.heapCursor <
      (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes) :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 6 :: rest), frames⟩ =
    .inl (.exhausted st.host.trace st.host.world
      { kind := .heapMemory
        operation := "allocateConstructor"
        stepIndex := n
        requested := (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes
        available := wordModulus - st.host.mem.heapCursor
        exceeded := hEx }) := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp6]
  have hExec : Wasm.execOne 1 reuseExpectedWasm st locals (.call 6) reuseHostEnv =
      .Trap { st with host := { st.host with
          lastTrap? := some (.heapExhausted reuseCtorInfo #[fieldW] requestedEnd) } }
        "heap exhausted" := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp6, reuseHostEnv_func6, hVals]
    simp [reuseHostFunc6, hOp]
  rw [hExec]
  simp [classifyReuseTrap, hEx, hOp]

private theorem reuseStep_call7_uset (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (objW : Word32) (u : UInt32) (mem' : MemoryState) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 u :: .i32 (UInt32.ofNat objW.value) :: vs)
    (hOp : writeUSizeSlot st.host.mem objW 1 u = .ok mem') :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 7 :: rest), frames⟩ =
    .inr ⟨{ st with host := { st.host with mem := mem', lastTrap? := none } },
      .running { locals with values := vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp7]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.call 7) reuseHostEnv =
      .Fallthrough { st with host := { st.host with mem := mem', lastTrap? := none } }
        { locals with values := vs } := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp7, reuseHostEnv_func7, hVals]
    simp [reuseHostFunc7, hOp]
  rw [hEx]

private theorem reuseStep_call8_sset0 (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (objW : Word32) (v : UInt32) (mem' : MemoryState) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 v :: .i32 (UInt32.ofNat objW.value) :: vs)
    (hOp : writeScalarUInt32Field st.host.mem objW 2 0 v = .ok mem') :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 8 :: rest), frames⟩ =
    .inr ⟨{ st with host := { st.host with mem := mem', lastTrap? := none } },
      .running { locals with values := vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp8]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.call 8) reuseHostEnv =
      .Fallthrough { st with host := { st.host with mem := mem', lastTrap? := none } }
        { locals with values := vs } := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp8, reuseHostEnv_func8, hVals]
    simp [reuseHostFunc8, hOp]
  rw [hEx]

private theorem reuseStep_call9_sset4 (n : Nat)
    (st : Wasm.Store ReuseHostState) (locals : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (objW : Word32) (v : UInt32) (mem' : MemoryState) (vs : List Wasm.Value)
    (hVals : locals.values = .i32 v :: .i32 (UInt32.ofNat objW.value) :: vs)
    (hOp : writeScalarUInt32Field st.host.mem objW 2 4 v = .ok mem') :
    reuseTargetStep reuseExpectedWasm reuseHostEnv n
      ⟨st, .running locals (.call 9 :: rest), frames⟩ =
    .inr ⟨{ st with host := { st.host with mem := mem', lastTrap? := none } },
      .running { locals with values := vs } rest, frames⟩ := by
  dsimp only [reuseTargetStep, FirTalos.GenericTargetMachine.targetStep, FirTalos.GenericTargetMachine.targetStepWithTerminal]
  rw [reuseExpectedWasm_imp9]
  have hEx : Wasm.execOne 1 reuseExpectedWasm st locals (.call 9) reuseHostEnv =
      .Fallthrough { st with host := { st.host with mem := mem', lastTrap? := none } }
        { locals with values := vs } := by
    unfold Wasm.execOne Wasm.run
    rw [reuseExpectedWasm_imp9, reuseHostEnv_func9, hVals]
    simp [reuseHostFunc9, hOp]
  rw [hEx]

/-! ### Coupled Source + Target Simulation Over Exclusive, Shared, Frozen, and Exhausted Paths -/

private def entryAfterOproj : Spec.Code :=
  match reuseEntryCode with | .let _ k => k | _ => .unreach default
private def entryAfterUproj : Spec.Code :=
  match entryAfterOproj with | .let _ k => k | _ => .unreach default
private def entryAfterSproj : Spec.Code :=
  match entryAfterUproj with | .let _ k => k | _ => .unreach default
private def entryJp11Decl : LCNF.FunDecl .impure :=
  match entryAfterSproj with | .jp d _ => d | _ => default
private def entryAfterJp11 : Spec.Code :=
  match entryAfterSproj with | .jp _ k => k | _ => .unreach default
private def entryOuterCases : Spec.Code :=
  match entryAfterJp11 with | .let _ k => k | _ => .unreach default
private def entryOuterArm0 : Spec.Code :=
  match entryOuterCases with
  | .cases cs => match (cs.alts[0]? : Option (LCNF.Alt .impure)) with | some a => a.getCode | none => .unreach default
  | _ => .unreach default
private def entryOuterArm1 : Spec.Code :=
  match entryOuterCases with
  | .cases cs => match (cs.alts[1]? : Option (LCNF.Alt .impure)) with | some a => a.getCode | none => .unreach default
  | _ => .unreach default
private def entryOuterArm1AfterInc : Spec.Code :=
  match entryOuterArm1 with | .inc _ _ _ _ k => k | _ => .unreach default
private def entryOuterArm1AfterDec : Spec.Code :=
  match entryOuterArm1AfterInc with | .dec _ _ _ _ _ k => k | _ => .unreach default
private def entryJp9Decl : LCNF.FunDecl .impure :=
  match reuseJp11Body with | .jp d _ => d | _ => default
private def entryJp11Cases : Spec.Code :=
  match reuseJp11Body with | .jp _ k => k | _ => .unreach default
private def entrySharedAfterCtor : Spec.Code :=
  match reuseSharedRebuildArm with | .let _ k => k | _ => .unreach default
private def entrySharedAfterUset : Spec.Code :=
  match entrySharedAfterCtor with | .uset _ _ _ k => k | _ => .unreach default
private def entrySharedAfterSset0 : Spec.Code :=
  match entrySharedAfterUset with | .sset _ _ _ _ _ k => k | _ => .unreach default
private def entryJp9Ret : Spec.Code :=
  match reuseJp9Body with | .sset _ _ _ _ _ k => k | _ => .unreach default

/-- **Exclusive In-Place Reuse Path (`cell.exclusive = true`):**
- Source runs in 15 steps (`isShared = 0` → `jp _uniq.11` → `jp _uniq.9` →
  `sset[2, 4]` → `return _uniq.1`), mutating `boxLoc` in place with zero
  `oset`/`uset`/`sset[2, 0]` and zero allocation.
- Target runs in 35 steps (`StructuredWasmStep`), returning the EXACT SAME
  address `boxWord`, preserving `memFinal.heapCursor = mem.heapCursor` (0 bytes
  allocated!) and maintaining `SpecHeapRel hFinal memFinal addrMap`! -/
theorem reuse_exclusive_simulation
    (srcOracle : Spec.ExternalOracle .bits32)
    {h : Spec.Heap .bits32} {mem : MemoryState} {addrMap : AddrMap}
    (hHeapRel : SpecHeapRel h mem addrMap)
    {boxLoc : Spec.Location} {boxWord : Word32}
    (hBoxRel : SpecObjectRel addrMap boxWord (.object (.heap boxLoc)))
    {cell : Spec.HeapCell .bits32} {c : Spec.Constructor .bits32}
    {objVal : Spec.Value .bits32} {keepU : Spec.USizeVal .bits32} {keepS : UInt32}
    (hAt : h[boxLoc]? = some cell) (hLive : cell.live = true)
    (hExcl : cell.exclusive = true) (hObj : cell.object = .ctor c)
    (_hTag : c.tag = 0) (hObjs : c.objectFields = #[objVal])
    (hSh : ShallowObjValue h boxLoc objVal)
    (hUs : c.usizeFields = #[some keepU]) (hSSz : c.scalarBytes.size = 8)
    (hReadS0 : c.read 2 0 .uint32 = .ok (.uint32 keepS))
    (newMod : UInt32) (world : Nat) :
    ∃ hFinal cFinal memFinal sObs,
      c.write 2 4 (.uint32 newMod) = .ok cFinal ∧
      hFinal = h.setIfInBounds boxLoc { cell with object := .ctor cFinal } ∧
      memFinal.heapCursor = mem.heapCursor ∧
      SpecHeapRel hFinal memFinal addrMap ∧
      SpecObjectRel addrMap boxWord (.object (.heap boxLoc)) ∧
      Spec.observe hFinal (.object (.heap boxLoc)) = .ok sObs ∧
      ReuseSourceBehaves srcOracle ⟨boxLoc, newMod, { heap := h, globals := [], world := world, trace := #[] }⟩
        (.terminates #[] world sObs) ∧
      ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
        ⟨boxWord, newMod, mem, world⟩
        (.terminates #[] world (memFinal, boxWord)) := by
  have hLv : Spec.live h boxLoc = .ok cell := spec_live_iff.mpr ⟨hAt, hLive⟩
  have hCtor : Spec.ctorAt h (.object (.heap boxLoc)) = .ok c :=
    spec_ctorAt_iff.mpr ⟨boxLoc, cell, rfl, hAt, hLive, hObj⟩
  have hObjAt0 : c.objectFields[0]? = some objVal := by simp [hObjs]
  have hUIdx : c.usizeIndex 1 = .ok 0 := by
    unfold Spec.Constructor.usizeIndex Spec.ensure
    simp [hObjs, hUs, Functor.map, Except.map]
  have hUAt0 : c.usizeFields[0]? = some (some keepU) := by simp [hUs]
  have hPolicyTrue : (Spec.stickyRcPolicy .bits32).choose cell = true := by
    simpa [Spec.stickyRcPolicy] using hExcl
  obtain ⟨cFinal, hWrite4, hTagF, hObjsF, hUsF, hSSzF⟩ :=
    reuseBox_write_modS_ok c (by simp [hObjs]) (by simp [hUs]) hSSz newMod
  let hFinal := h.setIfInBounds boxLoc { cell with object := .ctor cFinal }
  have hMod4 : Spec.modifyCtor h (.object (.heap boxLoc)) (·.write 2 4 (.uint32 newMod)) = .ok hFinal := by
    unfold Spec.modifyCtor Spec.need Spec.ensure
    simp [Spec.Value.loc?, hLv, hExcl, hObj, hWrite4, Bind.bind, Except.bind, pure, Except.pure, hFinal]
  -- SpecBridge concrete operations!
  obtain ⟨objWord, hOproj, hObjWordRel, _⟩ :=
    spec_oproj_refines hHeapRel hBoxRel.toValueRel hCtor hObjAt0
  obtain ⟨hUproj, _⟩ :=
    spec_uproj_refines hHeapRel hBoxRel.toValueRel hCtor hUIdx hUAt0
  obtain ⟨cvKeepS, hSprojGen, hCvKeepSRel⟩ :=
    spec_sproj_refines hHeapRel hBoxRel.toValueRel hCtor hReadS0
  have hSproj : readScalarUInt32Field mem boxWord 2 0 = .ok keepS :=
    readScalarUInt32Field_of_readScalarField hSprojGen hCvKeepSRel
  have hIsSh : readIsShared mem boxWord = .ok 0 := by
    simpa [hPolicyTrue] using spec_isShared_refines hHeapRel hBoxRel.toValueRel hLv
  obtain ⟨memFinal, hSset4Gen, hCurEq, hHeapRelFinal⟩ :=
    spec_sset_refines hHeapRel hBoxRel.toValueRel (SpecValueRel.uint32 newMod) hMod4
  have hSset4 : writeScalarUInt32Field mem boxWord 2 4 newMod = .ok memFinal :=
    writeScalarUInt32Field_of_writeScalarField hSset4Gen
  -- Observe on `hFinal`
  have hLtBox : boxLoc < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
  have hAtFinal : hFinal[boxLoc]? = some { cell with object := .ctor cFinal } :=
    array_getElem?_setIfInBounds_same h _ hLtBox
  have hShFinal : ShallowObjValue hFinal boxLoc objVal := by
    cases objVal with
    | scalar _ => exact False.elim hSh
    | erased => exact False.elim hSh
    | object ref =>
        cases ref with
        | tagged _ _ => trivial
        | heap l =>
            obtain ⟨hNe, c1, c2, h1, h2, h3, h4⟩ := hSh
            exact ⟨hNe, c1, c2, by rw [array_getElem?_setIfInBounds_other _ _ hNe]; exact h1, h2, h3, h4⟩
  obtain ⟨sObs, hObsFinal⟩ :=
    observe_reuseBox hAtFinal hLive rfl (hObjsF.trans hObjs) hShFinal
  -- 1. Source execution (15 steps)
  have hSrc : ReuseSourceBehaves srcOracle
      ⟨boxLoc, newMod, { heap := h, globals := [], world := world, trace := #[] }⟩
      (.terminates #[] world sObs) := by
    let rt0 : Spec.Runtime .bits32 := { heap := h, globals := [], world := world, trace := #[] }
    let rtF : Spec.Runtime .bits32 := { rt0 with heap := hFinal }
    let bVal : Spec.Value .bits32 := .object (.heap boxLoc)
    let mVal : Spec.Value .bits32 := .scalar (.uint32 newMod)
    let uVal : Spec.Value .bits32 := .scalar (.usize keepU)
    let sVal : Spec.Value .bits32 := .scalar (.uint32 keepS)
    let st0 := Spec.start reuseSpecModule reuseEntryName #[bVal, mVal] rt0
    let env0 : Spec.Env .bits32 := [(uFVar 2, mVal), (uFVar 1, bVal)]
    let env1 : Spec.Env .bits32 := (uFVar 3, objVal) :: env0
    let env2 : Spec.Env .bits32 := (uFVar 4, uVal) :: env1
    let env3 : Spec.Env .bits32 := (uFVar 5, sVal) :: env2
    let sc0 : Spec.Scope .bits32 := { env := env0, joins := [], result := some .object }
    let sc1 : Spec.Scope .bits32 := { env := env1, joins := [], result := some .object }
    let sc2 : Spec.Scope .bits32 := { env := env2, joins := [], result := some .object }
    let sc3 : Spec.Scope .bits32 := { env := env3, joins := [], result := some .object }
    let j11 : Spec.Join .bits32 := ⟨entryJp11Decl, env3, []⟩
    let sc4 : Spec.Scope .bits32 := { env := env3, joins := [(uFVar 11, j11)], result := some .object }
    let sc5 : Spec.Scope .bits32 := { env := (uFVar 12, .scalar (.uint8 0)) :: env3, joins := [(uFVar 11, j11)], result := some .object }
    let envJp11 : Spec.Env .bits32 := (uFVar 7, .scalar (.uint8 0)) :: (uFVar 6, bVal) :: env3
    let scJp11 : Spec.Scope .bits32 := { env := envJp11, joins := [], result := some .object }
    let j9 : Spec.Join .bits32 := ⟨entryJp9Decl, envJp11, []⟩
    let scJp11' : Spec.Scope .bits32 := { env := envJp11, joins := [(uFVar 9, j9)], result := some .object }
    let scJp9 : Spec.Scope .bits32 := { env := (uFVar 8, bVal) :: envJp11, joins := [], result := some .object }
    obtain ⟨objRef, hObjRef⟩ := shallowObjValue_isObject hSh
    have hObjValMatch : Spec.Value.matchesType objVal .tobject = true := by
      rw [hObjRef]; cases objRef <;> rfl
    have hAt2 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 2 =
        .inr { control := .code sc0 reuseEntryCode, frames := [], rt := rt0 } := rfl
    have hAt3 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 3 =
        .inr { control := .code sc1 entryAfterOproj, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt2]
      dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
      let d0 : LCNF.LetDecl .impure := match reuseEntryCode with | .let d _ => d | _ => default
      have hEq : reuseEntryCode = .let d0 entryAfterOproj := rfl
      rw [hEq]; dsimp only
      have hTy : ImpureType.ofExpr? d0.type = some .tobject := rfl
      have hV : d0.value = .oproj 0 (uFVar 1) := rfl
      rw [hTy, hV]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hG : sc0.get (uFVar 1) = .ok bVal := rfl
      rw [hG]; dsimp only [Bind.bind, Except.bind]
      rw [hCtor]; dsimp only [Bind.bind, Except.bind]
      rw [hObjAt0]
      have hFid : d0.fvarId = uFVar 3 := rfl
      have hNe1 : (ImpureType.tobject == ImpureType.erased) = false := rfl
      have hNe2 : (ImpureType.tobject == ImpureType.void) = false := rfl
      dsimp only [Spec.need, Spec.continueLet, Spec.checkedValue, Spec.ensure,
        Bind.bind, Except.bind, pure, Except.pure, sc0]
      rw [hFid]
      simp [hNe1, hNe2, hObjValMatch, sc1, env1]
    have hAt4 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 4 =
        .inr { control := .code sc2 entryAfterUproj, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt3]
      dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
      let d1 : LCNF.LetDecl .impure := match entryAfterOproj with | .let d _ => d | _ => default
      have hEq : entryAfterOproj = .let d1 entryAfterUproj := rfl
      rw [hEq]; dsimp only
      have hTy : ImpureType.ofExpr? d1.type = some (.scalar .usize) := rfl
      have hV : d1.value = .uproj 1 (uFVar 1) := rfl
      rw [hTy, hV]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hG : sc1.get (uFVar 1) = .ok bVal := rfl
      rw [hG]; dsimp only [Bind.bind, Except.bind]
      rw [hCtor]; dsimp only [Bind.bind, Except.bind]
      rw [hUIdx]; dsimp only [Bind.bind, Except.bind]
      rw [hUAt0]; rfl
    have hAt5 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 5 =
        .inr { control := .code sc3 entryAfterSproj, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt4]
      dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
      let d2 : LCNF.LetDecl .impure := match entryAfterUproj with | .let d _ => d | _ => default
      have hEq : entryAfterUproj = .let d2 entryAfterSproj := rfl
      rw [hEq]; dsimp only
      have hTy : ImpureType.ofExpr? d2.type = some (.scalar .uint32) := rfl
      have hV : d2.value = .sproj 2 0 (uFVar 1) := rfl
      rw [hTy, hV]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hG : sc2.get (uFVar 1) = .ok bVal := rfl
      rw [hG]; dsimp only [Bind.bind, Except.bind]
      rw [hCtor]; dsimp only [Bind.bind, Except.bind]
      rw [hReadS0]; rfl
    have hAt6 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 6 =
        .inr { control := .code sc4 entryAfterJp11, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt5]; rfl
    have hAt7 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 7 =
        .inr { control := .code sc5 entryOuterCases, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt6]
      dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
      let dSh : LCNF.LetDecl .impure := match entryAfterJp11 with | .let d _ => d | _ => default
      have hEq : entryAfterJp11 = .let dSh entryOuterCases := rfl
      rw [hEq]; dsimp only
      have hTy : ImpureType.ofExpr? dSh.type = some (.scalar .uint8) := rfl
      have hV : dSh.value = .isShared (uFVar 1) := rfl
      rw [hTy, hV]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hG : sc4.get (uFVar 1) = .ok bVal := rfl
      rw [hG]; dsimp only [bVal, rt0, Spec.Value.loc?, Spec.need, Bind.bind, Except.bind]
      rw [hLv]; dsimp only
      rw [hPolicyTrue]; rfl
    have hAt8 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 8 =
        .inr { control := .code sc5 entryOuterArm0, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt7]; rfl
    have hAt9 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 9 =
        .inr { control := .code scJp11 reuseJp11Body, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt8]
      dsimp only [Spec.step, Spec.advance, Spec.runCode]
      have hEq : entryOuterArm0 = .jmp (uFVar 11) #[.fvar (uFVar 1), .fvar (uFVar 12)] := rfl
      rw [hEq]; dsimp only
      have hLk : sc5.joins.lookup (uFVar 11) = some j11 := rfl
      rw [hLk]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hArgs : (#[.fvar (uFVar 1), .fvar (uFVar 12)] : Array (LCNF.Arg .impure)).mapM sc5.arg =
          .ok #[bVal, .scalar (.uint8 0)] := array_mapM_pair _ _ _ _ _ rfl rfl
      rw [hArgs]; rfl
    have hAt11 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 11 =
        .inr { control := .code scJp11' reuseExclusiveRebuildArm, frames := [], rt := rt0 } := by
      rw [Spec.atTime, Spec.atTime, hAt9]; rfl
    have hAt12 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 12 =
        .inr { control := .code scJp9 reuseJp9Body, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt11]
      dsimp only [Spec.step, Spec.advance, Spec.runCode]
      have hEq : reuseExclusiveRebuildArm = .jmp (uFVar 9) #[.fvar (uFVar 6)] := rfl
      rw [hEq]; dsimp only
      have hLk : scJp11'.joins.lookup (uFVar 9) = some j9 := rfl
      rw [hLk]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hArgs : (#[.fvar (uFVar 6)] : Array (LCNF.Arg .impure)).mapM scJp11'.arg =
          .ok #[bVal] := array_mapM_singleton _ _ _ rfl
      rw [hArgs]; rfl
    have hAt13 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 13 =
        .inr { control := .code scJp9 entryJp9Ret, frames := [], rt := rtF } := by
      rw [specAtTime_succ hAt12]
      dsimp only [Spec.step, Spec.advance, Spec.runCode]
      have hEq : reuseJp9Body = .sset (uFVar 8) 2 4 (uFVar 2) (Expr.const `UInt32 []) entryJp9Ret := rfl
      rw [hEq]; dsimp only
      have hG2 : scJp9.get (uFVar 2) = .ok mVal := rfl
      have hG8 : scJp9.get (uFVar 8) = .ok bVal := rfl
      rw [hG2]; dsimp only [mVal, bVal, rt0, Spec.ensure, ImpureType.ofExpr?, Spec.ScalarValue.type,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [hG8]; dsimp only [bVal, Bind.bind, Except.bind]
      rw [hMod4]; rfl
    have hAt14 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 14 =
        .inr { control := .ret bVal .owned, frames := [], rt := rtF } := by
      rw [specAtTime_succ hAt13]; rfl
    have hAt15 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 15 =
        .inl (.terminates #[] world sObs) := by
      rw [specAtTime_succ hAt14]
      dsimp only [Spec.step, Spec.advance]
      rw [hObsFinal]; rfl
    refine ⟨rfl, .terminates #[] world sObs, .finite hAt15, ?_⟩
    simp [Spec.publicBehavior, Spec.publicTrace]
  -- 2. Target execution (35 steps in Talos `StructuredWasmStep`)
  have hTgt : ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
      ⟨boxWord, newMod, mem, world⟩
      (.terminates #[] world (memFinal, boxWord)) := by
    rw [reuseTargetBehaves_compiled]
    let init : ReuseTargetInit := ⟨boxWord, newMod, mem, world⟩
    let s0 := reuseTargetStart init
    let st0 := reuseInitialStore mem world
    let stF : Wasm.Store ReuseHostState := { st0 with host := { st0.host with mem := memFinal, lastTrap? := none } }
    let bw := UInt32.ofNat boxWord.value
    let ow := UInt32.ofNat objWord.value
    let ku := UInt32.ofBitVec keepU
    apply ReuseTargetRuns.finite (n := 41)
    have t0 : reuseTargetAtTime s0 0 =
        .inr ⟨st0, .running
          { params := [.i32 bw, .i32 newMod]
            locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0]
            values := [] }
          reuseExpectedWasm.funcs[0]!.body, []⟩ := rfl
    have t1 := (reuseTargetAtTime_succ s0 _ 0 t0).trans (reuseStep_localGet 0 _ _ 0 _ _ _ rfl)
    have t2 := (reuseTargetAtTime_succ s0 _ 1 t1).trans (reuseStep_call0_oproj 1 _ _ _ _ boxWord objWord [] rfl hOproj)
    have t3 := (reuseTargetAtTime_succ s0 _ 2 t2).trans (reuseStep_localSet 2 _ _ _ 2 _ [] _ _ rfl rfl)
    have t4 := (reuseTargetAtTime_succ s0 _ 3 t3).trans (reuseStep_localGet 3 _ _ 0 _ _ _ rfl)
    have t5 := (reuseTargetAtTime_succ s0 _ 4 t4).trans (reuseStep_call1_uproj 4 _ _ _ _ boxWord ku [] rfl hUproj)
    have t6 := (reuseTargetAtTime_succ s0 _ 5 t5).trans (reuseStep_localSet 5 _ _ _ 3 _ [] _ _ rfl rfl)
    have t7 := (reuseTargetAtTime_succ s0 _ 6 t6).trans (reuseStep_localGet 6 _ _ 0 _ _ _ rfl)
    have t8 := (reuseTargetAtTime_succ s0 _ 7 t7).trans (reuseStep_call2_sproj 7 _ _ _ _ boxWord keepS [] rfl hSproj)
    have t9 := (reuseTargetAtTime_succ s0 _ 8 t8).trans (reuseStep_localSet 8 _ _ _ 4 _ [] _ _ rfl rfl)
    -- enter block 1 (`_uniq.11`)
    have t10 := (reuseTargetAtTime_succ s0 _ 9 t9).trans (reuseStep_block 9 _ _ _ _ _)
    have t11 := (reuseTargetAtTime_succ s0 _ 10 t10).trans (reuseStep_localGet 10 _ _ 0 _ _ _ rfl)
    have t12 := (reuseTargetAtTime_succ s0 _ 11 t11).trans (reuseStep_call3_isShared 11 _ _ _ _ boxWord 0 [] rfl hIsSh)
    have t13 := (reuseTargetAtTime_succ s0 _ 12 t12).trans (reuseStep_localSet 12 _ _ _ 9 _ [] _ _ rfl rfl)
    have t14 := (reuseTargetAtTime_succ s0 _ 13 t13).trans (reuseStep_localGet 13 _ _ 9 _ _ _ rfl)
    have t15 := (reuseTargetAtTime_succ s0 _ 14 t14).trans (reuseStep_const 14 _ _ 0 _ _)
    have t16 := (reuseTargetAtTime_succ s0 _ 15 t15).trans (reuseStep_eq 15 _ _ 0 0 [] _ _ rfl)
    have t17 := (reuseTargetAtTime_succ s0 _ 16 t16).trans (reuseStep_iff_one 16 _ _ [] _ _ _ _ rfl)
    have t18 := (reuseTargetAtTime_succ s0 _ 17 t17).trans (reuseStep_localGet 17 _ _ 0 _ _ _ rfl)
    have t19 := (reuseTargetAtTime_succ s0 _ 18 t18).trans (reuseStep_localGet 18 _ _ 9 _ _ _ rfl)
    have t20 := (reuseTargetAtTime_succ s0 _ 19 t19).trans (reuseStep_localSet 19 _ _ _ 6 _ _ _ _ rfl rfl)
    have t21 := (reuseTargetAtTime_succ s0 _ 20 t20).trans (reuseStep_localSet 20 _ _ _ 5 _ _ _ _ rfl rfl)
    have t22 := (reuseTargetAtTime_succ s0 _ 21 t21).trans (reuseStep_br 21 _ _ 1 _ _)
    have t23 := (reuseTargetAtTime_succ s0 _ 22 t22).trans (reuseStep_break_succ 22 _ _ 0 0 _ _ _)
    have t24 := (reuseTargetAtTime_succ s0 _ 23 t23).trans (reuseStep_break_zero 23 _ _ _ _ _)
    -- enter block 2 (`_uniq.9`)
    have t25 := (reuseTargetAtTime_succ s0 _ 24 t24).trans (reuseStep_block 24 _ _ _ _ _)
    have t26 := (reuseTargetAtTime_succ s0 _ 25 t25).trans (reuseStep_localGet 25 _ _ 6 _ _ _ rfl)
    have t27 := (reuseTargetAtTime_succ s0 _ 26 t26).trans (reuseStep_const 26 _ _ 0 _ _)
    have t28 := (reuseTargetAtTime_succ s0 _ 27 t27).trans (reuseStep_eq 27 _ _ 0 0 [] _ _ rfl)
    have t29 := (reuseTargetAtTime_succ s0 _ 28 t28).trans (reuseStep_iff_one 28 _ _ [] _ _ _ _ rfl)
    have t30 := (reuseTargetAtTime_succ s0 _ 29 t29).trans (reuseStep_localGet 29 _ _ 5 _ _ _ rfl)
    have t31 := (reuseTargetAtTime_succ s0 _ 30 t30).trans (reuseStep_localSet 30 _ _ _ 7 _ [] _ _ rfl rfl)
    have t32 := (reuseTargetAtTime_succ s0 _ 31 t31).trans (reuseStep_br 31 _ _ 1 _ _)
    have t33 := (reuseTargetAtTime_succ s0 _ 32 t32).trans (reuseStep_break_succ 32 _ _ 0 0 _ _ _)
    have t34 := (reuseTargetAtTime_succ s0 _ 33 t33).trans (reuseStep_break_zero 33 _ _ _ _ _)
    -- write modified scalar `modS` at `(2, 4)` in place and return `boxWord`!
    have t35 := (reuseTargetAtTime_succ s0 _ 34 t34).trans (reuseStep_localGet 34 _ _ 7 _ _ _ rfl)
    have t36 := (reuseTargetAtTime_succ s0 _ 35 t35).trans (reuseStep_localGet 35 _ _ 1 _ _ _ rfl)
    have t37 := (reuseTargetAtTime_succ s0 _ 36 t36).trans (reuseStep_call9_sset4 36 _ _ _ _ boxWord newMod memFinal [] rfl hSset4)
    have t38 := (reuseTargetAtTime_succ s0 _ 37 t37).trans (reuseStep_localGet 37 _ _ 7 _ _ _ rfl)
    have t39 := (reuseTargetAtTime_succ s0 _ 38 t38).trans (reuseStep_ret 38 _ _ _ _)
    have t40 := (reuseTargetAtTime_succ s0 _ 39 t39).trans (reuseStep_haltReturn 39 _ _)
    exact (reuseTargetAtTime_succ s0 _ 40 t40).trans (reuseStep_halted_ok 40 stF boxWord)
  exact ⟨hFinal, cFinal, memFinal, sObs, hWrite4, rfl, hCurEq, hHeapRelFinal, hBoxRel, hObsFinal, hSrc, hTgt⟩

/-- **Shared / Persistent / Sticky-Frozen Path (`cell.exclusive = false`):**
Covers ALL non-exclusive cases uniformly (`rc > 1`, `persistent = true`, AND
sticky-frozen `frozen = true` / `m_rc = 0x80000000`!):
- Source ALWAYS terminates normally in 20 steps: `isShared = 1` → `inc obj` →
  `dec box` → `ctor(ReuseBox.mk)` → `uset[1]` → `sset[2, 0]` → `sset[2, 4]` →
  returns fresh cell at `h.size`.
- Target either:
  - **(Capacity ok: `mem.heapCursor + 48 ≤ wordModulus`):** allocates a fresh
    48-byte constructor at `freshWord ≠ boxWord` (`memFinal.heapCursor = mem.heapCursor + 48`),
    preserving `obj`/`keepU`/`keepS` and updating `modS` to `newMod`, leaving
    shared `boxWord` decremented (`rc - 1`) or sticky-frozen untouched at
    `0x80000000`!
  - **(Capacity exhausted: `wordModulus < mem.heapCursor + 48`):** reaches
    `.call 6` at step 43 and terminates in `.exhausted #[] world ev` with
    `ev.stepIndex = 43`, `ev.requested = 48`, `ev.available = wordModulus - mem.heapCursor`,
    and a genuine `ReuseValidCut`! -/
theorem reuse_shared_simulation
    (srcOracle : Spec.ExternalOracle .bits32)
    {h : Spec.Heap .bits32} {mem : MemoryState} {addrMap : AddrMap}
    (hHeapRel : SpecHeapRel h mem addrMap)
    {boxLoc : Spec.Location} {boxWord : Word32}
    (hBoxRel : SpecObjectRel addrMap boxWord (.object (.heap boxLoc)))
    {cell : Spec.HeapCell .bits32} {c : Spec.Constructor .bits32}
    {objVal : Spec.Value .bits32} {keepU : Spec.USizeVal .bits32} {keepS : UInt32}
    (hAt : h[boxLoc]? = some cell) (hLive : cell.live = true)
    (hNotExcl : cell.exclusive = false) (hObj : cell.object = .ctor c)
    (_hTag : c.tag = 0) (hObjs : c.objectFields = #[objVal])
    (hSh : ShallowObjValue h boxLoc objVal)
    (hUs : c.usizeFields = #[some keepU]) (_hSSz : c.scalarBytes.size = 8)
    (hReadS0 : c.read 2 0 .uint32 = .ok (.uint32 keepS))
    (newMod : UInt32) (world : Nat) :
    ∃ hFinal sObs,
      (hFinal[boxLoc]? = some (if cell.persistent || cell.frozen then cell else { cell with rc := cell.rc - 1 })) ∧
      (∃ cFinal,
        hFinal[h.size]? = some { object := .ctor cFinal, rc := 1, live := true, persistent := false, frozen := false } ∧
        cFinal.tag = 0 ∧
        cFinal.objectFields = #[objVal] ∧
        cFinal.usizeFields = #[some keepU] ∧
        cFinal.read 2 0 .uint32 = .ok (.uint32 keepS) ∧
        cFinal.read 2 4 .uint32 = .ok (.uint32 newMod)) ∧
      Spec.observe hFinal (.object (.heap h.size)) = .ok sObs ∧
      ReuseSourceBehaves srcOracle ⟨boxLoc, newMod, { heap := h, globals := [], world := world, trace := #[] }⟩
        (.terminates #[] world sObs) ∧
      (mem.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus →
        ∃ memFinal freshWord addrMapFinal,
          addrMap.Extends addrMapFinal ∧
          freshWord.value = mem.heapCursor ∧
          freshWord ≠ boxWord ∧
          memFinal.heapCursor = mem.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ∧
          SpecHeapRel hFinal memFinal addrMapFinal ∧
          SpecObjectRel addrMapFinal freshWord (.object (.heap h.size)) ∧
          (∀ h0, mem.readLiveHeader boxWord = .ok h0 →
            (h0.persistent = true ∨ h0.isFrozen = true) →
            (∃ p b, objVal = .object (.tagged p b)) →
            memFinal.readLiveHeader boxWord = .ok h0) ∧
          ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
            ⟨boxWord, newMod, mem, world⟩
            (.terminates #[] world (memFinal, freshWord))) ∧
      (wordModulus < mem.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes →
        ∃ ev : ExhaustionWitness,
          ev.kind = .heapMemory ∧
          ev.stepIndex = 43 ∧
          ev.requested = (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ∧
          ev.available = wordModulus - mem.heapCursor ∧
          ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
            ⟨boxWord, newMod, mem, world⟩ (.exhausted #[] world ev) ∧
          ReuseValidCut ⟨boxWord, newMod, mem, world⟩ #[] world ev) := by
  have hLv : Spec.live h boxLoc = .ok cell := spec_live_iff.mpr ⟨hAt, hLive⟩
  have hCtor : Spec.ctorAt h (.object (.heap boxLoc)) = .ok c :=
    spec_ctorAt_iff.mpr ⟨boxLoc, cell, rfl, hAt, hLive, hObj⟩
  have hObjAt0 : c.objectFields[0]? = some objVal := by simp [hObjs]
  have hUIdx : c.usizeIndex 1 = .ok 0 := by
    unfold Spec.Constructor.usizeIndex Spec.ensure; simp [hObjs, hUs, Functor.map, Except.map]
  have hUAt0 : c.usizeFields[0]? = some (some keepU) := by simp [hUs]
  have hPolicyFalse : (Spec.stickyRcPolicy .bits32).choose cell = false := by
    simpa [Spec.stickyRcPolicy] using hNotExcl
  -- Extract `SpecRcRel` for `cell` so `hRcPos` holds for `spec_release_nonExclusive`!
  have hCellMap : addrMap boxLoc = some boxWord := by cases hBoxRel with | heap _ _ hm _ => exact hm
  obtain ⟨c0, hEqC0, hBoxCellRel⟩ := hHeapRel.liveCtor hAt hLive hCellMap
  obtain ⟨boxHdr, hBoxHdrRead, _, _, hBoxExtent, _, _, _, _, hBoxRcRel⟩ := hBoxCellRel.header
  have hRcPos : cell.persistent = false → cell.frozen = false → 0 < cell.rc := by
    intro hP hF
    rcases hBoxRcRel.2.2 with ⟨hCP, _, _⟩ | ⟨_, hCF⟩ | ⟨_, _, hGe1, _, _⟩
    · rw [hP] at hCP; cases hCP
    · rw [hF] at hCF; cases hCF
    · omega
  -- Step-by-step source heap transitions: `inc obj` → `dec box` → `alloc` → `uset` → `sset0` → `sset4`
  obtain ⟨h1, hRetain, hSz1, hAt1, hSh1⟩ := shallowObjValue_retains hSh
  have hAtBox1 : h1[boxLoc]? = some cell := by rw [hAt1, hAt]
  obtain ⟨h2, hRelease, hSz2, hOther2, hAtBox2⟩ :=
    spec_release_nonExclusive hAtBox1 hLive hNotExcl hRcPos
  let ctorFresh0 : Spec.Constructor .bits32 :=
    ⟨0, #[objVal], Array.replicate 1 none, Array.replicate 8 none⟩
  let h3 := h2.push { object := .ctor ctorFresh0 }
  let freshLoc : Spec.Location := h.size
  have hFreshLocEq : h2.size = freshLoc := hSz2.trans hSz1
  have hAllocEq : Spec.alloc h2 (.ctor ctorFresh0) = (h3, .object (.heap freshLoc)) := by
    simp [Spec.alloc, h3, hFreshLocEq]
  let ctorFresh1 : Spec.Constructor .bits32 :=
    { ctorFresh0 with usizeFields := ctorFresh0.usizeFields.setIfInBounds 0 (some keepU) }
  have hFreshAt3 : h3[freshLoc]? = some { object := .ctor ctorFresh0 } := by
    rw [← hFreshLocEq]; simp [h3]
  have hFreshLv3 : Spec.live h3 freshLoc = .ok { object := .ctor ctorFresh0 } :=
    spec_live_iff.mpr ⟨hFreshAt3, rfl⟩
  let h4 := h3.setIfInBounds freshLoc { object := .ctor ctorFresh1 }
  have hModUset : Spec.modifyCtor h3 (.object (.heap freshLoc)) (fun cf => do
      let idx ← cf.usizeIndex 1
      return { cf with usizeFields := cf.usizeFields.setIfInBounds idx (some keepU) }) = .ok h4 := by
    unfold Spec.modifyCtor Spec.need Spec.ensure Spec.Constructor.usizeIndex
    simp [Spec.Value.loc?, hFreshLv3, Spec.HeapCell.exclusive, ctorFresh0, ctorFresh1, h4,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨ctorFresh2, hWrite0, hTag2, hObjs2, hUs2, hSSz2⟩ :=
    reuseBox_write_keepS_ok ctorFresh1 rfl (by simp [ctorFresh1, ctorFresh0]) rfl keepS
  have hFreshLt3 : freshLoc < h3.size := by rw [← hFreshLocEq]; simp [h3]
  have hFreshAt4 : h4[freshLoc]? = some { object := .ctor ctorFresh1 } :=
    array_getElem?_setIfInBounds_same h3 _ hFreshLt3
  have hFreshLv4 : Spec.live h4 freshLoc = .ok { object := .ctor ctorFresh1 } :=
    spec_live_iff.mpr ⟨hFreshAt4, rfl⟩
  let h5 := h4.setIfInBounds freshLoc { object := .ctor ctorFresh2 }
  have hModSset0 : Spec.modifyCtor h4 (.object (.heap freshLoc)) (·.write 2 0 (.uint32 keepS)) = .ok h5 := by
    unfold Spec.modifyCtor Spec.need Spec.ensure
    simp [Spec.Value.loc?, hFreshLv4, Spec.HeapCell.exclusive, hWrite0, h5,
      Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨ctorFresh3, hWrite4, hTag3, hObjs3, hUs3, hSSz3⟩ :=
    reuseBox_write_modS_ok ctorFresh2 (by simp [hObjs2, ctorFresh1, ctorFresh0])
      (by simp [hUs2, ctorFresh1, ctorFresh0]) hSSz2 newMod
  have hFreshLt4 : freshLoc < h4.size := by rw [array_size_setIfInBounds]; exact hFreshLt3
  have hFreshAt5 : h5[freshLoc]? = some { object := .ctor ctorFresh2 } :=
    array_getElem?_setIfInBounds_same h4 _ hFreshLt4
  have hFreshLv5 : Spec.live h5 freshLoc = .ok { object := .ctor ctorFresh2 } :=
    spec_live_iff.mpr ⟨hFreshAt5, rfl⟩
  let hFinal := h5.setIfInBounds freshLoc { object := .ctor ctorFresh3 }
  have hModSset4 : Spec.modifyCtor h5 (.object (.heap freshLoc)) (·.write 2 4 (.uint32 newMod)) = .ok hFinal := by
    unfold Spec.modifyCtor Spec.need Spec.ensure
    simp [Spec.Value.loc?, hFreshLv5, Spec.HeapCell.exclusive, hWrite4, hFinal,
      Bind.bind, Except.bind, pure, Except.pure]
  -- `ShallowObjValue hFinal freshLoc objVal` and `Spec.observe hFinal (.object (.heap freshLoc))`
  have hShFinal : ShallowObjValue hFinal freshLoc objVal := by
    cases objVal with
    | scalar _ => exact False.elim hSh
    | erased => exact False.elim hSh
    | object ref =>
        cases ref with
        | tagged _ _ => trivial
        | heap l =>
            obtain ⟨hNeBox, c1, c2, h1At, h1Lv, h1Obj, h1F⟩ := hSh1
            have hLtL : l < h.size := by
              have h1Lt := (Array.getElem?_eq_some_iff.mp h1At).1
              rw [hSz1] at h1Lt; exact h1Lt
            have hNeFresh : l ≠ freshLoc := Nat.ne_of_lt hLtL
            have h2At : h2[l]? = some c1 := (hOther2 l c1 hNeBox).mpr h1At
            have h3At : h3[l]? = some c1 := by
              have hLtL2 : l < h2.size := by rw [hSz2, hSz1]; exact hLtL
              rw [Array.getElem?_push_lt hLtL2]
              rw [Array.getElem?_eq_getElem hLtL2] at h2At; exact h2At
            have hFinalAt : hFinal[l]? = some c1 := by
              simp only [hFinal, h5, h4, array_getElem?_setIfInBounds_other _ _ hNeFresh]
              exact h3At
            exact ⟨hNeFresh, c1, c2, hFinalAt, h1Lv, h1Obj, h1F⟩
  have hFreshLt5 : freshLoc < h5.size := by rw [array_size_setIfInBounds]; exact hFreshLt4
  have hFreshAtFinal : hFinal[freshLoc]? = some { object := .ctor ctorFresh3 } :=
    array_getElem?_setIfInBounds_same h5 _ hFreshLt5
  obtain ⟨sObs, hObsFinal⟩ :=
    observe_reuseBox hFreshAtFinal rfl rfl (by simp [hObjs3, hObjs2, ctorFresh1, ctorFresh0]) hShFinal
  -- SpecBridge concrete prefix (`oproj`, `uproj`, `sproj`, `isShared`, `inc`, `dec`)!
  obtain ⟨objWord, hOproj, hObjWordRel, _⟩ :=
    spec_oproj_refines hHeapRel hBoxRel.toValueRel hCtor hObjAt0
  obtain ⟨hUproj, _⟩ :=
    spec_uproj_refines hHeapRel hBoxRel.toValueRel hCtor hUIdx hUAt0
  obtain ⟨cvKeepS, hSprojGen, hCvKeepSRel⟩ :=
    spec_sproj_refines hHeapRel hBoxRel.toValueRel hCtor hReadS0
  have hSproj : readScalarUInt32Field mem boxWord 2 0 = .ok keepS :=
    readScalarUInt32Field_of_readScalarField hSprojGen hCvKeepSRel
  have hIsSh : readIsShared mem boxWord = .ok 1 := by
    simpa [hPolicyFalse] using spec_isShared_refines hHeapRel hBoxRel.toValueRel hLv
  obtain ⟨objRef, hObjRef⟩ := shallowObjValue_isObject hSh
  have hRetainRef : Spec.retains h (.object objRef) 1 true = .ok h1 := hObjRef ▸ hRetain
  obtain ⟨mem1, hInc, hCur1, hHeapRel1⟩ :=
    spec_inc_refines hHeapRel (hObjRef ▸ hObjWordRel) hRetainRef
  obtain ⟨mem2, hDec, hCur2, hHeapRel2⟩ :=
    spec_dec_refines hHeapRel1 hBoxRel hRelease
  have hCurEq2 : mem2.heapCursor = mem.heapCursor := hCur2.trans hCur1
  -- 1. Source execution (20 steps)
  have hSrc : ReuseSourceBehaves srcOracle
      ⟨boxLoc, newMod, { heap := h, globals := [], world := world, trace := #[] }⟩
      (.terminates #[] world sObs) := by
    let rt0 : Spec.Runtime .bits32 := { heap := h, globals := [], world := world, trace := #[] }
    let rt1 : Spec.Runtime .bits32 := { rt0 with heap := h1 }
    let rt2 : Spec.Runtime .bits32 := { rt0 with heap := h2 }
    let rt3 : Spec.Runtime .bits32 := { rt0 with heap := h3 }
    let rt4 : Spec.Runtime .bits32 := { rt0 with heap := h4 }
    let rt5 : Spec.Runtime .bits32 := { rt0 with heap := h5 }
    let rtF : Spec.Runtime .bits32 := { rt0 with heap := hFinal }
    let bVal : Spec.Value .bits32 := .object (.heap boxLoc)
    let fVal : Spec.Value .bits32 := .object (.heap freshLoc)
    let mVal : Spec.Value .bits32 := .scalar (.uint32 newMod)
    let uVal : Spec.Value .bits32 := .scalar (.usize keepU)
    let sVal : Spec.Value .bits32 := .scalar (.uint32 keepS)
    let st0 := Spec.start reuseSpecModule reuseEntryName #[bVal, mVal] rt0
    let env0 : Spec.Env .bits32 := [(uFVar 2, mVal), (uFVar 1, bVal)]
    let env1 : Spec.Env .bits32 := (uFVar 3, objVal) :: env0
    let env2 : Spec.Env .bits32 := (uFVar 4, uVal) :: env1
    let env3 : Spec.Env .bits32 := (uFVar 5, sVal) :: env2
    let sc0 : Spec.Scope .bits32 := { env := env0, joins := [], result := some .object }
    let sc1 : Spec.Scope .bits32 := { env := env1, joins := [], result := some .object }
    let sc2 : Spec.Scope .bits32 := { env := env2, joins := [], result := some .object }
    let sc3 : Spec.Scope .bits32 := { env := env3, joins := [], result := some .object }
    let j11 : Spec.Join .bits32 := ⟨entryJp11Decl, env3, []⟩
    let sc4 : Spec.Scope .bits32 := { env := env3, joins := [(uFVar 11, j11)], result := some .object }
    let sc5 : Spec.Scope .bits32 := { env := (uFVar 12, .scalar (.uint8 1)) :: env3, joins := [(uFVar 11, j11)], result := some .object }
    let envJp11 : Spec.Env .bits32 := (uFVar 7, .scalar (.uint8 1)) :: (uFVar 6, .erased) :: env3
    let scJp11 : Spec.Scope .bits32 := { env := envJp11, joins := [], result := some .object }
    let j9 : Spec.Join .bits32 := ⟨entryJp9Decl, envJp11, []⟩
    let scJp11' : Spec.Scope .bits32 := { env := envJp11, joins := [(uFVar 9, j9)], result := some .object }
    let scShared : Spec.Scope .bits32 := { env := (uFVar 10, fVal) :: envJp11, joins := [(uFVar 9, j9)], result := some .object }
    let scJp9 : Spec.Scope .bits32 := { env := (uFVar 8, fVal) :: envJp11, joins := [], result := some .object }
    have hObjValMatch : Spec.Value.matchesType objVal .tobject = true := by
      rw [hObjRef]; cases objRef <;> rfl
    have hAt2 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 2 =
        .inr { control := .code sc0 reuseEntryCode, frames := [], rt := rt0 } := rfl
    have hAt3 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 3 =
        .inr { control := .code sc1 entryAfterOproj, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt2]
      dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
      let d0 : LCNF.LetDecl .impure := match reuseEntryCode with | .let d _ => d | _ => default
      have hEq : reuseEntryCode = .let d0 entryAfterOproj := rfl
      rw [hEq]; dsimp only
      have hTy : ImpureType.ofExpr? d0.type = some .tobject := rfl
      have hV : d0.value = .oproj 0 (uFVar 1) := rfl
      rw [hTy, hV]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hG : sc0.get (uFVar 1) = .ok bVal := rfl
      rw [hG]; dsimp only [Bind.bind, Except.bind]
      rw [hCtor]; dsimp only [Bind.bind, Except.bind]
      rw [hObjAt0]
      have hFid : d0.fvarId = uFVar 3 := rfl
      have hNe1 : (ImpureType.tobject == ImpureType.erased) = false := rfl
      have hNe2 : (ImpureType.tobject == ImpureType.void) = false := rfl
      dsimp only [Spec.need, Spec.continueLet, Spec.checkedValue, Spec.ensure,
        Bind.bind, Except.bind, pure, Except.pure, sc0]
      rw [hFid]
      simp [hNe1, hNe2, hObjValMatch, sc1, env1]
    have hAt4 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 4 =
        .inr { control := .code sc2 entryAfterUproj, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt3]
      dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
      let d1 : LCNF.LetDecl .impure := match entryAfterOproj with | .let d _ => d | _ => default
      have hEq : entryAfterOproj = .let d1 entryAfterUproj := rfl
      rw [hEq]; dsimp only
      have hTy : ImpureType.ofExpr? d1.type = some (.scalar .usize) := rfl
      have hV : d1.value = .uproj 1 (uFVar 1) := rfl
      rw [hTy, hV]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hG : sc1.get (uFVar 1) = .ok bVal := rfl
      rw [hG]; dsimp only [Bind.bind, Except.bind]
      rw [hCtor]; dsimp only [Bind.bind, Except.bind]
      rw [hUIdx]; dsimp only [Bind.bind, Except.bind]
      rw [hUAt0]; rfl
    have hAt5 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 5 =
        .inr { control := .code sc3 entryAfterSproj, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt4]
      dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
      let d2 : LCNF.LetDecl .impure := match entryAfterUproj with | .let d _ => d | _ => default
      have hEq : entryAfterUproj = .let d2 entryAfterSproj := rfl
      rw [hEq]; dsimp only
      have hTy : ImpureType.ofExpr? d2.type = some (.scalar .uint32) := rfl
      have hV : d2.value = .sproj 2 0 (uFVar 1) := rfl
      rw [hTy, hV]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hG : sc2.get (uFVar 1) = .ok bVal := rfl
      rw [hG]; dsimp only [Bind.bind, Except.bind]
      rw [hCtor]; dsimp only [Bind.bind, Except.bind]
      rw [hReadS0]; rfl
    have hAt6 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 6 =
        .inr { control := .code sc4 entryAfterJp11, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt5]; rfl
    have hAt7 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 7 =
        .inr { control := .code sc5 entryOuterCases, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt6]
      dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
      let dSh : LCNF.LetDecl .impure := match entryAfterJp11 with | .let d _ => d | _ => default
      have hEq : entryAfterJp11 = .let dSh entryOuterCases := rfl
      rw [hEq]; dsimp only
      have hTy : ImpureType.ofExpr? dSh.type = some (.scalar .uint8) := rfl
      have hV : dSh.value = .isShared (uFVar 1) := rfl
      rw [hTy, hV]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hG : sc4.get (uFVar 1) = .ok bVal := rfl
      rw [hG]; dsimp only [bVal, rt0, Spec.Value.loc?, Spec.need, Bind.bind, Except.bind]
      rw [hLv]; dsimp only
      rw [hPolicyFalse]; rfl
    have hAt8 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 8 =
        .inr { control := .code sc5 entryOuterArm1, frames := [], rt := rt0 } := by
      rw [specAtTime_succ hAt7]; rfl
    have hAt9 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 9 =
        .inr { control := .code sc5 entryOuterArm1AfterInc, frames := [], rt := rt1 } := by
      rw [specAtTime_succ hAt8]
      dsimp only [Spec.step, Spec.advance, Spec.runCode]
      have hEq : entryOuterArm1 = .inc (uFVar 3) 1 true false entryOuterArm1AfterInc := rfl
      rw [hEq]; dsimp only [rt0, Bind.bind, Except.bind]
      have hG3 : sc5.get (uFVar 3) = .ok objVal := rfl
      rw [hG3]; dsimp only [Bind.bind, Except.bind]
      rw [hRetain]; rfl
    have hAt10 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 10 =
        .inr { control := .code sc5 entryOuterArm1AfterDec, frames := [], rt := rt2 } := by
      rw [specAtTime_succ hAt9]
      dsimp only [Spec.step, Spec.advance, Spec.runCode]
      have hEq : entryOuterArm1AfterInc = .dec (uFVar 1) 1 true false none entryOuterArm1AfterDec := rfl
      rw [hEq]; dsimp only [rt1, rt0, bVal, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
      have hG1 : sc5.get (uFVar 1) = .ok bVal := rfl
      rw [hG1]; dsimp only [bVal, Bind.bind, Except.bind]
      rw [hRelease]; rfl
    have hAt11 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 11 =
        .inr { control := .code scJp11 reuseJp11Body, frames := [], rt := rt2 } := by
      rw [specAtTime_succ hAt10]
      dsimp only [Spec.step, Spec.advance, Spec.runCode]
      have hEq : entryOuterArm1AfterDec = .jmp (uFVar 11) #[.erased, .fvar (uFVar 12)] := rfl
      rw [hEq]; dsimp only
      have hLk : sc5.joins.lookup (uFVar 11) = some j11 := rfl
      rw [hLk]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hArgs : (#[.erased, .fvar (uFVar 12)] : Array (LCNF.Arg .impure)).mapM sc5.arg =
          .ok #[.erased, .scalar (.uint8 1)] := array_mapM_pair _ _ _ _ _ rfl rfl
      rw [hArgs]; rfl
    have hAt13 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 13 =
        .inr { control := .code scJp11' reuseSharedRebuildArm, frames := [], rt := rt2 } := by
      rw [Spec.atTime, Spec.atTime, hAt11]; rfl
    have hAt14 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 14 =
        .inr { control := .code scShared entrySharedAfterCtor, frames := [], rt := rt3 } := by
      rw [specAtTime_succ hAt13]
      dsimp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet]
      let dC : LCNF.LetDecl .impure := match reuseSharedRebuildArm with | .let d _ => d | _ => default
      have hEq : reuseSharedRebuildArm = .let dC entrySharedAfterCtor := rfl
      rw [hEq]; dsimp only
      have hTy : ImpureType.ofExpr? dC.type = some .object := rfl
      have hV : dC.value = .ctor reuseCtorInfo #[.fvar (uFVar 3)] := rfl
      have hMap : (#[.fvar (uFVar 3)] : Array (LCNF.Arg .impure)).mapM scJp11'.arg = .ok #[objVal] :=
        array_mapM_singleton _ _ _ rfl
      rw [hTy, hV]
      dsimp only [rt2, rt0, Spec.need, Spec.ensure, reuseCtorInfo_layoutFits, reuseCtorInfo_isRef,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [hMap]; dsimp only [reuseCtorInfo, Bind.bind, Except.bind, pure, Except.pure]
      rw [hAllocEq]; rfl
    have hAt15 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 15 =
        .inr { control := .code scShared entrySharedAfterUset, frames := [], rt := rt4 } := by
      rw [specAtTime_succ hAt14]
      dsimp only [Spec.step, Spec.advance, Spec.runCode]
      have hEq : entrySharedAfterCtor = .uset (uFVar 10) 1 (uFVar 4) entrySharedAfterUset := rfl
      rw [hEq]; dsimp only [rt3, rt0]
      have hG4 : scShared.get (uFVar 4) = .ok uVal := rfl
      have hG10 : scShared.get (uFVar 10) = .ok fVal := rfl
      rw [hG4]; dsimp only [uVal, Bind.bind, Except.bind]
      rw [hG10]; dsimp only [fVal, Bind.bind, Except.bind]
      have hModU' := hModUset
      dsimp only [Bind.bind, Except.bind] at hModU'
      rw [hModU']; rfl
    have hAt16 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 16 =
        .inr { control := .code scShared entrySharedAfterSset0, frames := [], rt := rt5 } := by
      rw [specAtTime_succ hAt15]
      dsimp only [Spec.step, Spec.advance, Spec.runCode]
      have hEq : entrySharedAfterUset = .sset (uFVar 10) 2 0 (uFVar 5) (Expr.const `UInt32 []) entrySharedAfterSset0 := rfl
      rw [hEq]; dsimp only [rt4, rt0]
      have hG5 : scShared.get (uFVar 5) = .ok sVal := rfl
      have hG10 : scShared.get (uFVar 10) = .ok fVal := rfl
      rw [hG5]; dsimp only [sVal, Spec.ensure, ImpureType.ofExpr?, Spec.ScalarValue.type,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [hG10]; dsimp only [fVal, Bind.bind, Except.bind]
      rw [hModSset0]; rfl
    have hAt17 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 17 =
        .inr { control := .code scJp9 reuseJp9Body, frames := [], rt := rt5 } := by
      rw [specAtTime_succ hAt16]
      dsimp only [Spec.step, Spec.advance, Spec.runCode]
      have hEq : entrySharedAfterSset0 = .jmp (uFVar 9) #[.fvar (uFVar 10)] := rfl
      rw [hEq]; dsimp only
      have hLk : scShared.joins.lookup (uFVar 9) = some j9 := rfl
      rw [hLk]; dsimp only [Spec.need, Bind.bind, Except.bind]
      have hArgs : (#[.fvar (uFVar 10)] : Array (LCNF.Arg .impure)).mapM scShared.arg =
          .ok #[fVal] := array_mapM_singleton _ _ _ rfl
      rw [hArgs]; rfl
    have hAt18 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 18 =
        .inr { control := .code scJp9 entryJp9Ret, frames := [], rt := rtF } := by
      rw [specAtTime_succ hAt17]
      dsimp only [Spec.step, Spec.advance, Spec.runCode]
      have hEq : reuseJp9Body = .sset (uFVar 8) 2 4 (uFVar 2) (Expr.const `UInt32 []) entryJp9Ret := rfl
      rw [hEq]; dsimp only [rt5, rt0]
      have hG2 : scJp9.get (uFVar 2) = .ok mVal := rfl
      have hG8 : scJp9.get (uFVar 8) = .ok fVal := rfl
      rw [hG2]; dsimp only [mVal, Spec.ensure, ImpureType.ofExpr?, Spec.ScalarValue.type,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [hG8]; dsimp only [fVal, Bind.bind, Except.bind]
      rw [hModSset4]; rfl
    have hAt19 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 19 =
        .inr { control := .ret fVal .owned, frames := [], rt := rtF } := by
      rw [specAtTime_succ hAt18]; rfl
    have hAt20 : Spec.atTime reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle st0 20 =
        .inl (.terminates #[] world sObs) := by
      rw [specAtTime_succ hAt19]
      dsimp only [Spec.step, Spec.advance]
      rw [hObsFinal]; rfl
    refine ⟨rfl, .terminates #[] world sObs, .finite hAt20, ?_⟩
    simp [Spec.publicBehavior, Spec.publicTrace]
  -- 2. Shared target prefix (steps 0..43 up to `.call 6`!)
  let init : ReuseTargetInit := ⟨boxWord, newMod, mem, world⟩
  let s0 := reuseTargetStart init
  let st0 := reuseInitialStore mem world
  let st1 : Wasm.Store ReuseHostState := { st0 with host := { st0.host with mem := mem1, lastTrap? := none } }
  let st2 : Wasm.Store ReuseHostState := { st0 with host := { st0.host with mem := mem2, lastTrap? := none } }
  let bw := UInt32.ofNat boxWord.value
  let ow := UInt32.ofNat objWord.value
  let ku := UInt32.ofBitVec keepU
  have hPrefix43 :
      reuseTargetAtTime s0 43 =
      .inr ⟨st2,
        .running
          { params := [.i32 bw, .i32 newMod]
            locals := [.i32 ow, .i32 ku, .i32 keepS, .i32 0, .i32 1, .i32 0, .i32 0, .i32 1]
            values := [.i32 ow] }
          [ .call 6, .localSet 8,
            .localGet 8, .localGet 3, .call 7,
            .localGet 8, .localGet 4, .call 8,
            .localGet 8, .localSet 7, .br 2 ],
          [ .label 0 [] [],
            .label 0 [] [],
            .label 0 [] [.localGet 7, .localGet 1, .call 9, .localGet 7, .ret] ]⟩ := by
    have t0 : reuseTargetAtTime s0 0 =
        .inr ⟨st0, .running
          { params := [.i32 bw, .i32 newMod]
            locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0]
            values := [] }
          reuseExpectedWasm.funcs[0]!.body, []⟩ := rfl
    have t1 := (reuseTargetAtTime_succ s0 _ 0 t0).trans (reuseStep_localGet 0 _ _ 0 _ _ _ rfl)
    have t2 := (reuseTargetAtTime_succ s0 _ 1 t1).trans (reuseStep_call0_oproj 1 _ _ _ _ boxWord objWord [] rfl hOproj)
    have t3 := (reuseTargetAtTime_succ s0 _ 2 t2).trans (reuseStep_localSet 2 _ _ _ 2 _ [] _ _ rfl rfl)
    have t4 := (reuseTargetAtTime_succ s0 _ 3 t3).trans (reuseStep_localGet 3 _ _ 0 _ _ _ rfl)
    have t5 := (reuseTargetAtTime_succ s0 _ 4 t4).trans (reuseStep_call1_uproj 4 _ _ _ _ boxWord ku [] rfl hUproj)
    have t6 := (reuseTargetAtTime_succ s0 _ 5 t5).trans (reuseStep_localSet 5 _ _ _ 3 _ [] _ _ rfl rfl)
    have t7 := (reuseTargetAtTime_succ s0 _ 6 t6).trans (reuseStep_localGet 6 _ _ 0 _ _ _ rfl)
    have t8 := (reuseTargetAtTime_succ s0 _ 7 t7).trans (reuseStep_call2_sproj 7 _ _ _ _ boxWord keepS [] rfl hSproj)
    have t9 := (reuseTargetAtTime_succ s0 _ 8 t8).trans (reuseStep_localSet 8 _ _ _ 4 _ [] _ _ rfl rfl)
    have t10 := (reuseTargetAtTime_succ s0 _ 9 t9).trans (reuseStep_block 9 _ _ _ _ _)
    have t11 := (reuseTargetAtTime_succ s0 _ 10 t10).trans (reuseStep_localGet 10 _ _ 0 _ _ _ rfl)
    have t12 := (reuseTargetAtTime_succ s0 _ 11 t11).trans (reuseStep_call3_isShared 11 _ _ _ _ boxWord 1 [] rfl hIsSh)
    have t13 := (reuseTargetAtTime_succ s0 _ 12 t12).trans (reuseStep_localSet 12 _ _ _ 9 _ [] _ _ rfl rfl)
    have t14 := (reuseTargetAtTime_succ s0 _ 13 t13).trans (reuseStep_localGet 13 _ _ 9 _ _ _ rfl)
    have t15 := (reuseTargetAtTime_succ s0 _ 14 t14).trans (reuseStep_const 14 _ _ 0 _ _)
    have t16 := (reuseTargetAtTime_succ s0 _ 15 t15).trans (reuseStep_eq 15 _ _ 1 0 [] _ _ rfl)
    have t17 := (reuseTargetAtTime_succ s0 _ 16 t16).trans (reuseStep_iff_zero 16 _ _ [] _ _ _ _ rfl)
    have t18 := (reuseTargetAtTime_succ s0 _ 17 t17).trans (reuseStep_localGet 17 _ _ 9 _ _ _ rfl)
    have t19 := (reuseTargetAtTime_succ s0 _ 18 t18).trans (reuseStep_const 18 _ _ 1 _ _)
    have t20 := (reuseTargetAtTime_succ s0 _ 19 t19).trans (reuseStep_eq 19 _ _ 1 1 [] _ _ rfl)
    have t21 := (reuseTargetAtTime_succ s0 _ 20 t20).trans (reuseStep_iff_one 20 _ _ [] _ _ _ _ rfl)
    have t22 := (reuseTargetAtTime_succ s0 _ 21 t21).trans (reuseStep_localGet 21 _ _ 2 _ _ _ rfl)
    have t23 := (reuseTargetAtTime_succ s0 _ 22 t22).trans (reuseStep_call4_inc 22 _ _ _ _ objWord mem1 [] rfl hInc)
    have t24 := (reuseTargetAtTime_succ s0 _ 23 t23).trans (reuseStep_localGet 23 _ _ 0 _ _ _ rfl)
    have t25 := (reuseTargetAtTime_succ s0 _ 24 t24).trans (reuseStep_call5_dec 24 _ _ _ _ boxWord mem2 [] rfl hDec)
    have t26 := (reuseTargetAtTime_succ s0 _ 25 t25).trans (reuseStep_const 25 _ _ 0 _ _)
    have t27 := (reuseTargetAtTime_succ s0 _ 26 t26).trans (reuseStep_localGet 26 _ _ 9 _ _ _ rfl)
    have t28 := (reuseTargetAtTime_succ s0 _ 27 t27).trans (reuseStep_localSet 27 _ _ _ 6 _ _ _ _ rfl rfl)
    have t29 := (reuseTargetAtTime_succ s0 _ 28 t28).trans (reuseStep_localSet 28 _ _ _ 5 _ _ _ _ rfl rfl)
    have t30 := (reuseTargetAtTime_succ s0 _ 29 t29).trans (reuseStep_br 29 _ _ 2 _ _)
    have t31 := (reuseTargetAtTime_succ s0 _ 30 t30).trans (reuseStep_break_succ 30 _ _ 1 0 _ _ _)
    have t32 := (reuseTargetAtTime_succ s0 _ 31 t31).trans (reuseStep_break_succ 31 _ _ 0 0 _ _ _)
    have t33 := (reuseTargetAtTime_succ s0 _ 32 t32).trans (reuseStep_break_zero 32 _ _ _ _ _)
    have t34 := (reuseTargetAtTime_succ s0 _ 33 t33).trans (reuseStep_block 33 _ _ _ _ _)
    have t35 := (reuseTargetAtTime_succ s0 _ 34 t34).trans (reuseStep_localGet 34 _ _ 6 _ _ _ rfl)
    have t36 := (reuseTargetAtTime_succ s0 _ 35 t35).trans (reuseStep_const 35 _ _ 0 _ _)
    have t37 := (reuseTargetAtTime_succ s0 _ 36 t36).trans (reuseStep_eq 36 _ _ 1 0 [] _ _ rfl)
    have t38 := (reuseTargetAtTime_succ s0 _ 37 t37).trans (reuseStep_iff_zero 37 _ _ [] _ _ _ _ rfl)
    have t39 := (reuseTargetAtTime_succ s0 _ 38 t38).trans (reuseStep_localGet 38 _ _ 6 _ _ _ rfl)
    have t40 := (reuseTargetAtTime_succ s0 _ 39 t39).trans (reuseStep_const 39 _ _ 1 _ _)
    have t41 := (reuseTargetAtTime_succ s0 _ 40 t40).trans (reuseStep_eq 40 _ _ 1 1 [] _ _ rfl)
    have t42 := (reuseTargetAtTime_succ s0 _ 41 t41).trans (reuseStep_iff_one 41 _ _ [] _ _ _ _ rfl)
    exact (reuseTargetAtTime_succ s0 _ 42 t42).trans (reuseStep_localGet 42 _ _ 2 _ _ _ rfl)
  -- Post-state facts on `hFinal` for both `boxLoc` (decremented / frozen untouched) and `freshLoc`!
  have hBoxLt : boxLoc < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
  have hBoxNeFresh : boxLoc ≠ freshLoc := Nat.ne_of_lt hBoxLt
  have hBoxAtFinal : hFinal[boxLoc]? =
      some (if cell.persistent || cell.frozen then cell else { cell with rc := cell.rc - 1 }) := by
    have hBoxAt3 : h3[boxLoc]? =
        some (if cell.persistent || cell.frozen then cell else { cell with rc := cell.rc - 1 }) := by
      have hLt2 : boxLoc < h2.size := by rw [hSz2, hSz1]; exact hBoxLt
      rw [Array.getElem?_push_lt hLt2]
      rw [Array.getElem?_eq_getElem hLt2] at hAtBox2
      exact hAtBox2
    simp only [hFinal, h5, h4, array_getElem?_setIfInBounds_other _ _ hBoxNeFresh]
    exact hBoxAt3
  have hFreshBytes3 : ctorFresh3 =
      { ctorFresh1 with scalarBytes :=
        #[some (keepS.toNat / 1).toUInt8, some (keepS.toNat / 256).toUInt8,
          some (keepS.toNat / 65536).toUInt8, some (keepS.toNat / 16777216).toUInt8,
          some (newMod.toNat / 1).toUInt8, some (newMod.toNat / 256).toUInt8,
          some (newMod.toNat / 65536).toUInt8, some (newMod.toNat / 16777216).toUInt8] } := by
    have hSzObj1 : ctorFresh1.objectFields.size = 1 := rfl
    have hSzUs1 : ctorFresh1.usizeFields.size = 1 := by simp [ctorFresh1, ctorFresh0]
    have hSzSc1 : ctorFresh1.scalarBytes.size = 8 := by simp [ctorFresh1, ctorFresh0]
    have hEval2 : ctorFresh1.write 2 0 (.uint32 keepS) =
        .ok { ctorFresh1 with scalarBytes :=
          #[some (keepS.toNat / 1).toUInt8, some (keepS.toNat / 256).toUInt8,
            some (keepS.toNat / 65536).toUInt8, some (keepS.toNat / 16777216).toUInt8,
            none, none, none, none] } := by
      unfold Spec.Constructor.write Spec.Constructor.width Spec.ensure
      have hCond : (ScalarType.uint32 != ScalarType.usize && 2 == 1 + 1 && decide (0 + 4 ≤ 8)) = true := by decide
      simp only [Spec.ScalarValue.type, ScalarType.byteWidth, hSzObj1, hSzUs1, hSzSc1, hCond,
        ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
      rw [forIn_range4_exec_yield]
      rfl
    rw [hWrite0] at hEval2; cases hEval2
    let cf2 : Spec.Constructor .bits32 :=
      { ctorFresh1 with scalarBytes :=
          #[some (keepS.toNat / 1).toUInt8, some (keepS.toNat / 256).toUInt8,
            some (keepS.toNat / 65536).toUInt8, some (keepS.toNat / 16777216).toUInt8,
            none, none, none, none] }
    have hEval3 : cf2.write 2 4 (.uint32 newMod) =
        .ok { ctorFresh1 with scalarBytes :=
          #[some (keepS.toNat / 1).toUInt8, some (keepS.toNat / 256).toUInt8,
            some (keepS.toNat / 65536).toUInt8, some (keepS.toNat / 16777216).toUInt8,
            some (newMod.toNat / 1).toUInt8, some (newMod.toNat / 256).toUInt8,
            some (newMod.toNat / 65536).toUInt8, some (newMod.toNat / 16777216).toUInt8] } := by
      unfold Spec.Constructor.write Spec.Constructor.width Spec.ensure
      have hSc2 : cf2.scalarBytes.size = 8 := rfl
      have hCond : (ScalarType.uint32 != ScalarType.usize && 2 == 1 + 1 && decide (4 + 4 ≤ 8)) = true := by decide
      simp only [cf2, Spec.ScalarValue.type, ScalarType.byteWidth, hSzObj1, hSzUs1, hSc2, hCond,
        ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
      rw [forIn_range4_exec_yield]
      rfl
    rw [hWrite4] at hEval3; cases hEval3; rfl
  have hBytesRoundtrip : ∀ v : UInt32,
      Spec.ScalarValue.ofBits (a := .bits32)
        (0 + (v.toNat / 1).toUInt8.toNat * 1 + (v.toNat / 256).toUInt8.toNat * 256 +
         (v.toNat / 65536).toUInt8.toNat * 65536 + (v.toNat / 16777216).toUInt8.toNat * 16777216) .uint32 =
      .uint32 v := by
    intro v
    simp only [Spec.ScalarValue.ofBits, Nat.toUInt8, UInt8.toNat_ofNat']
    congr 1
    apply UInt32.toNat_inj.mp
    have hLt := v.toNat_lt
    have hSz : UInt32.size = 4294967296 := rfl
    simp only [UInt32.toNat_ofNat']
    omega
  have hSzObj1 : ctorFresh1.objectFields.size = 1 := rfl
  have hSzUs1 : ctorFresh1.usizeFields.size = 1 := by simp [ctorFresh1, ctorFresh0]
  have hFreshReadS0 : ctorFresh3.read 2 0 .uint32 = .ok (.uint32 keepS) := by
    rw [hFreshBytes3]
    let cf3 : Spec.Constructor .bits32 :=
      { ctorFresh1 with scalarBytes :=
        #[some (keepS.toNat / 1).toUInt8, some (keepS.toNat / 256).toUInt8,
          some (keepS.toNat / 65536).toUInt8, some (keepS.toNat / 16777216).toUInt8,
          some (newMod.toNat / 1).toUInt8, some (newMod.toNat / 256).toUInt8,
          some (newMod.toNat / 65536).toUInt8, some (newMod.toNat / 16777216).toUInt8] }
    have hSc3 : cf3.scalarBytes.size = 8 := rfl
    have hStep : cf3.read 2 0 .uint32 =
        .ok (Spec.ScalarValue.ofBits (a := .bits32)
          (0 + (keepS.toNat / 1).toUInt8.toNat * 1 + (keepS.toNat / 256).toUInt8.toNat * 256 +
           (keepS.toNat / 65536).toUInt8.toNat * 65536 + (keepS.toNat / 16777216).toUInt8.toNat * 16777216) .uint32) := by
      unfold Spec.Constructor.read Spec.Constructor.width Spec.ensure
      have hCond : (ScalarType.uint32 != ScalarType.usize && 2 == 1 + 1 && decide (0 + 4 ≤ 8)) = true := by decide
      simp only [cf3, ScalarType.byteWidth, hSzObj1, hSzUs1, hSc3, hCond, ↓reduceIte,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [forIn_range4_exec_ok (s0 := 0 + (keepS.toNat / 1).toUInt8.toNat * 1)
            (s1 := 0 + (keepS.toNat / 1).toUInt8.toNat * 1 + (keepS.toNat / 256).toUInt8.toNat * 256)
            (s2 := 0 + (keepS.toNat / 1).toUInt8.toNat * 1 + (keepS.toNat / 256).toUInt8.toNat * 256 +
              (keepS.toNat / 65536).toUInt8.toNat * 65536)
            (s3 := 0 + (keepS.toNat / 1).toUInt8.toNat * 1 + (keepS.toNat / 256).toUInt8.toNat * 256 +
              (keepS.toNat / 65536).toUInt8.toNat * 65536 + (keepS.toNat / 16777216).toUInt8.toNat * 16777216)
            rfl rfl rfl rfl]
    rw [hStep, hBytesRoundtrip keepS]
  have hFreshReadS4 : ctorFresh3.read 2 4 .uint32 = .ok (.uint32 newMod) := by
    rw [hFreshBytes3]
    let cf3 : Spec.Constructor .bits32 :=
      { ctorFresh1 with scalarBytes :=
        #[some (keepS.toNat / 1).toUInt8, some (keepS.toNat / 256).toUInt8,
          some (keepS.toNat / 65536).toUInt8, some (keepS.toNat / 16777216).toUInt8,
          some (newMod.toNat / 1).toUInt8, some (newMod.toNat / 256).toUInt8,
          some (newMod.toNat / 65536).toUInt8, some (newMod.toNat / 16777216).toUInt8] }
    have hSc3 : cf3.scalarBytes.size = 8 := rfl
    have hStep : cf3.read 2 4 .uint32 =
        .ok (Spec.ScalarValue.ofBits (a := .bits32)
          (0 + (newMod.toNat / 1).toUInt8.toNat * 1 + (newMod.toNat / 256).toUInt8.toNat * 256 +
           (newMod.toNat / 65536).toUInt8.toNat * 65536 + (newMod.toNat / 16777216).toUInt8.toNat * 16777216) .uint32) := by
      unfold Spec.Constructor.read Spec.Constructor.width Spec.ensure
      have hCond : (ScalarType.uint32 != ScalarType.usize && 2 == 1 + 1 && decide (4 + 4 ≤ 8)) = true := by decide
      simp only [cf3, ScalarType.byteWidth, hSzObj1, hSzUs1, hSc3, hCond, ↓reduceIte,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [forIn_range4_exec_ok (s0 := 0 + (newMod.toNat / 1).toUInt8.toNat * 1)
            (s1 := 0 + (newMod.toNat / 1).toUInt8.toNat * 1 + (newMod.toNat / 256).toUInt8.toNat * 256)
            (s2 := 0 + (newMod.toNat / 1).toUInt8.toNat * 1 + (newMod.toNat / 256).toUInt8.toNat * 256 +
              (newMod.toNat / 65536).toUInt8.toNat * 65536)
            (s3 := 0 + (newMod.toNat / 1).toUInt8.toNat * 1 + (newMod.toNat / 256).toUInt8.toNat * 256 +
              (newMod.toNat / 65536).toUInt8.toNat * 65536 + (newMod.toNat / 16777216).toUInt8.toNat * 16777216)
            rfl rfl rfl rfl]
    rw [hStep, hBytesRoundtrip newMod]
  refine ⟨hFinal, sObs, hBoxAtFinal,
    ⟨ctorFresh3, hFreshAtFinal, by simp [hTag3, hTag2, ctorFresh1, ctorFresh0],
      by simp [hObjs3, hObjs2, ctorFresh1, ctorFresh0],
      by simp [hUs3, hUs2, ctorFresh1, ctorFresh0], hFreshReadS0, hFreshReadS4⟩,
    hObsFinal, hSrc, ?_, ?_⟩
  · -- Case A: Sufficient headroom (`mem.heapCursor + 48 ≤ wordModulus`)
    intro hRoom
    have hRoom2 : mem2.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus := by
      rw [hCurEq2]; exact hRoom
    obtain ⟨mem3, freshWord, hAlloc⟩ :=
      spec_allocCtor_eq_ok_of_capacity hHeapRel2 reuseCtorInfo #[objWord]
        reuseCtorInfo_layoutFits reuseCtorInfo_isRef rfl hRoom2
    have hFieldRel : ∀ (i : Nat) (v : Spec.Value .bits32), (#[objVal] : Array (Spec.Value .bits32))[i]? = some v →
        ∃ w, (#[objWord] : Array Word32)[i]? = some w ∧ SpecObjectRel addrMap w v := by
      intro i v hv
      have hi : i < 1 := (Array.getElem?_eq_some_iff.mp hv).1
      have hi0 : i = 0 := by omega
      subst hi0; simp at hv; subst hv
      exact ⟨objWord, rfl, hObjWordRel⟩
    have hAllocRef := spec_allocCtor_refines hHeapRel2 reuseCtorInfo #[objWord] #[objVal]
      reuseCtorInfo_layoutFits rfl rfl hFieldRel hAlloc
    simp only [reuseCtorInfo_isRef, ↓reduceIte, Spec.alloc] at hAllocRef
    rw [hFreshLocEq] at hAllocRef
    obtain ⟨hExt, hHeapRel3, hFreshValRel⟩ := hAllocRef
    let addrMap' := addrMap.extend freshLoc freshWord
    have hHeapRel3' : SpecHeapRel h3 mem3 addrMap' := hHeapRel3
    have hFreshValRel' : SpecValueRel addrMap' (.word32 freshWord) (.object (.heap freshLoc)) := hFreshValRel
    have hFreshObjRel : SpecObjectRel addrMap' freshWord (.object (.heap freshLoc)) :=
      hFreshValRel'.toObjectRel (fun _ hEq => by cases hEq)
    -- Fresh address & cursor facts: `freshWord.value = mem.heapCursor`, `freshWord ≠ boxWord`, `mem3.heapCursor = mem.heapCursor + 48`
    have hFreshAddrEq : freshWord.value = mem.heapCursor := by
      have hBounds := layoutFits_bits32_ref_bounds reuseCtorInfo_layoutFits reuseCtorInfo_isRef
      obtain ⟨mid, hObjAlloc, _, _⟩ :=
        allocateConstructor_nonempty_decompose mem2 mem3 reuseCtorInfo #[objWord] freshWord
          rfl hBounds.1 hBounds.2.1 hBounds.2.2.1 hBounds.2.2.2.1 hBounds.2.2.2.2 hAlloc
      exact (hHeapRel2.frontier.allocateObject_address hObjAlloc).trans hCurEq2
    have hFreshCur3 : mem3.heapCursor = mem.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes := by
      have hBounds := layoutFits_bits32_ref_bounds reuseCtorInfo_layoutFits reuseCtorInfo_isRef
      obtain ⟨mid, hObjAlloc, _, hCurEqMid⟩ :=
        allocateConstructor_nonempty_decompose mem2 mem3 reuseCtorInfo #[objWord] freshWord
          rfl hBounds.1 hBounds.2.1 hBounds.2.2.1 hBounds.2.2.2.1 hBounds.2.2.2.2 hAlloc
      have hExtMid := MemoryState.allocateObject_extent hObjAlloc
      have hAlloc48 : align8 (headerBytes + ((ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes - headerBytes)) =
          (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes := by decide
      rw [hCurEqMid, hExtMid, hAlloc48, hFreshAddrEq]
    have hFreshNeBox : freshWord ≠ boxWord := by
      intro hEq
      have hValEq : freshWord.value = boxWord.value := congrArg Word32.value hEq
      have hMin := (MemoryState.PrefixExtension.readLiveHeader_facts mem boxWord boxHdr hBoxHdrRead).2.2.2.1
      have hHdrPos : 0 < headerBytes := by decide
      omega
    -- `uset[1]`, `sset[2, 0]`, `sset[2, 4]` via `SpecBridge`!
    obtain ⟨mem4, hUset, hCur4, hHeapRel4⟩ :=
      spec_uset_refines hHeapRel3' hFreshValRel' keepU hModUset
    obtain ⟨mem5, hSset0Gen, hCur5, hHeapRel5⟩ :=
      spec_sset_refines hHeapRel4 hFreshValRel' (SpecValueRel.uint32 keepS) hModSset0
    have hSset0 : writeScalarUInt32Field mem4 freshWord 2 0 keepS = .ok mem5 :=
      writeScalarUInt32Field_of_writeScalarField hSset0Gen
    obtain ⟨memFinal, hSset4Gen, hCurF, hHeapRelFinal⟩ :=
      spec_sset_refines hHeapRel5 hFreshValRel' (SpecValueRel.uint32 newMod) hModSset4
    have hSset4 : writeScalarUInt32Field mem5 freshWord 2 4 newMod = .ok memFinal :=
      writeScalarUInt32Field_of_writeScalarField hSset4Gen
    have hFinalCur : memFinal.heapCursor = mem.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes := by
      rw [hCurF, hCur5, hCur4, hFreshCur3]
    -- Continue target execution from step 43 to step 64!
    have hTgtOk : ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
        init (.terminates #[] world (memFinal, freshWord)) := by
      rw [reuseTargetBehaves_compiled]
      let stF : Wasm.Store ReuseHostState := { st0 with host := { st0.host with mem := memFinal, lastTrap? := none } }
      apply ReuseTargetRuns.finite (n := 64)
      have t44 := (reuseTargetAtTime_succ s0 _ 43 hPrefix43).trans
        (reuseStep_call6_alloc_ok 43 _ _ _ _ objWord freshWord mem3 [] rfl hAlloc)
      have t45 := (reuseTargetAtTime_succ s0 _ 44 t44).trans (reuseStep_localSet 44 _ _ _ 8 _ [] _ _ rfl rfl)
      have t46 := (reuseTargetAtTime_succ s0 _ 45 t45).trans (reuseStep_localGet 45 _ _ 8 _ _ _ rfl)
      have t47 := (reuseTargetAtTime_succ s0 _ 46 t46).trans (reuseStep_localGet 46 _ _ 3 _ _ _ rfl)
      have t48 := (reuseTargetAtTime_succ s0 _ 47 t47).trans
        (reuseStep_call7_uset 47 _ _ _ _ freshWord ku mem4 [] rfl hUset)
      have t49 := (reuseTargetAtTime_succ s0 _ 48 t48).trans (reuseStep_localGet 48 _ _ 8 _ _ _ rfl)
      have t50 := (reuseTargetAtTime_succ s0 _ 49 t49).trans (reuseStep_localGet 49 _ _ 4 _ _ _ rfl)
      have t51 := (reuseTargetAtTime_succ s0 _ 50 t50).trans
        (reuseStep_call8_sset0 50 _ _ _ _ freshWord keepS mem5 [] rfl hSset0)
      have t52 := (reuseTargetAtTime_succ s0 _ 51 t51).trans (reuseStep_localGet 51 _ _ 8 _ _ _ rfl)
      have t53 := (reuseTargetAtTime_succ s0 _ 52 t52).trans (reuseStep_localSet 52 _ _ _ 7 _ [] _ _ rfl rfl)
      have t54 := (reuseTargetAtTime_succ s0 _ 53 t53).trans (reuseStep_br 53 _ _ 2 _ _)
      have t55 := (reuseTargetAtTime_succ s0 _ 54 t54).trans (reuseStep_break_succ 54 _ _ 1 0 _ _ _)
      have t56 := (reuseTargetAtTime_succ s0 _ 55 t55).trans (reuseStep_break_succ 55 _ _ 0 0 _ _ _)
      have t57 := (reuseTargetAtTime_succ s0 _ 56 t56).trans (reuseStep_break_zero 56 _ _ _ _ _)
      have t58 := (reuseTargetAtTime_succ s0 _ 57 t57).trans (reuseStep_localGet 57 _ _ 7 _ _ _ rfl)
      have t59 := (reuseTargetAtTime_succ s0 _ 58 t58).trans (reuseStep_localGet 58 _ _ 1 _ _ _ rfl)
      have t60 := (reuseTargetAtTime_succ s0 _ 59 t59).trans
        (reuseStep_call9_sset4 59 _ _ _ _ freshWord newMod memFinal [] rfl hSset4)
      have t61 := (reuseTargetAtTime_succ s0 _ 60 t60).trans (reuseStep_localGet 60 _ _ 7 _ _ _ rfl)
      have t62 := (reuseTargetAtTime_succ s0 _ 61 t61).trans (reuseStep_ret 61 _ _ _ _)
      have t63 := (reuseTargetAtTime_succ s0 _ 62 t62).trans (reuseStep_haltReturn 62 _ _)
      exact (reuseTargetAtTime_succ s0 _ 63 t63).trans (reuseStep_halted_ok 63 stF freshWord)
    have hPresFrozHdr :
        ∀ h0, mem.readLiveHeader boxWord = .ok h0 →
          (h0.persistent = true ∨ h0.isFrozen = true) →
          (∃ p b, objVal = .object (.tagged p b)) →
          memFinal.readLiveHeader boxWord = .ok h0 := by
      intro h0 hRd0 hPF0 hTagObj
      rw [hBoxHdrRead] at hRd0; cases hRd0
      obtain ⟨p, b, hObjTag⟩ := hTagObj
      have hObjWordEq : objWord = Word32.encodeImmediate p b := by
        rw [hObjTag] at hObjWordRel; cases hObjWordRel; rfl
      have hMem1Eq : mem1 = mem := by
        unfold incrementReference at hInc
        rw [hObjWordEq, classify_encodeImmediate_bits32] at hInc
        simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at hInc
        exact hInc.symm
      have hBoxHeap : boxWord.classify = .heap := by cases hBoxRel with | heap _ _ _ hh => exact hh
      have hBoxKind : boxHdr.kind = .constructor := by
        obtain ⟨hdr', hRd', hK', _⟩ := hBoxCellRel.header
        rw [hBoxHdrRead] at hRd'; cases hRd'; exact hK'
      have hBoxNotProm : boxHdr.isPromotedTag = false :=
        header_not_promotedTag_of_constructor hBoxKind
      have hMem2Eq : mem2 = mem := by
        rw [hMem1Eq] at hDec
        unfold decrementReferenceOnce decrementReferenceOnceFuel at hDec
        have hPFBool : (boxHdr.persistent || boxHdr.isFrozen) = true := by
          rcases hPF0 with hP | hF
          · simp [hP]
          · simp [hF]
        simp only [hBoxHeap, Bind.bind, Except.bind, liftMemory, hBoxHdrRead, hBoxNotProm,
          hPFBool, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hDec
        exact hDec.symm
      have hBounds := layoutFits_bits32_ref_bounds reuseCtorInfo_layoutFits reuseCtorInfo_isRef
      have hPref3 : mem2.PrefixExtension mem3 :=
        allocateConstructor_nonempty_prefixExtension mem2 mem3 reuseCtorInfo #[objWord] freshWord
          hHeapRel2.frontier rfl hBounds.1 hBounds.2.1 hBounds.2.2.1 hBounds.2.2.2.1 hBounds.2.2.2.2 hAlloc
      have hMinBox := (MemoryState.PrefixExtension.readLiveHeader_facts mem boxWord boxHdr hBoxHdrRead).2.2.2.1
      have hRd3 : mem3.readLiveHeader boxWord = .ok boxHdr := by
        have hRd2 : mem2.readLiveHeader boxWord = .ok boxHdr := hMem2Eq ▸ hBoxHdrRead
        exact hPref3.readLiveHeader_eq_ok boxWord boxHdr (by rw [hMem2Eq]; omega) hRd2
      -- Helper: any `writeUInt32` at offset `off ≥ mem.heapCursor` preserves `readLiveHeader boxWord`!
      have hWriteU32Pres : ∀ (s : MemoryState) (off : Nat) (v : UInt32) (m' : LinearMemory),
          s.readLiveHeader boxWord = .ok boxHdr →
          mem.heapCursor ≤ off →
          off + 3 < s.memory.size →
          s.memory.writeUInt32 off v = .ok m' →
          ({ s with memory := m' } : MemoryState).readLiveHeader boxWord = .ok boxHdr := by
        intro s off v m' hRdS hOffGe hInB hWr
        obtain ⟨m'', hWr', hSzEq, _, _, _, _, hOther⟩ := LinearMemory.writeUInt32_spec s.memory off v hInB
        rw [hWr] at hWr'; cases hWr'
        have hFactsS := MemoryState.PrefixExtension.readLiveHeader_facts s boxWord boxHdr hRdS
        have hBytes : ∀ d, boxWord.value ≤ d → d < boxWord.value + headerBytes →
            m'.readByte d = s.memory.readByte d := by
          intro d hLo hHi
          exact hOther d (by omega) (by omega) (by omega) (by omega)
        have hHdrEq : Header.read m' boxWord = Header.read s.memory boxWord := by
          have hW : ∀ delta, delta + 4 ≤ headerBytes → m'.readUInt32 (boxWord.value + delta) = s.memory.readUInt32 (boxWord.value + delta) := by
            intro delta hDelta
            unfold LinearMemory.readUInt32
            rw [hBytes (boxWord.value + delta) (by omega) (by omega),
                hBytes (boxWord.value + delta + 1) (by omega) (by omega),
                hBytes (boxWord.value + delta + 2) (by omega) (by omega),
                hBytes (boxWord.value + delta + 3) (by omega) (by omega)]
          unfold Header.read; dsimp only
          rw [hW headerKindOffset (by decide), hW headerFlagsOffset (by decide),
              hW headerRefCountOffset (by decide), hW headerAllocationBytesOffset (by decide),
              hW headerAux0Offset (by decide), hW headerAux1Offset (by decide),
              hW headerAux2Offset (by decide), hW headerAux3Offset (by decide)]
        unfold MemoryState.readLiveHeader
        simp [hBoxHeap, hHdrEq, hFactsS.2.1, Bind.bind, Except.bind,
          hFactsS.2.2.1, hFactsS.2.2.2.1, hFactsS.2.2.2.2.1, hSzEq, hFactsS.2.2.2.2.2]
        rfl
      -- Apply `hWriteU32Pres` across `hUset`, `hSset0`, `hSset4`!
      have hCurInB3 : mem3.heapCursor ≤ mem3.memory.size := hHeapRel3'.frontier.cursorInBounds
      have hCurInB4 : mem4.heapCursor ≤ mem4.memory.size := hHeapRel4.frontier.cursorInBounds
      have hCurInB5 : mem5.heapCursor ≤ mem5.memory.size := hHeapRel5.frontier.cursorInBounds
      have hAlloc48 : (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes = 48 := reuseCtorInfo_allocBytes
      have hRd4 : mem4.readLiveHeader boxWord = .ok boxHdr := by
        unfold writeUSizeSlot writeUSizeField at hUset
        cases hCH : readConstructorHeader mem3 freshWord with
        | error _ => rw [hCH] at hUset; cases hUset
        | ok hdrF =>
            rw [hCH] at hUset; simp only [Bind.bind, Except.bind] at hUset
            split at hUset
            · split at hUset
              · cases hWr : mem3.memory.writeUInt32
                    (freshWord.value + headerBytes + target.semanticSlotBytes * (hdrF.aux1.toNat + (1 - hdrF.aux1.toNat)))
                    (UInt32.ofBitVec keepU) with
                | error _ => rw [hWr] at hUset; cases hUset
                | ok m' =>
                    rw [hWr] at hUset
                    simp only [liftMemory, pure, Except.pure, Except.ok.injEq] at hUset
                    subst hUset
                    have hAux1Le : hdrF.aux1.toNat ≤ 1 := by
                      rename_i hC1 _; simp only [Bool.and_eq_true, decide_eq_true_eq] at hC1; exact hC1.1
                    have hInB : freshWord.value + headerBytes + target.semanticSlotBytes * (hdrF.aux1.toNat + (1 - hdrF.aux1.toNat)) + 3 < mem3.memory.size := by
                      have hHB : headerBytes = 32 := rfl
                      have hSB : target.semanticSlotBytes = 4 := rfl
                      rw [hHB, hSB]; omega
                    exact hWriteU32Pres mem3 _ _ m' hRd3 (by rw [hFreshAddrEq]; omega) hInB hWr
              · cases hUset
            · cases hUset
      have hRd5 : mem5.readLiveHeader boxWord = .ok boxHdr := by
        unfold writeScalarUInt32Field at hSset0
        cases hCH : readConstructorHeader mem4 freshWord with
        | error _ => rw [hCH] at hSset0; cases hSset0
        | ok hdrF =>
            rw [hCH] at hSset0; simp only [Bind.bind, Except.bind] at hSset0
            cases hAddr : scalarFieldAddress freshWord hdrF 2 0 4 with
            | error _ => rw [hAddr] at hSset0; cases hSset0
            | ok off =>
                rw [hAddr] at hSset0; dsimp only at hSset0
                cases hWr : mem4.memory.writeUInt32 off keepS with
                | error _ => rw [hWr] at hSset0; cases hSset0
                | ok m' =>
                    rw [hWr] at hSset0
                    simp only [liftMemory, pure, Except.pure, Except.ok.injEq] at hSset0
                    subst hSset0
                    have hOffEq : off = freshWord.value + headerBytes + target.semanticSlotBytes * 2 + 0 := by
                      unfold scalarFieldAddress at hAddr
                      simp only [Bind.bind, Except.bind, pure, Except.pure] at hAddr
                      split at hAddr
                      · split at hAddr
                        · simp only [Except.ok.injEq] at hAddr; exact hAddr.symm
                        · cases hAddr
                      · cases hAddr
                    have hInB : off + 3 < mem4.memory.size := by
                      have hHB : headerBytes = 32 := rfl
                      have hSB : target.semanticSlotBytes = 4 := rfl
                      rw [hOffEq, hHB, hSB]; omega
                    exact hWriteU32Pres mem4 off keepS m' hRd4 (by rw [hOffEq, hFreshAddrEq]; omega) hInB hWr
      unfold writeScalarUInt32Field at hSset4
      cases hCH : readConstructorHeader mem5 freshWord with
      | error _ => rw [hCH] at hSset4; cases hSset4
      | ok hdrF =>
          rw [hCH] at hSset4; simp only [Bind.bind, Except.bind] at hSset4
          cases hAddr : scalarFieldAddress freshWord hdrF 2 4 4 with
          | error _ => rw [hAddr] at hSset4; cases hSset4
          | ok off =>
              rw [hAddr] at hSset4; dsimp only at hSset4
              cases hWr : mem5.memory.writeUInt32 off newMod with
              | error _ => rw [hWr] at hSset4; cases hSset4
              | ok m' =>
                  rw [hWr] at hSset4
                  simp only [liftMemory, pure, Except.pure, Except.ok.injEq] at hSset4
                  subst hSset4
                  have hOffEq : off = freshWord.value + headerBytes + target.semanticSlotBytes * 2 + 4 := by
                    unfold scalarFieldAddress at hAddr
                    simp only [Bind.bind, Except.bind, pure, Except.pure] at hAddr
                    split at hAddr
                    · split at hAddr
                      · simp only [Except.ok.injEq] at hAddr; exact hAddr.symm
                      · cases hAddr
                    · cases hAddr
                  have hInB : off + 3 < mem5.memory.size := by
                    have hHB : headerBytes = 32 := rfl
                    have hSB : target.semanticSlotBytes = 4 := rfl
                    rw [hOffEq, hHB, hSB]; omega
                  exact hWriteU32Pres mem5 off newMod m' hRd5 (by rw [hOffEq, hFreshAddrEq]; omega) hInB hWr
    exact ⟨memFinal, freshWord, addrMap', hExt, hFreshAddrEq, hFreshNeBox,
      hFinalCur, hHeapRelFinal, hFreshObjRel, hPresFrozHdr, hTgtOk⟩
  · -- Case B: Exhausted heap capacity (`wordModulus < mem.heapCursor + 48`)
    intro hNoRoom
    have hNoRoom2 : wordModulus < mem2.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes := by
      rw [hCurEq2]; exact hNoRoom
    have hAllocErr :=
      spec_allocCtor_eq_exhausted_of_no_capacity hHeapRel2 reuseCtorInfo #[objWord]
        reuseCtorInfo_layoutFits reuseCtorInfo_isRef rfl hNoRoom2
    have hAvailLt : wordModulus - mem2.heapCursor < (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes := by
      have h48 := reuseCtorInfo_allocBytes
      omega
    let ev : ExhaustionWitness :=
      { kind := .heapMemory
        operation := "allocateConstructor"
        stepIndex := 43
        requested := (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes
        available := wordModulus - mem2.heapCursor
        exceeded := hAvailLt }
    have hPath43 := reuseTargetAtTime_to_finitePath hPrefix43
    have hCut : ReuseValidCut init #[] world ev :=
      ⟨_, _, _, objWord, [], hPath43, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, hAllocErr⟩
    obtain ⟨genericCut, hClassified⟩ := reuseValidCut_to_generic hCut
    have hNoWrong : ∀ tr,
        FirTalos.GenericTargetMachine.atTime
          (fun n st => FirTalos.GenericTargetMachine.targetStep isReuseAtomic
            (fun store => store.host.trace)
            (fun store w => .terminates store.host.trace store.host.world
              (store.host.mem, word32OfUInt32 w))
            classifyReuseTrap reuseExpectedWasm reuseHostEnv n st) s0 ev.stepIndex ≠
          .inl (.goesWrong tr) := by
      intro tr hWrong
      change reuseTargetAtTime s0 43 = .inl (.goesWrong tr) at hWrong
      rw [hPrefix43] at hWrong
      cases hWrong
    have hGenericRun : ReuseTargetRuns s0
        (classifyReuseTrap ev.stepIndex genericCut.trapStore) := by
      exact reuseGenericCut_is_real genericCut hNoWrong
    rw [hClassified] at hGenericRun
    have hTgtEx : ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
        init (.exhausted #[] world ev) := by
      rw [reuseTargetBehaves_compiled]
      simpa [ev] using hGenericRun
    exact ⟨ev, rfl, rfl, rfl, by simp [ev, hCurEq2], hTgtEx, hCut⟩

end Simulation

/-! ## Section 6: Headline Theorems (`ArtifactRefines` + `NoExhaustionWithinHeadroom`) -/

/-- **Headline Theorem 1 (`control-reuse-preserved-scalar`):**
End-to-end backward behavioral refinement (`Fir.Compiler.ArtifactRefines`) for
the real compiled `updateReuseBox` artifact (`Lcnf.compileEntry` → `Fir.Wasm.lower`
→ `FirTalos.adapt`) connecting `Fir.LeanIR.Spec.Executes` at `arch = .bits32`
to concrete Talos Wasm32 execution across exclusive in-place reuse (`rc = 1`),
shared fresh allocation (`rc > 1`), persistent cells, sticky-frozen cells
(`frozen = true` / `m_rc = 0x80000000`), and evidenced `.heapMemory` exhaustion
with strict `ReuseValidCut`. -/
theorem reuse_artifactRefines (srcOracle : Spec.ExternalOracle .bits32) :
    Fir.Compiler.ArtifactRefines reuseCompiledArtifact
      Eq ReuseResultRel ReuseValidCut
      ReuseLegalInput ReuseRelatedStart
      (ReuseSourceBehaves srcOracle) ReuseTargetBehaves := by
  refine Fir.Compiler.artifactRefines_of_forward_oracle
    reuseCompiledArtifact Eq ReuseResultRel ReuseValidCut
    ReuseLegalInput ReuseRelatedStart (fun _ (_ : Unit) => True)
    ReuseSourceBehaves (fun _ => ReuseTargetBehaves)
    srcOracle () trivial ?_ ?_ ?_ ?_ ?_
  · -- startExists
    intro input ⟨_, _, _, ⟨cell, _, _, _, _, hAt, hLive, _, _, _, _, _, _, _⟩, ⟨mem, addrMap, hHeapRel⟩⟩
    obtain ⟨boxAddr, hMap, hHeap, _⟩ := hHeapRel.liveMapped input.boxLoc cell hAt hLive
    exact ⟨⟨boxAddr, input.newMod, mem, input.rt.world⟩,
      rfl, rfl, addrMap, hHeapRel, .heap input.boxLoc boxAddr hMap hHeap⟩
  · -- sourceTotal
    intro input ⟨_, hTrace, _, _, _⟩
    obtain ⟨sBeh, hExec, _⟩ :=
      Spec.executes_unique reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
        reuseEntryName #[.object (.heap input.boxLoc), .scalar (.uint32 input.newMod)] input.rt hTrace
    exact ⟨sBeh, hExec⟩
  · -- targetTotal
    intro _ init _ _
    obtain ⟨b, hRun⟩ := reuseTargetRuns_total (reuseTargetStart init)
    exact ⟨b, (reuseTargetBehaves_compiled init b).mpr hRun⟩
  · -- targetDet
    intro _ init _ _ _ _ h1 h2
    exact ((reuseTargetBehaves_compiled init _).mp h1).unique
      ((reuseTargetBehaves_compiled init _).mp h2)
  · -- forward simulation across exclusive vs shared/persistent/sticky-frozen paths
    intro input init sBeh
      ⟨_, hTrace, hGlobals, ⟨cell, c, objVal, keepU, keepS, hAt, hLive, hObj, hTag, hObjs, hSh, hUs, hSSz, hReadS0⟩, _⟩
      ⟨hNewMod, hWorld, addrMap, hHeapRel, hBoxRel⟩ hSrc
    rcases input with ⟨boxLoc, newMod, ⟨h, globals, world, trace⟩⟩
    rcases init with ⟨boxWord, tNewMod, mem, tWorld⟩
    dsimp only at hTrace hGlobals hAt hLive hObj hTag hObjs hSh hUs hSSz hReadS0 hNewMod hWorld hHeapRel hBoxRel
    subst hTrace; subst hGlobals; cases hNewMod; cases hWorld
    have hSrcUniq : ∀ s', ReuseSourceBehaves srcOracle ⟨boxLoc, newMod, ⟨h, [], world, #[]⟩⟩ s' → sBeh = s' := by
      intro s' hS'
      obtain ⟨_, _, hUniq⟩ :=
        Spec.executes_unique reuseSpecModule (Spec.stickyRcPolicy .bits32) srcOracle
          reuseEntryName #[.object (.heap boxLoc), .scalar (.uint32 newMod)] ⟨h, [], world, #[]⟩ rfl
      exact (hUniq sBeh hSrc).symm.trans (hUniq s' hS')
    cases hExcl : cell.exclusive with
    | true =>
        obtain ⟨hFinal, _, memFinal, sObs, _, _, _, hHeapRelF, hBoxRelF, hObsF, hS0, hT0⟩ :=
          reuse_exclusive_simulation srcOracle hHeapRel hBoxRel hAt hLive hExcl hObj hTag hObjs hSh hUs hSSz hReadS0 newMod world
        have hsEq := hSrcUniq _ hS0; subst hsEq
        exact ⟨.terminates #[] world (memFinal, boxWord), hT0, TraceRel.refl _, rfl,
          ⟨hFinal, addrMap, .object (.heap boxLoc), hHeapRelF, hBoxRelF, hObsF⟩⟩
    | false =>
        obtain ⟨hFinal, sObs, _, _, hObsF, hS1, hOkBranch, hExBranch⟩ :=
          reuse_shared_simulation srcOracle hHeapRel hBoxRel hAt hLive hExcl hObj hTag hObjs hSh hUs hSSz hReadS0 newMod world
        have hsEq := hSrcUniq _ hS1; subst hsEq
        by_cases hRoom : mem.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus
        · obtain ⟨memFinal, freshWord, addrMapFinal, _, _, _, _, hHeapRelF, hFreshRel, _, hT1⟩ := hOkBranch hRoom
          exact ⟨.terminates #[] world (memFinal, freshWord), hT1, TraceRel.refl _, rfl,
            ⟨hFinal, addrMapFinal, .object (.heap h.size), hHeapRelF, hFreshRel, hObsF⟩⟩
        · have hNoRoom : wordModulus < mem.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes := by
            omega
          obtain ⟨ev, _, _, _, _, hTEx, hCut⟩ := hExBranch hNoRoom
          exact ⟨.exhausted #[] world ev, hTEx, hCut, (TraceRel.refl _).toPrefix, fun _ => rfl⟩

/-- **Headline Theorem 2 (`NoExhaustionWithinHeadroom`):**
Whenever `ReuseFitsHeadroom` holds (0 extra bytes required on the exclusive
in-place reuse path; 48 bytes required on the shared/persistent/sticky-frozen
path), the compiled Wasm32 artifact CANNOT terminate in `.exhausted`. -/
theorem reuse_noExhaustionWithinHeadroom :
    Fir.Compiler.NoExhaustionWithinHeadroom reuseCompiledArtifact
      ReuseLegalInput ReuseRelatedStart ReuseFitsHeadroom ReuseTargetBehaves := by
  intro input init
    ⟨_, hTrace, hGlobals, ⟨cell, c, objVal, keepU, keepS, hAt, hLive, hObj, hTag, hObjs, hSh, hUs, hSSz, hReadS0⟩, _⟩
    ⟨hNewMod, hWorld, addrMap, hHeapRel, hBoxRel⟩ hFits tTrace tWorld tEv hEx
  rcases input with ⟨boxLoc, newMod, ⟨h, globals, world, trace⟩⟩
  rcases init with ⟨boxWord, tNewMod, mem, tWorld⟩
  dsimp only at hTrace hGlobals hAt hLive hObj hTag hObjs hSh hUs hSSz hReadS0 hNewMod hWorld hHeapRel hBoxRel hFits
  subst hTrace; subst hGlobals; cases hNewMod; cases hWorld
  let dummyOracle : Spec.ExternalOracle .bits32 := fun _ _ _ => .refuse "unused"
  cases hExcl : cell.exclusive with
  | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hT0⟩ :=
        reuse_exclusive_simulation dummyOracle hHeapRel hBoxRel hAt hLive hExcl hObj hTag hObjs hSh hUs hSSz hReadS0 newMod world
      cases ((reuseTargetBehaves_compiled ..).mp hEx).unique ((reuseTargetBehaves_compiled ..).mp hT0)
  | false =>
      have hRoom : mem.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus := by
        rcases hFits with ⟨cell', hAt', hExcl'⟩ | hR
        · rw [hAt] at hAt'; cases hAt'; rw [hExcl] at hExcl'; cases hExcl'
        · exact hR
      obtain ⟨_, _, _, _, _, _, hOkBranch, _⟩ :=
        reuse_shared_simulation dummyOracle hHeapRel hBoxRel hAt hLive hExcl hObj hTag hObjs hSh hUs hSSz hReadS0 newMod world
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hT1⟩ := hOkBranch hRoom
      cases ((reuseTargetBehaves_compiled ..).mp hEx).unique ((reuseTargetBehaves_compiled ..).mp hT1)

/-! ## Section 7: Concrete Non-Vacuous Witnesses (All 5 Required Scenarios) -/

section ConcreteWitnesses

private def dummySrcOracle : Spec.ExternalOracle .bits32 :=
  fun _ _ _ => .refuse "no externals in updateReuseBox"

private theorem bound42 : 42 ≤ WordSize.bits32.maxTaggedPayload := by decide

/-- Concrete initial `ReuseBox` constructor (`obj = 42`, `keepU = 77`, `keepS = 100`, `modS = 200`). -/
def witnessInitCtor : Spec.Constructor .bits32 :=
  ⟨0, #[.object (.tagged 42 bound42)], #[some (BitVec.ofNat 32 77)],
    #[some 100, some 0, some 0, some 0, some 200, some 0, some 0, some 0]⟩

/-- Concrete updated `ReuseBox` constructor (`obj = 42`, `keepU = 77`, `keepS = 100`, `modS = 999`). -/
def witnessUpdatedCtor : Spec.Constructor .bits32 :=
  ⟨0, #[.object (.tagged 42 bound42)], #[some (BitVec.ofNat 32 77)],
    #[some 100, some 0, some 0, some 0, some 231, some 3, some 0, some 0]⟩

private theorem witnessInitCtor_read0 :
    witnessInitCtor.read 2 0 .uint32 = .ok (.uint32 100) := by cbv

private theorem witnessInitCtor_read4 :
    witnessInitCtor.read 2 4 .uint32 = .ok (.uint32 200) := by cbv

private theorem witnessUpdatedCtor_read0 :
    witnessUpdatedCtor.read 2 0 .uint32 = .ok (.uint32 100) := by cbv

private theorem witnessUpdatedCtor_read4 :
    witnessUpdatedCtor.read 2 4 .uint32 = .ok (.uint32 999) := by cbv

private theorem witnessInitCtor_write4 :
    witnessInitCtor.write 2 4 (.uint32 999) = .ok witnessUpdatedCtor := by cbv

/-- Construct a fully initialized `ReuseBox` (`rc = 1`, `witnessInitCtor`) starting
from any empty-heap `SpecHeapRel #[] mem0 AddrMap.empty` with at least 48 bytes
of headroom! -/
private theorem mkInitReuseBox
    {mem0 : MemoryState} (hRel0 : SpecHeapRel #[] mem0 AddrMap.empty)
    (hRoom0 : mem0.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus) :
    ∃ (memInit : MemoryState) (boxAddr : Word32) (addrMapInit : AddrMap),
      memInit.heapCursor = mem0.heapCursor + 48 ∧
      SpecHeapRel #[{ object := .ctor witnessInitCtor }] memInit addrMapInit ∧
      SpecObjectRel addrMapInit boxAddr (.object (.heap 0)) := by
  let objW := Word32.encodeImmediate 42 bound42
  let objV : Spec.Value .bits32 := .object (.tagged 42 bound42)
  obtain ⟨mem1, boxAddr, hAlloc⟩ :=
    spec_allocCtor_eq_ok_of_capacity hRel0 reuseCtorInfo #[objW]
      reuseCtorInfo_layoutFits reuseCtorInfo_isRef rfl hRoom0
  have hFieldRel : ∀ (i : Nat) (v : Spec.Value .bits32), (#[objV] : Array (Spec.Value .bits32))[i]? = some v →
      ∃ w, (#[objW] : Array Word32)[i]? = some w ∧ SpecObjectRel AddrMap.empty w v := by
    intro i v hv
    have hi : i < 1 := (Array.getElem?_eq_some_iff.mp hv).1
    have hi0 : i = 0 := by omega
    subst hi0; simp at hv; subst hv
    exact ⟨objW, rfl, .tagged 42 bound42⟩
  have hAllocRef := spec_allocCtor_refines hRel0 reuseCtorInfo #[objW] #[objV]
    reuseCtorInfo_layoutFits rfl rfl hFieldRel hAlloc
  simp only [reuseCtorInfo_isRef, ↓reduceIte, Spec.alloc] at hAllocRef
  obtain ⟨_, hRel1, hBoxValRel⟩ := hAllocRef
  let addrMap1 := AddrMap.empty.extend 0 boxAddr
  have hRel1' : SpecHeapRel #[{ object := .ctor ⟨0, #[objV], Array.replicate 1 none, Array.replicate 8 none⟩ }] mem1 addrMap1 := hRel1
  have hBoxValRel' : SpecValueRel addrMap1 (.word32 boxAddr) (.object (.heap 0)) := hBoxValRel
  have hBoxObjRel : SpecObjectRel addrMap1 boxAddr (.object (.heap 0)) :=
    hBoxValRel'.toObjectRel (fun _ hEq => by cases hEq)
  have hCur1 : mem1.heapCursor = mem0.heapCursor + 48 := by
    have hBounds := layoutFits_bits32_ref_bounds reuseCtorInfo_layoutFits reuseCtorInfo_isRef
    obtain ⟨mid, hObjAlloc, _, hCurEqMid⟩ :=
      allocateConstructor_nonempty_decompose mem0 mem1 reuseCtorInfo #[objW] boxAddr
        rfl hBounds.1 hBounds.2.1 hBounds.2.2.1 hBounds.2.2.2.1 hBounds.2.2.2.2 hAlloc
    have hAddr0 := hRel0.frontier.allocateObject_address hObjAlloc
    have hExtMid := MemoryState.allocateObject_extent hObjAlloc
    have hAlloc48 : align8 (headerBytes + ((ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes - headerBytes)) = 48 := by
      decide
    rw [hCurEqMid, hExtMid, hAlloc48, hAddr0]
  let c0 : Spec.Constructor .bits32 := ⟨0, #[objV], Array.replicate 1 none, Array.replicate 8 none⟩
  let h1 : Spec.Heap .bits32 := #[{ object := .ctor c0 }]
  let c1 : Spec.Constructor .bits32 := { c0 with usizeFields := #[some (BitVec.ofNat 32 77)] }
  let h2 : Spec.Heap .bits32 := #[{ object := .ctor c1 }]
  have hModU : Spec.modifyCtor h1 (.object (.heap 0)) (fun cf => do
      let idx ← cf.usizeIndex 1
      return { cf with usizeFields := cf.usizeFields.setIfInBounds idx (some (BitVec.ofNat 32 77)) }) = .ok h2 := by
    cbv
  obtain ⟨mem2, _, hCur2, hRel2⟩ := spec_uset_refines hRel1' hBoxValRel' (BitVec.ofNat 32 77) hModU
  let c2 : Spec.Constructor .bits32 :=
    { c1 with scalarBytes := #[some 100, some 0, some 0, some 0, none, none, none, none] }
  let h3 : Spec.Heap .bits32 := #[{ object := .ctor c2 }]
  have hModS0 : Spec.modifyCtor h2 (.object (.heap 0)) (·.write 2 0 (.uint32 100)) = .ok h3 := by
    cbv
  obtain ⟨mem3, _, hCur3, hRel3⟩ := spec_sset_refines hRel2 hBoxValRel' (SpecValueRel.uint32 100) hModS0
  let h4 : Spec.Heap .bits32 := #[{ object := .ctor witnessInitCtor }]
  have hModS4 : Spec.modifyCtor h3 (.object (.heap 0)) (·.write 2 4 (.uint32 200)) = .ok h4 := by
    cbv
  obtain ⟨mem4, _, hCur4, hRel4⟩ := spec_sset_refines hRel3 hBoxValRel' (SpecValueRel.uint32 200) hModS4
  exact ⟨mem4, boxAddr, addrMap1, by rw [hCur4, hCur3, hCur2, hCur1], hRel4, hBoxObjRel⟩

/-- Empty-heap near-ceiling `MemoryState` (`heapCursor = wordModulus - 64`,
64 bytes free: allocating one 48-byte `ReuseBox` leaves exact 16 bytes free `< 48`). -/
def nearCeiling64MemoryState : MemoryState :=
  { memory := Array.replicate (wordModulus - 64) 0
    heapCursor := wordModulus - 64 }

theorem nearCeiling64MemoryState_specHeapRel :
    SpecHeapRel #[] nearCeiling64MemoryState AddrMap.empty := by
  refine {
    frontier := {
      cursorAligned := by decide
      cursorInBounds := by simp [nearCeiling64MemoryState, Array.size_replicate]
      unusedZero := fun addr hLo hHi => by
        simp [nearCeiling64MemoryState, Array.size_replicate] at hLo hHi
        omega }
    cursorPos := by decide
    domainBound := fun _ _ h => by simp [AddrMap.empty] at h
    liveMapped := fun _ _ h => by simp at h
    disjoint := fun _ _ _ _ _ _ _ _ _ h => by simp at h }

/-- Helper: read back all 4 concrete fields of a related `ReuseBox` constructor. -/
private theorem readback_reuseBox_fields
    {h : Spec.Heap .bits32} {mem : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h mem addrMap)
    {loc : Spec.Location} {addr : Word32}
    (hObjRel : SpecObjectRel addrMap addr (.object (.heap loc)))
    {cell : Spec.HeapCell .bits32} {c : Spec.Constructor .bits32}
    (hAt : h[loc]? = some cell) (hLive : cell.live = true) (hObj : cell.object = .ctor c)
    (hObjs : c.objectFields = #[.object (.tagged 42 bound42)])
    (hUs : c.usizeFields = #[some (BitVec.ofNat 32 77)])
    (hR0 : c.read 2 0 .uint32 = .ok (.uint32 100))
    (hR4 : c.read 2 4 .uint32 = .ok (.uint32 999)) :
    readObjectField mem addr 0 = .ok (Word32.encodeImmediate 42 bound42) ∧
    readUSizeSlot mem addr 1 = .ok 77 ∧
    readScalarUInt32Field mem addr 2 0 = .ok 100 ∧
    readScalarUInt32Field mem addr 2 4 = .ok 999 := by
  have hCtor : Spec.ctorAt h (.object (.heap loc)) = .ok c :=
    spec_ctorAt_iff.mpr ⟨loc, cell, rfl, hAt, hLive, hObj⟩
  have hObj0 : c.objectFields[0]? = some (.object (.tagged 42 bound42)) := by simp [hObjs]
  obtain ⟨objW, hO, hORel, _⟩ :=
    spec_oproj_refines hRel hObjRel.toValueRel hCtor hObj0
  cases hORel
  have hUIdx : c.usizeIndex 1 = .ok 0 := by
    unfold Spec.Constructor.usizeIndex Spec.ensure; simp [hObjs, hUs, Functor.map, Except.map]; rfl
  have hUAt0 : c.usizeFields[0]? = some (some (BitVec.ofNat 32 77)) := by simp [hUs]
  obtain ⟨hU, _⟩ :=
    spec_uproj_refines hRel hObjRel.toValueRel hCtor hUIdx hUAt0
  obtain ⟨cv0, hS0, hCv0⟩ := spec_sproj_refines hRel hObjRel.toValueRel hCtor hR0
  obtain ⟨cv4, hS4, hCv4⟩ := spec_sproj_refines hRel hObjRel.toValueRel hCtor hR4
  exact ⟨hO, hU, readScalarUInt32Field_of_readScalarField hS0 hCv0,
    readScalarUInt32Field_of_readScalarField hS4 hCv4⟩

/-- **Witness 1 (Exclusive In-Place Reuse — `rc = 1`, zero allocation):**
On an exclusive `ReuseBox` (`rc = 1`, `obj = 42`, `keepU = 77`, `keepS = 100`,
`modS = 200`) with `newMod = 999`:
- Returns the updated record at the EXACT SAME address `boxAddr` with
  `memFinal.heapCursor = init.mem.heapCursor` (zero bytes allocated!).
- Preserves unchanged `obj = 42`, `keepU = 77`, `keepS = 100` automatically
  (zero `oset`, zero `uset`, zero `sset[2, 0]`) while updating `modS = 999`.
- Refines the source `.terminates` through `reuse_artifactRefines`. -/
theorem reuse_witness_exclusive_inplace :
    ∃ (input : ReuseSourceInput) (init : ReuseTargetInit) (memFinal : MemoryState) (sObs : Spec.ObservableValue .bits32),
      ReuseLegalInput reuseCompiledArtifact.abi input ∧
      ReuseRelatedStart reuseCompiledArtifact input init ∧
      memFinal.heapCursor = init.mem.heapCursor ∧
      readObjectField memFinal init.boxWord 0 = .ok (Word32.encodeImmediate 42 bound42) ∧
      readUSizeSlot memFinal init.boxWord 1 = .ok 77 ∧
      readScalarUInt32Field memFinal init.boxWord 2 0 = .ok 100 ∧
      readScalarUInt32Field memFinal init.boxWord 2 4 = .ok 999 ∧
      ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
        init (.terminates #[] 0 (memFinal, init.boxWord)) ∧
      ReuseSourceBehaves dummySrcOracle input (.terminates #[] 0 sObs) ∧
      Behavior.Refines (X₂ := Empty) Eq ReuseResultRel (ReuseValidCut init)
        (.terminates #[] 0 (memFinal, init.boxWord))
        (.terminates #[] 0 sObs) := by
  have hRoom0 : MemoryState.initial.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus := by
    rw [reuseCtorInfo_allocBytes]; decide
  obtain ⟨memInit, boxAddr, addrMapInit, _, hRelInit, hBoxRel⟩ :=
    mkInitReuseBox SpecHeapRel.initial hRoom0
  let hInit : Spec.Heap .bits32 := #[{ object := .ctor witnessInitCtor }]
  let input : ReuseSourceInput := ⟨0, 999, { heap := hInit, globals := [], world := 0, trace := #[] }⟩
  let init : ReuseTargetInit := ⟨boxAddr, 999, memInit, 0⟩
  have hLegal : ReuseLegalInput reuseCompiledArtifact.abi input :=
    ⟨rfl, rfl, rfl, ⟨_, witnessInitCtor, .object (.tagged 42 bound42), BitVec.ofNat 32 77, 100,
      rfl, rfl, rfl, rfl, rfl, trivial, rfl, rfl, witnessInitCtor_read0⟩, ⟨memInit, addrMapInit, hRelInit⟩⟩
  have hRelStart : ReuseRelatedStart reuseCompiledArtifact input init :=
    ⟨rfl, rfl, addrMapInit, hRelInit, hBoxRel⟩
  obtain ⟨hFinal, cFinal, memFinal, sObs, hW4, hHFinal, hCurEq, hRelFinal, hBoxRelF, _, hSrc, hTgt⟩ :=
    reuse_exclusive_simulation dummySrcOracle hRelInit hBoxRel rfl rfl rfl rfl rfl rfl trivial rfl rfl witnessInitCtor_read0 999 0
  rw [witnessInitCtor_write4] at hW4; cases hW4
  have hAtF : hFinal[0]? = some { object := .ctor witnessUpdatedCtor } := by
    rw [hHFinal]; rfl
  obtain ⟨hO, hU, hS0, hS4⟩ :=
    readback_reuseBox_fields hRelFinal hBoxRelF hAtF rfl rfl rfl rfl witnessUpdatedCtor_read0 witnessUpdatedCtor_read4
  have hRef := reuse_artifactRefines dummySrcOracle
  obtain ⟨sBeh, hSrc', hBehRef⟩ := hRef.allRelatedRefine input init hLegal hRelStart _ hTgt
  obtain ⟨_, _, hUniq⟩ := Spec.executes_unique reuseSpecModule (Spec.stickyRcPolicy .bits32) dummySrcOracle
    reuseEntryName #[.object (.heap 0), .scalar (.uint32 999)] input.rt rfl
  have hEq : sBeh = .terminates #[] 0 sObs := (hUniq sBeh hSrc').symm.trans (hUniq _ hSrc)
  subst hEq
  exact ⟨input, init, memFinal, sObs, hLegal, hRelStart, hCurEq, hO, hU, hS0, hS4, hTgt, hSrc', hBehRef⟩

/-- **Witness 2 (Shared Fresh Allocation — `rc = 2 → 1`):**
On a shared `ReuseBox` (`rc = 2`, `obj = 42`, `keepU = 77`, `keepS = 100`,
`modS = 200`) with `newMod = 999`:
- Allocates a fresh 48-byte record at `freshAddr ≠ init.boxWord`
  (`memFinal.heapCursor = init.mem.heapCursor + 48`).
- Decrements the shared original's concrete header `refCount` cleanly `2 → 1`
  (leaving its original `modS = 200` intact!).
- Copies all preserved fields (`obj = 42`, `keepU = 77`, `keepS = 100`) and
  writes `modS = 999` into the fresh record.
- Refines through `reuse_artifactRefines`. -/
theorem reuse_witness_shared_alloc :
    ∃ (input : ReuseSourceInput) (init : ReuseTargetInit) (memFinal : MemoryState)
      (freshAddr : Word32) (origHdr : Header) (sObs : Spec.ObservableValue .bits32),
      ReuseLegalInput reuseCompiledArtifact.abi input ∧
      ReuseRelatedStart reuseCompiledArtifact input init ∧
      freshAddr ≠ init.boxWord ∧
      memFinal.heapCursor = init.mem.heapCursor + 48 ∧
      memFinal.readLiveHeader init.boxWord = .ok origHdr ∧
      origHdr.refCount = 1 ∧
      origHdr.isFrozen = false ∧
      readScalarUInt32Field memFinal init.boxWord 2 4 = .ok 200 ∧
      readObjectField memFinal freshAddr 0 = .ok (Word32.encodeImmediate 42 bound42) ∧
      readUSizeSlot memFinal freshAddr 1 = .ok 77 ∧
      readScalarUInt32Field memFinal freshAddr 2 0 = .ok 100 ∧
      readScalarUInt32Field memFinal freshAddr 2 4 = .ok 999 ∧
      ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
        init (.terminates #[] 0 (memFinal, freshAddr)) ∧
      ReuseSourceBehaves dummySrcOracle input (.terminates #[] 0 sObs) ∧
      Behavior.Refines (X₂ := Empty) Eq ReuseResultRel (ReuseValidCut init)
        (.terminates #[] 0 (memFinal, freshAddr))
        (.terminates #[] 0 sObs) := by
  have hRoom0 : MemoryState.initial.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus := by
    rw [reuseCtorInfo_allocBytes]; decide
  obtain ⟨mem1, boxAddr, addrMapInit, hCur1, hRel1, hBoxRel⟩ :=
    mkInitReuseBox SpecHeapRel.initial hRoom0
  let hRc2 : Spec.Heap .bits32 :=
    #[{ object := .ctor witnessInitCtor, rc := 2, live := true, persistent := false, frozen := false }]
  have hRetain1 : Spec.retains #[{ object := .ctor witnessInitCtor }] (.object (.heap 0)) 1 true = .ok hRc2 := by
    rfl
  obtain ⟨mem2, _, hCur2, hRel2⟩ := spec_inc_refines hRel1 hBoxRel hRetain1
  let input : ReuseSourceInput := ⟨0, 999, { heap := hRc2, globals := [], world := 0, trace := #[] }⟩
  let init : ReuseTargetInit := ⟨boxAddr, 999, mem2, 0⟩
  have hLegal : ReuseLegalInput reuseCompiledArtifact.abi input :=
    ⟨rfl, rfl, rfl, ⟨_, witnessInitCtor, .object (.tagged 42 bound42), BitVec.ofNat 32 77, 100,
      rfl, rfl, rfl, rfl, rfl, trivial, rfl, rfl, witnessInitCtor_read0⟩, ⟨mem2, addrMapInit, hRel2⟩⟩
  have hRelStart : ReuseRelatedStart reuseCompiledArtifact input init :=
    ⟨rfl, rfl, addrMapInit, hRel2, hBoxRel⟩
  obtain ⟨hFinal, sObs, hBoxAtF, ⟨cFinal, hFreshAtF, _, hFObjs, hFUs, hFR0, hFR4⟩, _, hSrc, hOkBranch, _⟩ :=
    reuse_shared_simulation dummySrcOracle hRel2 hBoxRel rfl rfl rfl rfl rfl rfl trivial rfl rfl witnessInitCtor_read0 999 0
  have hRoom2 : mem2.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus := by
    rw [hCur2, hCur1, reuseCtorInfo_allocBytes]; decide
  obtain ⟨memFinal, freshAddr, addrMapF, hExt, _, hNe, hFinalCur, hRelF, hFreshRel, _, hTgt⟩ :=
    hOkBranch hRoom2
  -- Original box header decremented `2 → 1` and original `modS = 200` intact!
  have hBoxMapF : addrMapF 0 = some boxAddr := by
    cases hBoxRel with | heap _ _ hm _ => exact hExt 0 boxAddr hm
  have hBoxObjRelF : SpecObjectRel addrMapF boxAddr (.object (.heap 0)) := hBoxRel.mono hExt
  have hBoxAtF' : hFinal[0]? = some { object := .ctor witnessInitCtor, rc := 1, live := true, persistent := false, frozen := false } := by
    simpa [hRc2] using hBoxAtF
  obtain ⟨cOrig, hEqOrig, hOrigCellRel⟩ := hRelF.liveCtor hBoxAtF' rfl hBoxMapF
  cases hEqOrig
  obtain ⟨origHdr, hOrigHdrRead, _, _, _, _, _, _, _, hOrigRcRel⟩ := hOrigCellRel.header
  have hOrigFroz : origHdr.isFrozen = false := hOrigRcRel.2.1
  have hOrigRc1 : origHdr.refCount = 1 := by
    rcases hOrigRcRel.2.2 with ⟨hP, _, _⟩ | ⟨_, hF⟩ | ⟨_, _, _, _, hEq⟩
    · cases hP
    · cases hF
    · exact UInt32.toNat_inj.mp hEq
  have hOrigCtorF : Spec.ctorAt hFinal (.object (.heap 0)) = .ok witnessInitCtor :=
    spec_ctorAt_iff.mpr ⟨0, _, rfl, hBoxAtF', rfl, rfl⟩
  obtain ⟨cvOrig4, hOrigS4, hCvOrig4⟩ :=
    spec_sproj_refines hRelF hBoxObjRelF.toValueRel hOrigCtorF witnessInitCtor_read4
  have hOrigMod200 : readScalarUInt32Field memFinal boxAddr 2 4 = .ok 200 :=
    readScalarUInt32Field_of_readScalarField hOrigS4 hCvOrig4
  -- Fresh box fields!
  obtain ⟨hFO, hFU, hFS0, hFS4⟩ :=
    readback_reuseBox_fields hRelF hFreshRel hFreshAtF rfl rfl hFObjs hFUs hFR0 hFR4
  have hRef := reuse_artifactRefines dummySrcOracle
  obtain ⟨sBeh, hSrc', hBehRef⟩ := hRef.allRelatedRefine input init hLegal hRelStart _ hTgt
  obtain ⟨_, _, hUniq⟩ := Spec.executes_unique reuseSpecModule (Spec.stickyRcPolicy .bits32) dummySrcOracle
    reuseEntryName #[.object (.heap 0), .scalar (.uint32 999)] input.rt rfl
  have hEq : sBeh = .terminates #[] 0 sObs := (hUniq sBeh hSrc').symm.trans (hUniq _ hSrc)
  subst hEq
  exact ⟨input, init, memFinal, freshAddr, origHdr, sObs, hLegal, hRelStart, hNe,
    by simpa [reuseCtorInfo_allocBytes] using hFinalCur,
    hOrigHdrRead, hOrigRc1, hOrigFroz, hOrigMod200, hFO, hFU, hFS0, hFS4, hTgt, hSrc', hBehRef⟩

/-- **Witness 3 (Sticky-Frozen Shared Path — `frozen = true` / `m_rc = 0x80000000`):**
Constructs a genuine sticky-frozen `ReuseBox` via bulk `incrementReference`
saturation past `2^31 - 1` (`m_rc = 0x80000000`, `frozen = true`):
- `isShared` returns `1` (treats sticky-frozen as shared!).
- Allocates a fresh 48-byte `ReuseBox` (`freshAddr ≠ init.boxWord`) with
  preserved `obj = 42`, `keepU = 77`, `keepS = 100`, and updated `modS = 999`.
- Leaves the sticky-frozen original completely untouched at
  `origHdr.refCount = 0x80000000` (`origHdr.isFrozen = true`, `modS = 200`)!
- Refines through `reuse_artifactRefines`. -/
theorem reuse_witness_frozen_shared :
    ∃ (input : ReuseSourceInput) (init : ReuseTargetInit) (memFinal : MemoryState)
      (freshAddr : Word32) (origHdr : Header) (sObs : Spec.ObservableValue .bits32),
      ReuseLegalInput reuseCompiledArtifact.abi input ∧
      ReuseRelatedStart reuseCompiledArtifact input init ∧
      freshAddr ≠ init.boxWord ∧
      memFinal.heapCursor = init.mem.heapCursor + 48 ∧
      memFinal.readLiveHeader init.boxWord = .ok origHdr ∧
      origHdr.isFrozen = true ∧
      origHdr.refCount = (0x80000000 : UInt32) ∧
      readScalarUInt32Field memFinal init.boxWord 2 4 = .ok 200 ∧
      readObjectField memFinal freshAddr 0 = .ok (Word32.encodeImmediate 42 bound42) ∧
      readUSizeSlot memFinal freshAddr 1 = .ok 77 ∧
      readScalarUInt32Field memFinal freshAddr 2 0 = .ok 100 ∧
      readScalarUInt32Field memFinal freshAddr 2 4 = .ok 999 ∧
      ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
        init (.terminates #[] 0 (memFinal, freshAddr)) ∧
      ReuseSourceBehaves dummySrcOracle input (.terminates #[] 0 sObs) ∧
      Behavior.Refines (X₂ := Empty) Eq ReuseResultRel (ReuseValidCut init)
        (.terminates #[] 0 (memFinal, freshAddr))
        (.terminates #[] 0 sObs) := by
  have hRoom0 : MemoryState.initial.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus := by
    rw [reuseCtorInfo_allocBytes]; decide
  obtain ⟨mem1, boxAddr, addrMapInit, hCur1, hRel1, hBoxRel⟩ :=
    mkInitReuseBox SpecHeapRel.initial hRoom0
  -- Saturate `rc = 1` past `2^31 - 1` into sticky-frozen (`frozen = true`, `m_rc = 0x80000000`)!
  let hFroz : Spec.Heap .bits32 :=
    #[{ object := .ctor witnessInitCtor, rc := 2147483648, live := true, persistent := false, frozen := true }]
  have hRetainFreeze : Spec.retains #[{ object := .ctor witnessInitCtor }] (.object (.heap 0))
      stickyRefCountThreshold true = .ok hFroz := by
    cbv
  obtain ⟨memFroz, hIncFroz, hCurFroz, hRelFroz⟩ := spec_inc_refines hRel1 hBoxRel hRetainFreeze
  -- Verify `memFroz` literally has `hdr.refCount = 0x80000000`!
  have hFrozHdr0 : ∃ hdr0, memFroz.readLiveHeader boxAddr = .ok hdr0 ∧ hdr0.refCount = (0x80000000 : UInt32) := by
    have hMap0 : addrMapInit 0 = some boxAddr := by cases hBoxRel with | heap _ _ hm _ => exact hm
    obtain ⟨_, _, hCellRel1⟩ := hRel1.liveCtor (h := #[{ object := .ctor witnessInitCtor }]) rfl rfl hMap0
    obtain ⟨hdr1, hRd1, hKind1, _, _, _, _, _, _, hRc1⟩ := hCellRel1.header
    have hPers1 : hdr1.persistent = false := hRc1.1
    have hNotFroz1 : hdr1.isFrozen = false := hRc1.2.1
    have hNotProm1 : hdr1.isPromotedTag = false := header_not_promotedTag_of_constructor hKind1
    have hRc1Eq : hdr1.refCount.toNat = 1 := by
      rcases hRc1.2.2 with ⟨hP, _, _⟩ | ⟨_, hF⟩ | ⟨_, _, _, _, hEq⟩
      · cases hP
      · cases hF
      · exact hEq
    have hHeap0 : boxAddr.classify = .heap := by cases hBoxRel with | heap _ _ _ hh => exact hh
    unfold incrementReference at hIncFroz
    simp only [hHeap0, Bind.bind, Except.bind, liftMemory, hRd1, hPers1, hNotFroz1, hNotProm1,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hIncFroz
    have hOver : ¬ (hdr1.refCount.toNat + stickyRefCountThreshold ≤ stickyRefCountThreshold) := by
      rw [hRc1Eq]; omega
    simp only [hOver, ↓reduceIte] at hIncFroz
    unfold writeLiveHeader at hIncFroz
    simp only [Bind.bind, Except.bind, liftMemory] at hIncFroz
    have hNewHdrEq : { hdr1 with persistent := false, refCount := frozenRefCount } =
        { hdr1 with refCount := frozenRefCount } := by
      cases hdr1; simp_all
    rw [hNewHdrEq] at hIncFroz
    cases hWr : ({ hdr1 with refCount := frozenRefCount } : Header).write mem1.memory boxAddr with
    | error e => rw [hWr] at hIncFroz; cases hIncFroz
    | ok m' =>
        rw [hWr] at hIncFroz
        simp only [pure, Except.pure, Except.ok.injEq] at hIncFroz
        subst hIncFroz
        have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts mem1 boxAddr hdr1 hRd1
        have hInB : boxAddr.value + headerBytes ≤ mem1.memory.size := by omega
        have hRdBack := Header.read_of_write_eq_ok mem1.memory m' boxAddr { hdr1 with refCount := frozenRefCount } hInB hWr
        have hSzEq := Header.write_preserves_size mem1.memory m' boxAddr { hdr1 with refCount := frozenRefCount } hInB hWr
        have hLiveNew : ({ mem1 with memory := m' } : MemoryState).readLiveHeader boxAddr =
            .ok { hdr1 with refCount := frozenRefCount } := by
          unfold MemoryState.readLiveHeader
          simp [hHeap0, hRdBack, Bind.bind, Except.bind,
            hFacts.2.2.1, hFacts.2.2.2.1, hFacts.2.2.2.2.1, hSzEq, hFacts.2.2.2.2.2]
          rfl
        exact ⟨{ hdr1 with refCount := frozenRefCount }, hLiveNew, by show frozenRefCount = (0x80000000 : UInt32); decide⟩
  obtain ⟨hdr0, hHdr0Read, hHdr0Eq⟩ := hFrozHdr0
  let input : ReuseSourceInput := ⟨0, 999, { heap := hFroz, globals := [], world := 0, trace := #[] }⟩
  let init : ReuseTargetInit := ⟨boxAddr, 999, memFroz, 0⟩
  have hLegal : ReuseLegalInput reuseCompiledArtifact.abi input :=
    ⟨rfl, rfl, rfl, ⟨_, witnessInitCtor, .object (.tagged 42 bound42), BitVec.ofNat 32 77, 100,
      rfl, rfl, rfl, rfl, rfl, trivial, rfl, rfl, witnessInitCtor_read0⟩, ⟨memFroz, addrMapInit, hRelFroz⟩⟩
  have hRelStart : ReuseRelatedStart reuseCompiledArtifact input init :=
    ⟨rfl, rfl, addrMapInit, hRelFroz, hBoxRel⟩
  obtain ⟨hFinal, sObs, hBoxAtF, ⟨cFinal, hFreshAtF, _, hFObjs, hFUs, hFR0, hFR4⟩, _, hSrc, hOkBranch, _⟩ :=
    reuse_shared_simulation dummySrcOracle hRelFroz hBoxRel rfl rfl rfl rfl rfl rfl trivial rfl rfl witnessInitCtor_read0 999 0
  have hRoomFroz : memFroz.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus := by
    rw [hCurFroz, hCur1, reuseCtorInfo_allocBytes]; decide
  obtain ⟨memFinal, freshAddr, addrMapF, hExt, _, hNe, hFinalCur, hRelF, hFreshRel, hPresFrozHdr, hTgt⟩ :=
    hOkBranch hRoomFroz
  have hHdr0IsFroz : hdr0.isFrozen = true := by
    rw [Header.isFrozen_iff, hHdr0Eq]; decide
  have hOrigHdrFinal : memFinal.readLiveHeader boxAddr = .ok hdr0 :=
    hPresFrozHdr hdr0 hHdr0Read (.inr hHdr0IsFroz) ⟨42, bound42, rfl⟩
  have hBoxObjRelF : SpecObjectRel addrMapF boxAddr (.object (.heap 0)) := hBoxRel.mono hExt
  have hBoxAtF' : hFinal[0]? = some { object := .ctor witnessInitCtor, rc := 2147483648, live := true, persistent := false, frozen := true } := by
    simpa [hFroz] using hBoxAtF
  have hOrigCtorF : Spec.ctorAt hFinal (.object (.heap 0)) = .ok witnessInitCtor :=
    spec_ctorAt_iff.mpr ⟨0, _, rfl, hBoxAtF', rfl, rfl⟩
  obtain ⟨cvOrig4, hOrigS4, hCvOrig4⟩ :=
    spec_sproj_refines hRelF hBoxObjRelF.toValueRel hOrigCtorF witnessInitCtor_read4
  have hOrigMod200 : readScalarUInt32Field memFinal boxAddr 2 4 = .ok 200 :=
    readScalarUInt32Field_of_readScalarField hOrigS4 hCvOrig4
  obtain ⟨hFO, hFU, hFS0, hFS4⟩ :=
    readback_reuseBox_fields hRelF hFreshRel hFreshAtF rfl rfl hFObjs hFUs hFR0 hFR4
  have hRef := reuse_artifactRefines dummySrcOracle
  obtain ⟨sBeh, hSrc', hBehRef⟩ := hRef.allRelatedRefine input init hLegal hRelStart _ hTgt
  obtain ⟨_, _, hUniq⟩ := Spec.executes_unique reuseSpecModule (Spec.stickyRcPolicy .bits32) dummySrcOracle
    reuseEntryName #[.object (.heap 0), .scalar (.uint32 999)] input.rt rfl
  have hEq : sBeh = .terminates #[] 0 sObs := (hUniq sBeh hSrc').symm.trans (hUniq _ hSrc)
  subst hEq
  exact ⟨input, init, memFinal, freshAddr, hdr0, sObs, hLegal, hRelStart, hNe,
    by simpa [reuseCtorInfo_allocBytes] using hFinalCur,
    hOrigHdrFinal, hHdr0IsFroz, hHdr0Eq, hOrigMod200, hFO, hFU, hFS0, hFS4, hTgt, hSrc', hBehRef⟩

/-- **Witness 4 (Shared-Path Heap Exhaustion — `rc = 2` near ceiling with strict `ReuseValidCut`):**
On a shared `ReuseBox` (`rc = 2`) allocated near the 32-bit address ceiling
(`heapCursor = wordModulus - 16`, leaving only 16 bytes free vs 48 bytes
required by `ReuseBox.mk`):
- Source terminates normally with the updated `ReuseBox`.
- Compiled Talos Wasm32 target reaches the exact failing `.call 6`
  (`alloc_ctor_6`) instruction at step 43 and terminates in `.exhausted #[] 0 ev`
  with `ev.kind = .heapMemory`, `ev.stepIndex = 43`, `ev.requested = 48`,
  `ev.available = 16`, and a genuine `ReuseValidCut`!
- Refines through `reuse_artifactRefines`. -/
theorem reuse_witness_shared_exhausted :
    ∃ (input : ReuseSourceInput) (init : ReuseTargetInit) (ev : ExhaustionWitness)
      (sObs : Spec.ObservableValue .bits32),
      ReuseLegalInput reuseCompiledArtifact.abi input ∧
      ReuseRelatedStart reuseCompiledArtifact input init ∧
      ev.kind = .heapMemory ∧
      ev.stepIndex = 43 ∧
      ev.requested = 48 ∧
      ev.available = 16 ∧
      ReuseValidCut init #[] 0 ev ∧
      ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
        init (.exhausted #[] 0 ev) ∧
      ReuseSourceBehaves dummySrcOracle input (.terminates #[] 0 sObs) ∧
      Behavior.Refines (X₂ := Empty) Eq ReuseResultRel (ReuseValidCut init)
        (.exhausted #[] 0 ev) (.terminates #[] 0 sObs) := by
  have hRoom0 : nearCeiling64MemoryState.heapCursor +
      (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus := by
    rw [reuseCtorInfo_allocBytes]; decide
  obtain ⟨mem1, boxAddr, addrMapInit, hCur1, hRel1, hBoxRel⟩ :=
    mkInitReuseBox nearCeiling64MemoryState_specHeapRel hRoom0
  let hRc2 : Spec.Heap .bits32 :=
    #[{ object := .ctor witnessInitCtor, rc := 2, live := true, persistent := false, frozen := false }]
  have hRetain1 : Spec.retains #[{ object := .ctor witnessInitCtor }] (.object (.heap 0)) 1 true = .ok hRc2 := by
    rfl
  obtain ⟨mem2, _, hCur2, hRel2⟩ := spec_inc_refines hRel1 hBoxRel hRetain1
  let input : ReuseSourceInput := ⟨0, 999, { heap := hRc2, globals := [], world := 0, trace := #[] }⟩
  let init : ReuseTargetInit := ⟨boxAddr, 999, mem2, 0⟩
  have hLegal : ReuseLegalInput reuseCompiledArtifact.abi input :=
    ⟨rfl, rfl, rfl, ⟨_, witnessInitCtor, .object (.tagged 42 bound42), BitVec.ofNat 32 77, 100,
      rfl, rfl, rfl, rfl, rfl, trivial, rfl, rfl, witnessInitCtor_read0⟩, ⟨mem2, addrMapInit, hRel2⟩⟩
  have hRelStart : ReuseRelatedStart reuseCompiledArtifact input init :=
    ⟨rfl, rfl, addrMapInit, hRel2, hBoxRel⟩
  obtain ⟨_, sObs, _, _, _, hSrc, _, hExBranch⟩ :=
    reuse_shared_simulation dummySrcOracle hRel2 hBoxRel rfl rfl rfl rfl rfl rfl trivial rfl rfl witnessInitCtor_read0 999 0
  have hNoRoom : wordModulus < mem2.heapCursor + (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes := by
    rw [hCur2, hCur1, reuseCtorInfo_allocBytes]; decide
  obtain ⟨ev, hKind, hStep, hReq, hAvail, hTgtEx, hCut⟩ := hExBranch hNoRoom
  have hRef := reuse_artifactRefines dummySrcOracle
  obtain ⟨sBeh, hSrc', hBehRef⟩ := hRef.allRelatedRefine input init hLegal hRelStart _ hTgtEx
  obtain ⟨_, _, hUniq⟩ := Spec.executes_unique reuseSpecModule (Spec.stickyRcPolicy .bits32) dummySrcOracle
    reuseEntryName #[.object (.heap 0), .scalar (.uint32 999)] input.rt rfl
  have hEq : sBeh = .terminates #[] 0 sObs := (hUniq sBeh hSrc').symm.trans (hUniq _ hSrc)
  subst hEq
  refine ⟨input, init, ev, sObs, hLegal, hRelStart, hKind, hStep,
    by rw [hReq, reuseCtorInfo_allocBytes],
    by rw [hAvail, hCur2, hCur1]; decide,
    hCut, hTgtEx, hSrc', hBehRef⟩

/-- **Witness 5 (Non-Vacuous `NoExhaustionWithinHeadroom` Discharge — Both Exclusive 0-Byte & Shared 48-Byte):**
1. **Exclusive path with 0 extra headroom:** on a near-ceiling exclusive box
   (`rc = 1`, `heapCursor = wordModulus - 16`, ONLY 16 bytes free `< 48`!),
   `ReuseFitsHeadroom` STILL holds because in-place reuse allocates 0 bytes, and
   `reuse_noExhaustionWithinHeadroom` rules out `.exhausted` while target
   terminates in place!
2. **Shared path with ≥ 48 bytes headroom:** on a shared box (`rc = 2`,
   `heapCursor = 56`, plenty of headroom), `ReuseFitsHeadroom` holds and
   `reuse_noExhaustionWithinHeadroom` rules out `.exhausted`! -/
theorem reuse_witness_headroom_non_vacuous :
    (∃ (inputExcl : ReuseSourceInput) (initExcl : ReuseTargetInit),
      ReuseLegalInput reuseCompiledArtifact.abi inputExcl ∧
      ReuseRelatedStart reuseCompiledArtifact inputExcl initExcl ∧
      wordModulus < initExcl.mem.heapCursor + 48 ∧
      ReuseFitsHeadroom inputExcl initExcl ∧
      ∀ tTrace tWorld tEv,
        ¬ ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
            initExcl (.exhausted tTrace tWorld tEv)) ∧
    (∃ (inputSh : ReuseSourceInput) (initSh : ReuseTargetInit),
      ReuseLegalInput reuseCompiledArtifact.abi inputSh ∧
      ReuseRelatedStart reuseCompiledArtifact inputSh initSh ∧
      ReuseFitsHeadroom inputSh initSh ∧
      ∀ tTrace tWorld tEv,
        ¬ ReuseTargetBehaves reuseCompiledArtifact.artifact reuseCompiledArtifact.exportSymbol
            initSh (.exhausted tTrace tWorld tEv)) := by
  constructor
  · -- Part 1: Exclusive `rc = 1` near ceiling (16 bytes free < 48, yet 0 bytes needed!)
    have hRoom0 : nearCeiling64MemoryState.heapCursor +
        (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus := by
      rw [reuseCtorInfo_allocBytes]; decide
    obtain ⟨mem1, boxAddr, addrMapInit, hCur1, hRel1, hBoxRel⟩ :=
      mkInitReuseBox nearCeiling64MemoryState_specHeapRel hRoom0
    let hInit : Spec.Heap .bits32 := #[{ object := .ctor witnessInitCtor }]
    let inputExcl : ReuseSourceInput := ⟨0, 999, { heap := hInit, globals := [], world := 0, trace := #[] }⟩
    let initExcl : ReuseTargetInit := ⟨boxAddr, 999, mem1, 0⟩
    have hLegal : ReuseLegalInput reuseCompiledArtifact.abi inputExcl :=
      ⟨rfl, rfl, rfl, ⟨_, witnessInitCtor, .object (.tagged 42 bound42), BitVec.ofNat 32 77, 100,
        rfl, rfl, rfl, rfl, rfl, trivial, rfl, rfl, witnessInitCtor_read0⟩, ⟨mem1, addrMapInit, hRel1⟩⟩
    have hRelStart : ReuseRelatedStart reuseCompiledArtifact inputExcl initExcl :=
      ⟨rfl, rfl, addrMapInit, hRel1, hBoxRel⟩
    have hLessThan48 : wordModulus < initExcl.mem.heapCursor + 48 := by
      dsimp only [initExcl]; rw [hCur1]; decide
    have hFits : ReuseFitsHeadroom inputExcl initExcl :=
      .inl ⟨{ object := .ctor witnessInitCtor }, rfl, rfl⟩
    exact ⟨inputExcl, initExcl, hLegal, hRelStart, hLessThan48, hFits,
      reuse_noExhaustionWithinHeadroom inputExcl initExcl hLegal hRelStart hFits⟩
  · -- Part 2: Shared `rc = 2` with ≥ 48 bytes headroom
    have hRoom0 : MemoryState.initial.heapCursor +
        (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes ≤ wordModulus := by
      rw [reuseCtorInfo_allocBytes]; decide
    obtain ⟨mem1, boxAddr, addrMapInit, hCur1, hRel1, hBoxRel⟩ :=
      mkInitReuseBox SpecHeapRel.initial hRoom0
    let hRc2 : Spec.Heap .bits32 :=
      #[{ object := .ctor witnessInitCtor, rc := 2, live := true, persistent := false, frozen := false }]
    have hRetain1 : Spec.retains #[{ object := .ctor witnessInitCtor }] (.object (.heap 0)) 1 true = .ok hRc2 := by
      rfl
    obtain ⟨mem2, _, hCur2, hRel2⟩ := spec_inc_refines hRel1 hBoxRel hRetain1
    let inputSh : ReuseSourceInput := ⟨0, 999, { heap := hRc2, globals := [], world := 0, trace := #[] }⟩
    let initSh : ReuseTargetInit := ⟨boxAddr, 999, mem2, 0⟩
    have hLegal : ReuseLegalInput reuseCompiledArtifact.abi inputSh :=
      ⟨rfl, rfl, rfl, ⟨_, witnessInitCtor, .object (.tagged 42 bound42), BitVec.ofNat 32 77, 100,
        rfl, rfl, rfl, rfl, rfl, trivial, rfl, rfl, witnessInitCtor_read0⟩, ⟨mem2, addrMapInit, hRel2⟩⟩
    have hRelStart : ReuseRelatedStart reuseCompiledArtifact inputSh initSh :=
      ⟨rfl, rfl, addrMapInit, hRel2, hBoxRel⟩
    have hFits : ReuseFitsHeadroom inputSh initSh :=
      .inr (by dsimp only [initSh]; rw [hCur2, hCur1, reuseCtorInfo_allocBytes]; decide)
    exact ⟨inputSh, initSh, hLegal, hRelStart, hFits,
      reuse_noExhaustionWithinHeadroom inputSh initSh hLegal hRelStart hFits⟩

end ConcreteWitnesses

end FirTalos.ControlReusePreservedScalar


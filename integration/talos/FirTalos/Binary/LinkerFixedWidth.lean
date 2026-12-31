import Batteries.Tactic.OpenPrivate
import Fir.Compiler.PrimitiveTable
import Fir.Compiler.PrimitiveHost
import Fir.Compiler.ArrayHost
import Fir.Wasm.Emit.ResidentFixedWidth
import Fir.Wasm.Emit.ResidentUSize
import FirTalos.Binary.LinkerCall
import FirTalos.Binary.LinkerSameMemory
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.OperationCode
import FirTalos.Binary.OperationHit
import FirTalos.Binary.DecrementRegistry
import FirTalos.Binary.ExternalOperations
import FirTalos.Binary.ExternalOracleBridge
import FirTalos.ConcreteResidentPrimitives
import FirTalos.HostedExternalServiceBridge

/-!
# First external-stdlib binary linking proof: pure scalar fixed-width & `USize`

Proves end-to-end binary Wasm execution refinement, `Linking.Operation`
discharge, and `ExternalOperationCode` linker placement for the complete
self-contained pure-scalar subset of `Fir.Wasm.Emit.ResidentFixedWidth` and
`Fir.Wasm.Emit.ResidentUSize` (`PureFixedWidthExt`, **61 declarations**).

## Complete Audit of All 77 Declarations

### 1. Proved Pure Scalar Subset (`PureFixedWidthExt`: 61 declarations)
Zero linear-memory accesses, zero global accesses (`Still`), zero calls to
other helpers (`Calls (fun _ => False)`), deterministic termination with
unchanged store, and exact match with `Fir.Compiler.Primitives.leafTable`:

- **`UInt8` (11):** `UInt8.toBitVec`, `UInt8.toNat`, `UInt8.toUInt32`,
  `UInt8.toUInt64`, `UInt8.toUSize`, `UInt8.decEq`, `UInt8.decLt`,
  `UInt8.decLe`, `UInt8.shiftRight`, `UInt8.land`, `UInt8.lor`.
- **`UInt16` (10):** `UInt16.shiftRight`, `UInt16.toUInt8`, `UInt16.toNat`,
  `UInt16.toUInt32`, `UInt16.toUInt64`, `UInt16.decLt`, `UInt16.land`,
  `UInt16.xor`, `UInt16.shiftLeft`, `UInt16.lor`.
- **`UInt32` (14):** `UInt32.toUInt8`, `UInt32.toUInt16`, `UInt32.toUInt64`,
  `UInt32.toUSize`, `UInt32.add`, `UInt32.sub`, `UInt32.land`, `UInt32.xor`,
  `UInt32.shiftRight`, `UInt32.decLt`, `UInt32.decLe`, `UInt32.shiftLeft`,
  `UInt32.lor`, `UInt32.mul`.
- **`UInt64` (15):** `UInt64.toUInt8`, `UInt64.toUInt16`, `UInt64.toUSize`,
  `UInt64.shiftLeft`, `UInt64.shiftRight`, `UInt64.decEq`, `UInt64.add`,
  `UInt64.sub`, `UInt64.land`, `UInt64.lor`, `UInt64.xor`,
  `UInt64.complement`, `UInt64.decLt`, `UInt64.mul`, `UInt64.mod`.
- **`USize` (11):** `USize.decLt`, `USize.add`, `USize.sub`, `USize.toUInt32`,
  `USize.land`, `USize.shiftLeft`, `USize.decLe`, `USize.decEq`,
  `USize.complement`, `USize.shiftRight`, `USize.mod`.

### 2. Excluded Declarations (16 declarations)
- **Calling `ResidentBigNumeric` / `ResidentNumeric` (14):**
  `UInt8.{ofBitVec, ofNat, ofNatLT}`, `UInt16.ofNat`,
  `UInt32.{ofBitVec, ofNat, ofNatLT, toNat}`,
  `UInt64.{ofBitVec, ofNat, ofNatLT}`,
  `USize.{ofNat, ofNatLT, toNat}`.
- **Client-only declarations absent from `Fir.Compiler.Primitives.leafTable` (2):**
  `UInt32.log2Clz`, `UInt64.ctzFast`.

### 3. Semantic Edge-Case Audit Notes
- **Shifts:** `UInt8.shiftRight` reduces shift amount mod 8 (`i32RemU 8`),
  `UInt16.shiftLeft`/`UInt16.shiftRight` reduce mod 16 (`i32RemU 16`, with
  `0xffff` mask on `shiftLeft`), `UInt32`/`USize` shifts use Wasm `i32.shl`/
  `i32.shr_u` (mod 32), `UInt64` shifts use Wasm `i64.shl`/`i64.shr_u` (mod 64).
  All match Lean's exact fixed-width shift definitions and `usizeTable`.
- **Mod by zero:** Both `UInt64.mod` and `USize.mod` explicitly guard zero
  divisor with `i64Eqz`/`i32Eqz`, returning the dividend without trapping,
  matching Lean's `a % 0 = a`.
- **Canonical narrow lanes (`UInt8` / `UInt16`):** On all legal
  `SpecValueRel`-related physical arguments (`u.toNat < 256` for `UInt8`,
  `u.toNat < 65536` for `UInt16`, unconstrained for `UInt32`/`UInt64`/`USize`),
  every helper agrees bit-for-bit with `Fir.Compiler.Primitives.leafTable`.
-/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace FirTalos.Binary.LinkerFixedWidth

open Lean (Name FVarId)
open Wasm (Store TerminatesWith)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap hiding Shape
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.HelperStays
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code Free Placed Front Falls flows flowsOne bind_ok regl reglOne slots
  subst substOne subst_subst subst_keep keep andThen keep_then planCode PlanResult
  persistentPlan planTargets_defined planTargets probeModule rewriteFunctionBatch_keeps
  KeepsFirst Keeps.first KeepsFirst.trans last_moves shape_moves then_keep
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps
  Rows find_name defined_target instructions_cons)
open FirTalos.Linking
open FirTalos.Binary.ExternalOracleBridge (scalarExternalTarget)

open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyPersistentPlan applyStepsPlanned
  helperTailCalls isTailCallStep requiresMaterializedBodies rewriteFunctionBatch RewritePlan
  rewriteProbeName rewriteProbeLabel)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)

/-! ## 1. Classification & Helper Table (`PureFixedWidthExt`: 61 declarations) -/

/-- The 50 self-contained pure scalar declarations in `ResidentFixedWidth` that
have entries in `Fir.Compiler.Primitives.leafTable`. -/
def pureFixedWidthDecls : Array Name := #[
  `UInt8.toBitVec,
  `UInt8.toNat,
  `UInt8.toUInt32,
  `UInt8.toUInt64,
  `UInt8.toUSize,
  `UInt8.decEq,
  `UInt8.decLt,
  `UInt8.decLe,
  `UInt8.shiftRight,
  `UInt8.land,
  `UInt8.lor,
  `UInt16.shiftRight,
  `UInt16.toUInt8,
  `UInt16.toNat,
  `UInt16.toUInt32,
  `UInt16.toUInt64,
  `UInt16.decLt,
  `UInt16.land,
  `UInt16.xor,
  `UInt16.shiftLeft,
  `UInt16.lor,
  `UInt32.toUInt8,
  `UInt32.toUInt16,
  `UInt32.toUInt64,
  `UInt32.toUSize,
  `UInt32.add,
  `UInt32.sub,
  `UInt32.land,
  `UInt32.xor,
  `UInt32.shiftRight,
  `UInt32.decLt,
  `UInt32.decLe,
  `UInt32.shiftLeft,
  `UInt32.lor,
  `UInt32.mul,
  `UInt64.toUInt8,
  `UInt64.toUInt16,
  `UInt64.toUSize,
  `UInt64.shiftLeft,
  `UInt64.shiftRight,
  `UInt64.decEq,
  `UInt64.add,
  `UInt64.sub,
  `UInt64.land,
  `UInt64.lor,
  `UInt64.xor,
  `UInt64.complement,
  `UInt64.decLt,
  `UInt64.mul,
  `UInt64.mod]

/-- The 11 self-contained pure scalar declarations in `ResidentUSize` that have
entries in `Fir.Compiler.Primitives.leafTable`. -/
def pureUSizeDecls : Array Name := #[
  `USize.decLt,
  `USize.add,
  `USize.sub,
  `USize.toUInt32,
  `USize.land,
  `USize.shiftLeft,
  `USize.decLe,
  `USize.decEq,
  `USize.complement,
  `USize.shiftRight,
  `USize.mod]

/-- All 61 pure scalar fixed-width + `USize` external declarations. -/
def allPureFixedWidthDecls : Array Name :=
  pureFixedWidthDecls ++ pureUSizeDecls

/-- Decidable predicate selecting the 61 self-contained pure scalar declarations
across `ResidentFixedWidth` and `ResidentUSize`. -/
def PureFixedWidthExt (decl : Name) : Prop :=
  allPureFixedWidthDecls.contains decl = true

instance (decl : Name) : Decidable (PureFixedWidthExt decl) :=
  inferInstanceAs (Decidable (allPureFixedWidthDecls.contains decl = true))

/-- Exact emitted `Fir.Wasm.Function` for each declaration in `PureFixedWidthExt`. -/
def emittedHelper : Name → Option Fir.Wasm.Function
  | `UInt8.toBitVec => some ResidentFixedWidth.uint8ToBitVecFunction
  | `UInt8.toNat => some ResidentFixedWidth.uint8ToNatFunction
  | `UInt8.toUInt32 => some ResidentFixedWidth.uint8ToUInt32Function
  | `UInt8.toUInt64 => some ResidentFixedWidth.uint8ToUInt64Function
  | `UInt8.toUSize => some ResidentFixedWidth.uint8ToUSizeFunction
  | `UInt8.decEq => some ResidentFixedWidth.uint8DecEqFunction
  | `UInt8.decLt => some ResidentFixedWidth.uint8DecLtFunction
  | `UInt8.decLe => some ResidentFixedWidth.uint8DecLeFunction
  | `UInt8.shiftRight => some ResidentFixedWidth.uint8ShiftRightFunction
  | `UInt8.land => some ResidentFixedWidth.uint8LandFunction
  | `UInt8.lor => some ResidentFixedWidth.uint8LorFunction
  | `UInt16.shiftRight => some ResidentFixedWidth.shiftRightFunction
  | `UInt16.toUInt8 => some ResidentFixedWidth.toUInt8Function
  | `UInt16.toNat => some ResidentFixedWidth.uint16ToNatFunction
  | `UInt16.toUInt32 => some ResidentFixedWidth.uint16ToUInt32Function
  | `UInt16.toUInt64 => some ResidentFixedWidth.uint16ToUInt64Function
  | `UInt16.decLt => some ResidentFixedWidth.uint16DecLtFunction
  | `UInt16.land => some ResidentFixedWidth.landFunction
  | `UInt16.xor => some ResidentFixedWidth.xorFunction
  | `UInt16.shiftLeft => some ResidentFixedWidth.shiftLeftFunction
  | `UInt16.lor => some ResidentFixedWidth.lorFunction
  | `UInt32.toUInt8 => some ResidentFixedWidth.uint32ToUInt8Function
  | `UInt32.toUInt16 => some ResidentFixedWidth.uint32ToUInt16Function
  | `UInt32.toUInt64 => some ResidentFixedWidth.uint32ToUInt64Function
  | `UInt32.toUSize => some ResidentFixedWidth.uint32ToUSizeFunction
  | `UInt32.add => some ResidentFixedWidth.uint32AddFunction
  | `UInt32.sub => some ResidentFixedWidth.uint32SubFunction
  | `UInt32.land => some ResidentFixedWidth.uint32LandFunction
  | `UInt32.xor => some ResidentFixedWidth.uint32XorFunction
  | `UInt32.shiftRight => some ResidentFixedWidth.uint32ShiftRightFunction
  | `UInt32.decLt => some ResidentFixedWidth.uint32DecLtFunction
  | `UInt32.decLe => some ResidentFixedWidth.uint32DecLeFunction
  | `UInt32.shiftLeft => some ResidentFixedWidth.uint32ShiftLeftFunction
  | `UInt32.lor => some ResidentFixedWidth.uint32LorFunction
  | `UInt32.mul => some ResidentFixedWidth.uint32MulFunction
  | `UInt64.toUInt8 => some ResidentFixedWidth.uint64ToUInt8Function
  | `UInt64.toUInt16 => some ResidentFixedWidth.uint64ToUInt16Function
  | `UInt64.toUSize => some ResidentFixedWidth.uint64ToUSizeFunction
  | `UInt64.shiftLeft => some ResidentFixedWidth.uint64ShiftLeftFunction
  | `UInt64.shiftRight => some ResidentFixedWidth.uint64ShiftRightFunction
  | `UInt64.decEq => some ResidentFixedWidth.uint64DecEqFunction
  | `UInt64.add => some ResidentFixedWidth.uint64AddFunction
  | `UInt64.sub => some ResidentFixedWidth.uint64SubFunction
  | `UInt64.land => some ResidentFixedWidth.uint64LandFunction
  | `UInt64.lor => some ResidentFixedWidth.uint64LorFunction
  | `UInt64.xor => some ResidentFixedWidth.uint64XorFunction
  | `UInt64.complement => some ResidentFixedWidth.uint64ComplementFunction
  | `UInt64.decLt => some ResidentFixedWidth.uint64DecLtFunction
  | `UInt64.mul => some ResidentFixedWidth.uint64MulFunction
  | `UInt64.mod => some ResidentFixedWidth.uint64ModFunction
  | `USize.decLt => some ResidentUSize.decLtFunction
  | `USize.add => some ResidentUSize.addFunction
  | `USize.sub => some ResidentUSize.subFunction
  | `USize.toUInt32 => some ResidentUSize.toUInt32Function
  | `USize.land => some ResidentUSize.landFunction
  | `USize.shiftLeft => some ResidentUSize.shiftLeftFunction
  | `USize.decLe => some ResidentUSize.decLeFunction
  | `USize.decEq => some ResidentUSize.decEqFunction
  | `USize.complement => some ResidentUSize.complementFunction
  | `USize.shiftRight => some ResidentUSize.shiftRightFunction
  | `USize.mod => some ResidentUSize.modFunction
  | _ => none

/-- Case-split elimination principle over all 61 declarations in `PureFixedWidthExt`. -/
theorem pureFixedWidthExt_cases {P : Name → Prop} {decl : Name}
    (h : PureFixedWidthExt decl)
    (h1 : P `UInt8.toBitVec) (h2 : P `UInt8.toNat) (h3 : P `UInt8.toUInt32)
    (h4 : P `UInt8.toUInt64) (h5 : P `UInt8.toUSize) (h6 : P `UInt8.decEq)
    (h7 : P `UInt8.decLt) (h8 : P `UInt8.decLe) (h9 : P `UInt8.shiftRight)
    (h10 : P `UInt8.land) (h11 : P `UInt8.lor)
    (h12 : P `UInt16.shiftRight) (h13 : P `UInt16.toUInt8) (h14 : P `UInt16.toNat)
    (h15 : P `UInt16.toUInt32) (h16 : P `UInt16.toUInt64) (h17 : P `UInt16.decLt)
    (h18 : P `UInt16.land) (h19 : P `UInt16.xor) (h20 : P `UInt16.shiftLeft)
    (h21 : P `UInt16.lor)
    (h22 : P `UInt32.toUInt8) (h23 : P `UInt32.toUInt16) (h24 : P `UInt32.toUInt64)
    (h25 : P `UInt32.toUSize) (h26 : P `UInt32.add) (h27 : P `UInt32.sub)
    (h28 : P `UInt32.land) (h29 : P `UInt32.xor) (h30 : P `UInt32.shiftRight)
    (h31 : P `UInt32.decLt) (h32 : P `UInt32.decLe) (h33 : P `UInt32.shiftLeft)
    (h34 : P `UInt32.lor) (h35 : P `UInt32.mul)
    (h36 : P `UInt64.toUInt8) (h37 : P `UInt64.toUInt16) (h38 : P `UInt64.toUSize)
    (h39 : P `UInt64.shiftLeft) (h40 : P `UInt64.shiftRight) (h41 : P `UInt64.decEq)
    (h42 : P `UInt64.add) (h43 : P `UInt64.sub) (h44 : P `UInt64.land)
    (h45 : P `UInt64.lor) (h46 : P `UInt64.xor) (h47 : P `UInt64.complement)
    (h48 : P `UInt64.decLt) (h49 : P `UInt64.mul) (h50 : P `UInt64.mod)
    (h51 : P `USize.decLt) (h52 : P `USize.add) (h53 : P `USize.sub)
    (h54 : P `USize.toUInt32) (h55 : P `USize.land) (h56 : P `USize.shiftLeft)
    (h57 : P `USize.decLe) (h58 : P `USize.decEq) (h59 : P `USize.complement)
    (h60 : P `USize.shiftRight) (h61 : P `USize.mod) :
    P decl := by
  have hMem : decl ∈ allPureFixedWidthDecls.toList :=
    Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h)
  simp only [allPureFixedWidthDecls, pureFixedWidthDecls, pureUSizeDecls,
    Array.toList_append, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

private theorem pureFixedWidthExt_mem_iff {decl : Name} :
    PureFixedWidthExt decl ↔
      decl ∈ pureFixedWidthDecls ∨ decl ∈ pureUSizeDecls := by
  simp only [PureFixedWidthExt, allPureFixedWidthDecls, Array.contains_iff_mem, Array.mem_append]

private theorem fixedWidth_usize_disjoint :
    (pureFixedWidthDecls.all fun d => !ResidentUSize.externalDeclarations.contains d) = true ∧
    (pureUSizeDecls.all fun d => !ResidentFixedWidth.externalDeclarations.contains d) = true := by
  decide +kernel

private theorem pureFixedWidthDecls_subset :
    (pureFixedWidthDecls.all fun d => ResidentFixedWidth.externalDeclarations.contains d) = true := by
  decide +kernel

private theorem pureUSizeDecls_subset :
    (pureUSizeDecls.all fun d => ResidentUSize.externalDeclarations.contains d) = true := by
  decide +kernel

theorem emittedHelper_isSome {decl : Name} (h : PureFixedWidthExt decl) :
    (emittedHelper decl).isSome = true := by
  refine pureFixedWidthExt_cases (P := fun d => (emittedHelper d).isSome = true) h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

theorem pureFixedWidthExt_leafTable_isSome {decl : Name} (h : PureFixedWidthExt decl) :
    (leafTable decl).isSome = true := by
  refine pureFixedWidthExt_cases (P := fun d => (leafTable d).isSome = true) h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

theorem emittedHelper_name {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    f.name = ResidentFixedWidth.externalName decl ∧
    f.name = ResidentUSize.externalName decl := by
  revert f hf
  exact pureFixedWidthExt_cases (P := fun d => ∀ {f}, emittedHelper d = some f →
      f.name = ResidentFixedWidth.externalName d ∧ f.name = ResidentUSize.externalName d) h
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩) (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)
    (by intro _ hf; cases hf; exact ⟨rfl, rfl⟩)

theorem emittedHelper_mem_fixedWidth {decl : Name} {f : Fir.Wasm.Function}
    (h : decl ∈ pureFixedWidthDecls) (hf : emittedHelper decl = some f) :
    f ∈ ResidentFixedWidth.functions := by
  have hP : PureFixedWidthExt decl := pureFixedWidthExt_mem_iff.mpr (.inl h)
  have key : ∀ d, PureFixedWidthExt d → d ∈ pureFixedWidthDecls → ∀ f, emittedHelper d = some f →
      f ∈ ResidentFixedWidth.functions := by
    intro d hd
    refine pureFixedWidthExt_cases (P := fun d => d ∈ pureFixedWidthDecls → ∀ f, emittedHelper d = some f →
        f ∈ ResidentFixedWidth.functions) hd
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (intro hMem f hf; cases hf;
        first | (rw [← Array.mem_toList_iff]; simp [ResidentFixedWidth.functions]; done)
              | exact absurd (Array.contains_iff_mem.mpr hMem) (by decide +kernel))
  exact key decl hP h f hf

theorem emittedHelper_mem_usize {decl : Name} {f : Fir.Wasm.Function}
    (h : decl ∈ pureUSizeDecls) (hf : emittedHelper decl = some f) :
    f ∈ ResidentUSize.functions := by
  have hP : PureFixedWidthExt decl := pureFixedWidthExt_mem_iff.mpr (.inr h)
  have key : ∀ d, PureFixedWidthExt d → d ∈ pureUSizeDecls → ∀ f, emittedHelper d = some f →
      f ∈ ResidentUSize.functions := by
    intro d hd
    refine pureFixedWidthExt_cases (P := fun d => d ∈ pureUSizeDecls → ∀ f, emittedHelper d = some f →
        f ∈ ResidentUSize.functions) hd
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (intro hMem f hf; cases hf;
        first | (rw [← Array.mem_toList_iff]; simp [ResidentUSize.functions]; done)
              | exact absurd (Array.contains_iff_mem.mpr hMem) (by decide +kernel))
  exact key decl hP h f hf

/-! ### Helper invariants: zero calls (`Calls`), zero globals (`Still`), `Free`, `isHelper`, `Settled`, `Falls` -/

private def isSilentInst : Nat → Instruction → Bool
  | 0, _ => false
  | _ + 1, .call _ => false
  | k + 1, .block _ b => b.all (isSilentInst k)
  | k + 1, .loop _ b => b.all (isSilentInst k)
  | k + 1, .ifElse a b => a.all (isSilentInst k) && b.all (isSilentInst k)
  | _ + 1, _ => true

private def isSilentList (k : Nat) (p : List Instruction) : Bool :=
  p.all (isSilentInst k)

private theorem calls_false_of_isSilentInst : ∀ (k : Nat) (i : Instruction),
    isSilentInst k i = true → CallsOne (fun _ => False) i
  | 0, _, h => by cases h
  | k + 1, i, h => by
    have listAux : ∀ p : List Instruction, p.all (isSilentInst k) = true → Calls (fun _ => False) p := by
      intro p hp
      induction p with
      | nil => rw [Calls]; trivial
      | cons x xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at hp
        rw [Calls]
        exact ⟨calls_false_of_isSilentInst k x hp.1, ih hp.2⟩
    cases i with
    | call _ => rw [isSilentInst] at h; cases h
    | block _ b => rw [isSilentInst] at h; rw [CallsOne]; exact listAux b h
    | loop _ b => rw [isSilentInst] at h; rw [CallsOne]; exact listAux b h
    | ifElse a b =>
      rw [isSilentInst, Bool.and_eq_true] at h
      rw [CallsOne]
      exact ⟨listAux a h.1, listAux b h.2⟩
    | _ => simp [CallsOne]

private theorem calls_false_of_isSilentList (k : Nat) (p : List Instruction)
    (h : isSilentList k p = true) : Calls (fun _ => False) p := by
  induction p with
  | nil => rw [Calls]; trivial
  | cons x xs ih =>
    rw [isSilentList, List.all_cons, Bool.and_eq_true] at h
    rw [Calls]
    exact ⟨calls_false_of_isSilentInst k x h.1, ih h.2⟩

private def isNoGlobalInst : Nat → Instruction → Bool
  | 0, _ => false
  | _ + 1, .globalGet _ _ => false
  | _ + 1, .globalSet _ _ => false
  | k + 1, .block _ b => b.all (isNoGlobalInst k)
  | k + 1, .loop _ b => b.all (isNoGlobalInst k)
  | k + 1, .ifElse a b => a.all (isNoGlobalInst k) && b.all (isNoGlobalInst k)
  | _ + 1, _ => true

private def isNoGlobalList (k : Nat) (p : List Instruction) : Bool :=
  p.all (isNoGlobalInst k)

private theorem still_of_isNoGlobalInst : ∀ (k : Nat) (i : Instruction),
    isNoGlobalInst k i = true → ∀ ρ, reglOne ρ i = i
  | 0, _, h, _ => by cases h
  | k + 1, i, h, ρ => by
    have listAux : ∀ p : List Instruction, p.all (isNoGlobalInst k) = true → Still p := by
      intro p hp ρ'
      induction p with
      | nil => rw [regl]
      | cons x xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at hp
        rw [regl, still_of_isNoGlobalInst k x hp.1 ρ', ih hp.2]
    cases i with
    | globalGet _ _ => rw [isNoGlobalInst] at h; cases h
    | globalSet _ _ => rw [isNoGlobalInst] at h; cases h
    | block _ b => rw [isNoGlobalInst] at h; rw [reglOne, listAux b h ρ]
    | loop _ b => rw [isNoGlobalInst] at h; rw [reglOne, listAux b h ρ]
    | ifElse a b =>
      rw [isNoGlobalInst, Bool.and_eq_true] at h
      rw [reglOne, listAux a h.1 ρ, listAux b h.2 ρ]
    | _ => simp [reglOne]

private theorem still_of_isNoGlobalList (k : Nat) (p : List Instruction)
    (h : isNoGlobalList k p = true) : Still p := by
  intro ρ
  induction p with
  | nil => rw [regl]
  | cons x xs ih =>
    rw [isNoGlobalList, List.all_cons, Bool.and_eq_true] at h
    rw [regl, still_of_isNoGlobalInst k x h.1 ρ, ih h.2]

private def helperBodyChecksOk (f : Fir.Wasm.Function) : Bool :=
  isSilentList 4 f.body &&
  isNoGlobalList 4 f.body &&
  !f.body.isEmpty &&
  (match f.body.getLast? with | some .ret => true | _ => false)

private theorem helperBodyChecksOk_of_pure {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    helperBodyChecksOk f = true := by
  have key : ∀ d, PureFixedWidthExt d → ∀ f, emittedHelper d = some f → helperBodyChecksOk f = true := by
    intro d hd
    refine pureFixedWidthExt_cases (P := fun d => ∀ f, emittedHelper d = some f → helperBodyChecksOk f = true) hd
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (intro f hf; cases hf; decide +kernel)
  exact key decl h f hf

/-- Every `PureFixedWidthExt` emitted helper returns a single physical Wasm value. -/
theorem emittedHelper_results_size {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    f.results.size = 1 := by
  have hAll : (allPureFixedWidthDecls.all fun d =>
      match emittedHelper d with | some g => g.results.size == 1 | none => false) = true := by
    decide +kernel
  have hMem : decl ∈ allPureFixedWidthDecls := Array.contains_iff_mem.mp h
  have hAt := Array.all_eq_true_iff_forall_mem.mp hAll decl hMem
  rw [hf] at hAt
  exact beq_iff_eq.mp hAt

open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape
  Lean.Name.toStringWithToken.maybePseudoSyntax from Init.Data.ToString.Name

private theorem maybeEscape_of_ident (escape : Bool) (a : String)
    (hPos : a.utf8ByteSize > 0)
    (hId : (Lean.isIdFirst a.front && (a.toRawSubstring.drop 1).all Lean.isIdRest) = true) :
    Lean.Name.toStringWithSep.maybeEscape escape a false = a := by
  unfold Lean.Name.toStringWithSep.maybeEscape
  cases escape
  · rfl
  · simp only [↓reduceIte, Lean.Name.escapePart, hPos, ↓reduceDIte, Bool.not_false, Bool.true_and]
    have hN : Lean.Name.needsNoEscape a hPos = true := by
      unfold Lean.Name.needsNoEscape
      rw [hId, Bool.or_true]
    rw [hN]; rfl

private theorem name_toString_prefix (a b : String)
    (hPos : a.utf8ByteSize > 0)
    (hId : (Lean.isIdFirst a.front && (a.toRawSubstring.drop 1).all Lean.isIdRest) = true) :
    ∃ rest : String, (Lean.Name.str (.str .anonymous a) b).toString = a ++ "." ++ rest := by
  unfold Lean.Name.toString Lean.Name.toStringWithToken
  set esc := (true && !(Lean.Name.str (.str .anonymous a) b).isInaccessibleUserName &&
    !(Lean.Name.str (.str .anonymous a) b).hasMacroScopes &&
    !(Lean.Name.toStringWithToken.maybePseudoSyntax (Lean.Name.str (.str .anonymous a) b)))
  refine ⟨Lean.Name.toStringWithSep.maybeEscape esc b false, ?_⟩
  have hUnfold : Lean.Name.toStringWithSep "." esc (.str (.str .anonymous a) b) (fun _ => false) =
      Lean.Name.toStringWithSep.maybeEscape esc a false ++ "." ++
      Lean.Name.toStringWithSep.maybeEscape esc b false := by
    simp only [Lean.Name.toStringWithSep, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hUnfold, maybeEscape_of_ident esc a hPos hId]

private theorem fold_append_prefix {α β : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id]
    [Std.IteratorLoop α Id Id] [Std.LawfulIteratorLoop α Id Id]
    (f : String → β → String) (hf : ∀ acc x, ∃ ext, f acc x = acc ++ ext)
    (init : String) (it : Std.Iter (α := α) β) :
    ∃ tail, it.fold f init = init ++ tail := by
  induction it using Std.Iter.inductSteps generalizing init with
  | step it ih_yield ih_skip =>
    rw [Std.Iter.fold_eq_match_step]
    split
    · next it' out hplaus _ =>
      obtain ⟨ext, hext⟩ := hf init out
      rw [hext]
      obtain ⟨tail, htail⟩ := ih_yield hplaus (init ++ ext)
      exact ⟨ext ++ tail, by rw [htail, String.append_assoc]⟩
    · next it' hplaus _ =>
      exact ih_skip hplaus init
    · exact ⟨"", by simp⟩

private theorem fold_append_eq {α β : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id]
    [Std.IteratorLoop α Id Id] [Std.LawfulIteratorLoop α Id Id]
    (f : String → β → String) (hf : ∀ acc x, ∃ ext, f acc x = acc ++ ext)
    (init target : String) (it : Std.Iter (α := α) β) (hEq : init = target) :
    ∃ tail, it.fold f init = target ++ tail := by
  subst hEq
  exact fold_append_prefix f hf init it

private theorem replace_dot_first_char (c : Char) (rest : String)
    (hAscii : c.toNat ≤ 127) (hNe : c ≠ '.') :
    ∃ tail, (String.singleton c ++ rest).replace "." "_" = String.singleton c ++ tail := by
  set s := String.singleton c ++ rest
  unfold String.replace String.Slice.replace
  rw [Std.Iter.fold_eq_match_step]
  have hIter : String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice =
      String.Slice.Pattern.ForwardSliceSearcher.iter ".".toSlice s.toSlice := rfl
  rw [hIter]
  unfold String.Slice.Pattern.ForwardSliceSearcher.iter
  have hPatNe : (".".toSlice).utf8ByteSize ≠ 0 := by decide
  rw [dite_eq_right hPatNe]
  dsimp only [Std.Iter.step, Std.IterM.step, Std.Iterator.step, Std.Iter.toIterM]
  have hcVal : c.val ≤ 127 := hAscii
  have hcSize : c.utf8Size = 1 := by simp [Char.utf8Size, hcVal]
  have hSByte : s.toSlice.utf8ByteSize = 1 + rest.utf8ByteSize := by
    rw [String.utf8ByteSize_toSlice]
    simp [s, String.utf8ByteSize_append, String.utf8ByteSize_singleton, hcSize]
  have hLe : (s.toSlice.startPos.offset.unoffsetBy ".".toSlice.startPos.offset).increaseBy
      ".".toSlice.utf8ByteSize ≤ s.toSlice.rawEndPos := by
    change (0 : Nat) + 1 ≤ s.toSlice.utf8ByteSize
    omega
  rw [dite_eq_left hLe]
  have hEnc : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
    unfold String.utf8EncodeChar
    simp [hAscii]
  have hByte0 : s.toByteArray[0]'(by change 0 < s.utf8ByteSize; simp [s, String.utf8ByteSize_append, String.utf8ByteSize_singleton, hcSize]) = UInt8.ofNat c.toNat := by
    simp only [s, String.toByteArray_append, String.toByteArray_singleton, List.utf8Encode,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hEnc]
    rw [ByteArray.getElem_append_left (by show 0 < [UInt8.ofNat c.toNat].length; simp)]
    rfl
  have hB0 : s.toSlice.getUTF8Byte s.toSlice.startPos.offset
      (by change (0 : Nat) < s.toSlice.utf8ByteSize; omega) = UInt8.ofNat c.toNat := hByte0
  have hP0 : ".".toSlice.getUTF8Byte ".".toSlice.startPos.offset (by decide) = 0x2e := by decide
  have hNeB : s.toSlice.getUTF8Byte s.toSlice.startPos.offset
      (by change (0 : Nat) < s.toSlice.utf8ByteSize; omega) ≠
      ".".toSlice.getUTF8Byte ".".toSlice.startPos.offset (by decide) := by
    rw [hB0, hP0]
    intro heq
    apply hNe
    apply Char.ext
    have h1 : (UInt8.ofNat c.toNat).toNat = (0x2e : UInt8).toNat := congrArg UInt8.toNat heq
    have h2 : c.toNat < 256 := by omega
    rw [UInt8.toNat_ofNat_of_lt' h2] at h1
    exact UInt32.toNat_inj.mp h1
  rw [ite_eq_right (fun h => hNeB h)]
  have hNp : ".".toSlice.startPos.offset = 0 := rfl
  rw [dite_eq_left hNp]
  rw [Id.run_pure, Std.Shrink.inflate_deflate]
  dsimp only [Std.IterM.Step.toPure, Std.IterStep.mapIterator]
  refine fold_append_eq _ (fun acc x => by cases x <;> exact ⟨_, rfl⟩) _ _ _ ?_
  have hNeEnd : s.toSlice.startPos ≠ s.toSlice.endPos := by
    intro heq
    have := congrArg (fun p => p.offset.byteIdx) heq
    change 0 = s.toSlice.utf8ByteSize at this
    omega
  have hPos0 : s.toSlice.pos! s.toSlice.startPos.offset = s.toSlice.startPos := by
    apply String.Slice.Pos.ext
    simp [String.Slice.pos!]
  have hPos1 : s.toSlice.posGT s.toSlice.startPos.offset
      (by change (0 : Nat) < s.toSlice.utf8ByteSize; omega) =
      s.toSlice.startPos.next hNeEnd := by
    rw [String.Slice.posGT_eq_next s.toSlice.startPos.isValidForSlice]
    rfl
  rw [hPos0, hPos1]
  have hDec0 : s.toByteArray.utf8DecodeChar? 0 = some c := by
    unfold ByteArray.utf8DecodeChar?
    have h0lt : 0 < s.toByteArray.size := by
      change 0 < s.utf8ByteSize
      simp [s, String.utf8ByteSize_append, String.utf8ByteSize_singleton, hcSize]
    rw [dite_eq_left h0lt, hByte0]
    have hPFB : ByteArray.utf8DecodeChar?.parseFirstByte (UInt8.ofNat c.toNat) = .done := by
      unfold ByteArray.utf8DecodeChar?.parseFirstByte
      have hAnd : (UInt8.ofNat c.toNat &&& 0x80) = 0 := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_and, UInt8.toNat_ofNat_of_lt' (show c.toNat < 256 by omega)]
        change c.toNat &&& 128 = 0
        have hSh : (c.toNat >>> 7) = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (by omega)
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hi : i = 7
        · subst hi; simp [Nat.testBit, hSh]
        · have h128 : (128 : Nat).testBit i = false := by
            have : (128 : Nat) = 2 ^ 7 := rfl
            rw [this, Nat.testBit_two_pow]
            simp [Ne.symm hi]
          simp [h128]
      simp [hAnd]
    split
    · next h => rw [hPFB] at h; cases h
    · next h =>
      unfold ByteArray.utf8DecodeChar?.assemble₁
      congr 1
      apply Char.ext
      apply UInt32.toNat_inj.mp
      rw [UInt8.toNat_toUInt32, UInt8.toNat_ofNat_of_lt' (show c.toNat < 256 by omega)]
      rfl
    · next h => rw [hPFB] at h; cases h
    · next h => rw [hPFB] at h; cases h
    · next h => rw [hPFB] at h; cases h
  have hGet : s.startPos.get (by
      intro heq
      have := congrArg (fun p => p.offset.byteIdx) heq
      change 0 = s.utf8ByteSize at this
      have : s.utf8ByteSize = 1 + rest.utf8ByteSize := by
        simp [s, String.utf8ByteSize_append, String.utf8ByteSize_singleton, hcSize]
      omega) = c := by
    unfold String.Pos.get String.Slice.Pos.get String.decodeChar ByteArray.utf8DecodeChar
    change (s.toByteArray.utf8DecodeChar? 0).get _ = c
    simp [hDec0]
  simp [String.Slice.slice!, hGet]

private theorem isIdentStr_of (a : String)
    (h1 : Lean.isIdFirst a.front = true := by decide +kernel)
    (h2 : ((a.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true := by decide +kernel) :
    (Lean.isIdFirst a.front && (a.toRawSubstring.drop 1).all Lean.isIdRest) = true := by
  simp only [h1, Bool.true_and, Substring.Raw.all]
  simp only [List.all_eq_true] at h2
  simpa using h2

private theorem hId_UInt8 : (Lean.isIdFirst "UInt8".front && ("UInt8".toRawSubstring.drop 1).all Lean.isIdRest) = true := isIdentStr_of "UInt8"
private theorem hId_UInt16 : (Lean.isIdFirst "UInt16".front && ("UInt16".toRawSubstring.drop 1).all Lean.isIdRest) = true := isIdentStr_of "UInt16"
private theorem hId_UInt32 : (Lean.isIdFirst "UInt32".front && ("UInt32".toRawSubstring.drop 1).all Lean.isIdRest) = true := isIdentStr_of "UInt32"
private theorem hId_UInt64 : (Lean.isIdFirst "UInt64".front && ("UInt64".toRawSubstring.drop 1).all Lean.isIdRest) = true := isIdentStr_of "UInt64"
private theorem hId_USize : (Lean.isIdFirst "USize".front && ("USize".toRawSubstring.drop 1).all Lean.isIdRest) = true := isIdentStr_of "USize"
private theorem hId_Int : (Lean.isIdFirst "Int".front && ("Int".toRawSubstring.drop 1).all Lean.isIdRest) = true := isIdentStr_of "Int"
private theorem hId_Nat : (Lean.isIdFirst "Nat".front && ("Nat".toRawSubstring.drop 1).all Lean.isIdRest) = true := isIdentStr_of "Nat"
private theorem hId_Array : (Lean.isIdFirst "Array".front && ("Array".toRawSubstring.drop 1).all Lean.isIdRest) = true := isIdentStr_of "Array"

private theorem externalName_first_char (a b : String) (c : Char) (aTail : String)
    (ha : a = String.singleton c ++ aTail)
    (hId : (Lean.isIdFirst a.front && (a.toRawSubstring.drop 1).all Lean.isIdRest) = true)
    (hPos : a.utf8ByteSize > 0 := by decide +kernel)
    (hAscii : c.toNat ≤ 127 := by decide +kernel) (hNe : c ≠ '.' := by decide +kernel) :
    ∃ tail, s!"fir_ext_{(Lean.Name.str (.str .anonymous a) b).toString.replace "." "_"}" =
      "fir_ext_" ++ (String.singleton c ++ tail) := by
  obtain ⟨rest, hStr⟩ := name_toString_prefix a b hPos hId
  rw [hStr, ha, String.append_assoc, String.append_assoc]
  obtain ⟨tail, hRep⟩ := replace_dot_first_char c (aTail ++ ("." ++ rest)) hAscii hNe
  exact ⟨tail, by change "fir_ext_" ++ _ = _; rw [hRep]; rfl⟩

private theorem under_fir_ext_U_of_prefix (a b aTail : String)
    (ha : a = String.singleton 'U' ++ aTail)
    (hId : (Lean.isIdFirst a.front && (a.toRawSubstring.drop 1).all Lean.isIdRest) = true)
    (hPos : a.utf8ByteSize > 0 := by decide +kernel) :
    Under "fir_ext_U" (Name.mkSimple s!"fir_ext_{(Lean.Name.str (.str .anonymous a) b).toString.replace "." "_"}") = true := by
  obtain ⟨tail, hEq⟩ := externalName_first_char a b 'U' aTail ha hId hPos
  change Under "fir_ext_U" (.str .anonymous _) = true
  rw [hEq]
  unfold Under
  rw [List.isPrefixOf_iff_prefix, String.toList_append, String.toList_append]
  exact ⟨tail.toList, by
    change ['f', 'i', 'r', '_', 'e', 'x', 't', '_', 'U'] ++ tail.toList =
      ['f', 'i', 'r', '_', 'e', 'x', 't', '_'] ++ (['U'] ++ tail.toList)
    rfl⟩

private theorem not_under_fir_ext_U_of_prefix (a b aTail : String) (c : Char)
    (ha : a = String.singleton c ++ aTail) (hcNe : c ≠ 'U')
    (hId : (Lean.isIdFirst a.front && (a.toRawSubstring.drop 1).all Lean.isIdRest) = true)
    (hPos : a.utf8ByteSize > 0 := by decide +kernel)
    (hAscii : c.toNat ≤ 127 := by decide +kernel) (hNe : c ≠ '.' := by decide +kernel) :
    Under "fir_ext_U" (Name.mkSimple s!"fir_ext_{(Lean.Name.str (.str .anonymous a) b).toString.replace "." "_"}") = false := by
  obtain ⟨tail, hEq⟩ := externalName_first_char a b c aTail ha hId hPos hAscii hNe
  change Under "fir_ext_U" (.str .anonymous _) = false
  rw [hEq]
  unfold Under
  rw [String.toList_append, String.toList_append, String.toList_singleton]
  have hL : ("fir_ext_U" : String).toList = ['f', 'i', 'r', '_', 'e', 'x', 't', '_', 'U'] := rfl
  have hP : ("fir_ext_" : String).toList = ['f', 'i', 'r', '_', 'e', 'x', 't', '_'] := rfl
  rw [hL, hP]
  simp only [List.cons_append, List.nil_append, List.isPrefixOf]
  simp [Ne.symm hcNe]

private theorem pureFixedWidthExt_first_U {d : Name} (h : PureFixedWidthExt d) :
    ∃ a b aTail, d = .str (.str .anonymous a) b ∧ a = String.singleton 'U' ++ aTail ∧
      a.utf8ByteSize > 0 ∧
      (Lean.isIdFirst a.front && (a.toRawSubstring.drop 1).all Lean.isIdRest) = true := by
  refine pureFixedWidthExt_cases
    (P := fun d => ∃ a b aTail, d = .str (.str .anonymous a) b ∧ a = String.singleton 'U' ++ aTail ∧
      a.utf8ByteSize > 0 ∧
      (Lean.isIdFirst a.front && (a.toRawSubstring.drop 1).all Lean.isIdRest) = true) h
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | exact ⟨"UInt8", _, "Int8", rfl, rfl, by decide +kernel, hId_UInt8⟩
    | exact ⟨"UInt16", _, "Int16", rfl, rfl, by decide +kernel, hId_UInt16⟩
    | exact ⟨"UInt32", _, "Int32", rfl, rfl, by decide +kernel, hId_UInt32⟩
    | exact ⟨"UInt64", _, "Int64", rfl, rfl, by decide +kernel, hId_UInt64⟩
    | exact ⟨"USize", _, "Size", rfl, rfl, by decide +kernel, hId_USize⟩

private theorem emittedHelper_under {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    Under "fir_ext_U" f.name = true := by
  have hNm := (emittedHelper_name h hf).1
  obtain ⟨a, b, aTail, rfl, ha, hPos, hId⟩ := pureFixedWidthExt_first_U h
  rw [hNm]
  unfold ResidentFixedWidth.externalName
  exact under_fir_ext_U_of_prefix a b aTail ha hId hPos

private theorem residentNumeric_first_nonU {d : Name} (hd : d ∈ ResidentNumeric.externalDeclarations) :
    ∃ a b aTail c, d = .str (.str .anonymous a) b ∧ a = String.singleton c ++ aTail ∧ c ≠ 'U' ∧
      a.utf8ByteSize > 0 ∧
      (Lean.isIdFirst a.front && (a.toRawSubstring.drop 1).all Lean.isIdRest) = true ∧
      c.toNat ≤ 127 ∧ c ≠ '.' := by
  have hd' : d ∈ ResidentNumeric.externalDeclarations.toList := Array.mem_toList_iff.mpr hd
  have hList : ResidentNumeric.externalDeclarations.toList =
      [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub,
       `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] := by
    decide +kernel
  rw [hList] at hd'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨"Int", _, "nt", 'I', rfl, rfl, by decide +kernel, by decide +kernel, hId_Int, by decide +kernel, by decide +kernel⟩
    | exact ⟨"Nat", _, "at", 'N', rfl, rfl, by decide +kernel, by decide +kernel, hId_Nat, by decide +kernel, by decide +kernel⟩

private theorem residentNumeric_not_under_U :
    ((ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).all
      fun n => !Under "fir_ext_U" n) = true := by
  rw [Array.all_eq_true_iff_forall_mem]
  intro n hn
  rw [Array.mem_map] at hn
  obtain ⟨d, hd, rfl⟩ := hn
  rw [Bool.not_eq_true']
  obtain ⟨a, b, aTail, c, rfl, ha, hcNe, hPos, hId, hAsc, hDot⟩ := residentNumeric_first_nonU hd
  unfold ResidentNumeric.externalName
  exact not_under_fir_ext_U_of_prefix a b aTail c ha hcNe hId hPos hAsc hDot

private theorem residentArray_bounds_not_under_U :
    (ResidentArray.boundsFunctions.all fun h => !Under "fir_ext_U" h.name) = true := by
  rw [Array.all_eq_true_iff_forall_mem]
  intro h hh
  rw [Bool.not_eq_true']
  have hn : h.name ∈ ResidentArray.boundsFunctions.toList.map (·.name) :=
    List.mem_map_of_mem (Array.mem_toList_iff.mpr hh)
  have hList : ResidentArray.boundsFunctions.toList.map (·.name) =
      [ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!,
       ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!] := rfl
  rw [hList] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with heq | heq | heq | heq | heq | heq
  all_goals rw [heq]; exact not_under_fir_ext_U_of_prefix "Array" _ "rray" 'A' rfl (by decide) hId_Array

theorem emittedHelper_silent {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    Calls (fun _ => False) f.body := by
  have hc := helperBodyChecksOk_of_pure h hf
  simp only [helperBodyChecksOk, Bool.and_eq_true] at hc
  exact calls_false_of_isSilentList 4 f.body hc.1.1.1

theorem emittedHelper_still {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    Still f.body := by
  have hc := helperBodyChecksOk_of_pure h hf
  simp only [helperBodyChecksOk, Bool.and_eq_true] at hc
  exact still_of_isNoGlobalList 4 f.body hc.1.1.2

theorem emittedHelper_isHelper {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    isHelper f.name = true :=
  Under.helper (emittedHelper_under h hf) (by decide +kernel) residentNumeric_not_under_U

theorem emittedHelper_free {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    Free f.name :=
  Under.free (emittedHelper_under h hf) (by decide +kernel) (by decide +kernel) residentArray_bounds_not_under_U

theorem emittedHelper_nonempty {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    f.body ≠ [] := by
  have hc := helperBodyChecksOk_of_pure h hf
  simp only [helperBodyChecksOk, Bool.and_eq_true] at hc
  intro hEmpty
  simp [hEmpty] at hc

theorem emittedHelper_endsRet {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    f.body.getLast? = some .ret := by
  have hc := helperBodyChecksOk_of_pure h hf
  simp only [helperBodyChecksOk, Bool.and_eq_true] at hc
  cases hLast : f.body.getLast? with
  | none => rw [hLast] at hc; cases hc.2
  | some ins =>
    rw [hLast] at hc
    cases ins <;> first | rfl | cases hc.2

theorem emittedHelper_settled {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) :
    Settled f where
  name := (emittedHelper_free h hf).1
  calls := (emittedHelper_silent h hf).imp (fun _ x => x.elim) _
  tail := silent_open (emittedHelper_silent h hf)

theorem emittedHelper_falls (name : Name) :
    Falls [.call (.declaration name)] := by
  simp [Falls, flows, flowsOne]

theorem emittedHelper_rooted {a : Array Fir.Wasm.Function} {decl : Name} {f : Fir.Wasm.Function}
    (h : PureFixedWidthExt decl) (hf : emittedHelper decl = some f) (hMem : f ∈ a) :
    Rooted a f where
  here := ⟨f, hMem, .refl f⟩
  settled := emittedHelper_settled h hf
  calls := (emittedHelper_silent h hf).imp (fun _ x => x.elim) _
  helper := emittedHelper_isHelper h hf
  real := emittedHelper_nonempty h hf

/-! ### `Same`-invariance of `FirTalos.function` for silent `.ret`-terminated helpers -/

private theorem findFVar_congr {xs ys : List (FVarId × AbiKind)}
    (h : xs.map (fun x => (x.1, x.2.valueType)) = ys.map (fun x => (x.1, x.2.valueType)))
    (v : FVarId) :
    FirTalos.findFVar? xs v = FirTalos.findFVar? ys v := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      simp only [FirTalos.findFVar?, h.1.1, ih h.2]

private theorem abiKind_map_eq {xs ys : List (FVarId × AbiKind)}
    (h : xs.map (fun x => (x.1, x.2.valueType)) = ys.map (fun x => (x.1, x.2.valueType))) :
    xs.map (fun x => FirTalos.abiKind x.2) = ys.map (fun x => FirTalos.abiKind x.2) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      simp only [List.map_cons, FirTalos.abiKind, h.1.2]
      exact congrArg _ (ih h.2)

mutual
private theorem instructions_same_silent {sm : Fir.Wasm.Module} {f h : Fir.Wasm.Function}
    (hP : h.params = f.params) (hL : slots h.locals = slots f.locals)
    (labels : FirTalos.LabelContext) :
    ∀ p : List Instruction, Calls (fun _ => False) p →
      FirTalos.instructions sm h labels p = FirTalos.instructions sm f labels p
  | [], _ => by simp [FirTalos.instructions]
  | i :: is, hC => by
    rw [Calls] at hC
    simp only [FirTalos.instructions, instruction_same_silent hP hL labels i hC.1,
      instructions_same_silent hP hL labels is hC.2]
termination_by p => sizeOf p

private theorem instruction_same_silent {sm : Fir.Wasm.Module} {f h : Fir.Wasm.Function}
    (hP : h.params = f.params) (hL : slots h.locals = slots f.locals)
    (labels : FirTalos.LabelContext) :
    ∀ i : Instruction, CallsOne (fun _ => False) i →
      FirTalos.instruction sm h labels i = FirTalos.instruction sm f labels i
  | i, hC => by
    have hLocMap :
        (h.params.toList ++ h.locals.toList).map (fun x => (x.1, x.2.valueType)) =
        (f.params.toList ++ f.locals.toList).map (fun x => (x.1, x.2.valueType)) := by
      simp only [List.map_append, hP]
      exact congrArg _ hL
    cases i with
    | call t => cases t <;> rw [CallsOne] at hC <;> exact hC.elim
    | localGet v => simp only [FirTalos.instruction, findFVar_congr hLocMap v]
    | localGetObject v => simp only [FirTalos.instruction, findFVar_congr hLocMap v]
    | localSet v => simp only [FirTalos.instruction, findFVar_congr hLocMap v]
    | block l b =>
      rw [CallsOne] at hC
      simp only [FirTalos.instruction, instructions_same_silent hP hL (some l :: labels) b hC]
    | loop l b =>
      rw [CallsOne] at hC
      simp only [FirTalos.instruction, instructions_same_silent hP hL (some l :: labels) b hC]
    | ifElse a b =>
      rw [CallsOne] at hC
      simp only [FirTalos.instruction,
        instructions_same_silent hP hL (none :: labels) a hC.1,
        instructions_same_silent hP hL (none :: labels) b hC.2]
    | _ => simp [FirTalos.instruction]
termination_by i => sizeOf i
end

private theorem functionTerminal_of_endsRet (sm : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (hRet : f.body.getLast? = some .ret) :
    FirTalos.functionTerminal sm f = [] := by
  unfold FirTalos.functionTerminal
  dsimp only
  rw [hRet]
  cases hCheck : Fir.Wasm.checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body with
  | error _ => simp
  | ok flow => cases flow.fallthrough.isNone <;> simp

/-- Any function `h` related to a silent `.ret`-terminated helper `f` by
`HelperStays.Same f h` adapts to the exact same `Wasm.Function` as `f`. -/
theorem function_same_eq {sm : Fir.Wasm.Module} {f h : Fir.Wasm.Function}
    (hSame : Same f h) (hSilent : Calls (fun _ => False) f.body)
    (hRet : f.body.getLast? = some .ret) :
    FirTalos.function sm h = FirTalos.function sm f := by
  unfold FirTalos.function
  have hTermH := functionTerminal_of_endsRet sm h (by rw [hSame.body]; exact hRet)
  have hTermF := functionTerminal_of_endsRet sm f hRet
  have hInst := instructions_same_silent (sm := sm) hSame.params hSame.locals [] f.body hSilent
  rw [hSame.params, hSame.results, abiKind_map_eq hSame.locals, hSame.body, hInst, hTermH, hTermF]

/-! ## 2. Wasm Execution Refinement (`wp` / `TerminatesWith` / `Linking.Operation`) -/

section WasmExecution

private theorem extend_wrap_i32 (v : UInt32) :
    UInt32.ofNat ((UInt64.ofNat v.toNat).toNat % 2 ^ 32) = v := by
  apply UInt32.toNat_inj.mp
  have hLt : v.toNat < 2 ^ 32 := v.toNat_lt
  have hLt64 : v.toNat < 2 ^ 64 := by omega
  rw [UInt64.toNat_ofNat_of_lt' hLt64, Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' hLt]

private theorem one_lt_two_add : 1 < 0 + 1 + 1 := by decide

private theorem uint32_of_word32 (x : UInt32) :
    UInt32.ofNat (Word32.ofUInt32 x).value = x := by
  apply UInt32.toNat_inj.mp
  exact UInt32.toNat_ofNat_of_lt' x.toNat_lt

private theorem uint32_of_word32_bitvec (x : BitVec 32) :
    UInt32.ofNat (Word32.ofUInt32 (UInt32.ofBitVec x)).value = UInt32.ofBitVec x :=
  uint32_of_word32 (UInt32.ofBitVec x)

private theorem wp_retypeI32 {host : Type} {env : Wasm.HostEnv host} {n : Wasm.Module}
    {st : Wasm.Store host} {ps ls : List Wasm.Value} {v : UInt32}
    {Q : Wasm.Assertion host} (hPost : Q (.Return st [.i32 v])) :
    Wasm.wp n [.extendUI32, .wrapI64, .ret] Q st { params := ps, locals := ls, values := [.i32 v] } env := by
  simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, extend_wrap_i32, Wasm.wp_ret_cons]
  exact hPost

private theorem wp_ret_single {host : Type} {env : Wasm.HostEnv host} {n : Wasm.Module}
    {st : Wasm.Store host} {ps ls : List Wasm.Value} {v : Wasm.Value}
    {Q : Wasm.Assertion host} (hPost : Q (.Return st [v])) :
    Wasm.wp n [.ret] Q st { params := ps, locals := ls, values := [v] } env := by
  simp only [Wasm.wp_ret_cons]
  exact hPost

/-- General runner for a 1-arg pure function whose adapted body is `prog`. -/
private theorem terminatesWith_pure1 {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {f h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Store Unit} {arg res : Wasm.Value} {tail : List Wasm.Value}
    {prog : Wasm.Program}
    (hSame : Same f h) (hSilent : Calls (fun _ => False) f.body)
    (hRet : f.body.getLast? = some .ret)
    (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g)
    (hParams : f.params.size = 1) (hResults : f.results.size = 1) (hLocals : f.locals = #[])
    (hProg : FirTalos.instructions sm f [] f.body = .ok prog)
    (hWp : Wasm.wp n prog
      (fun c => c = .Return b [res]) b ⟨[arg], [], []⟩ {}) :
    TerminatesWith {} n idx b (arg :: tail)
      (fun final values => final = b ∧ values = res :: tail) := by
  rw [function_same_eq hSame hSilent hRet] at hAdapted
  unfold FirTalos.function at hAdapted
  rw [hProg, functionTerminal_of_endsRet sm f hRet] at hAdapted
  simp only [bind, Except.bind, pure, Except.pure, List.append_nil, Except.ok.injEq] at hAdapted
  subst g
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hFound
  have hNumP : (f.params.toList.map fun e => FirTalos.abiKind e.2).length = 1 := by
    simp [hParams]
  have hNumR : (f.results.toList.map FirTalos.abiKind).length = 1 := by
    simp [hResults]
  have hLocNil : (f.locals.toList.map fun e => FirTalos.abiKind e.2) = [] := by
    simp [hLocals]
  refine Wasm.wp.conseq (Q := fun c => c = .Return b [res]) ?_ ?_
  · intro c hc
    subst hc
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hNumP, hNumR]
  · simpa [Wasm.Function.toLocals, Wasm.Function.numParams, hNumP, hLocNil] using hWp

/-- General runner for a 2-arg pure function with 0 locals whose adapted body is `prog`. -/
private theorem terminatesWith_pure2 {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {f h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Store Unit} {arg0 arg1 res : Wasm.Value} {tail : List Wasm.Value}
    {prog : Wasm.Program}
    (hSame : Same f h) (hSilent : Calls (fun _ => False) f.body)
    (hRet : f.body.getLast? = some .ret)
    (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g)
    (hParams : f.params.size = 2) (hResults : f.results.size = 1) (hLocals : f.locals = #[])
    (hProg : FirTalos.instructions sm f [] f.body = .ok prog)
    (hWp : Wasm.wp n prog
      (fun c => c = .Return b [res]) b ⟨[arg0, arg1], [], []⟩ {}) :
    TerminatesWith {} n idx b (arg1 :: arg0 :: tail)
      (fun final values => final = b ∧ values = res :: tail) := by
  rw [function_same_eq hSame hSilent hRet] at hAdapted
  unfold FirTalos.function at hAdapted
  rw [hProg, functionTerminal_of_endsRet sm f hRet] at hAdapted
  simp only [bind, Except.bind, pure, Except.pure, List.append_nil, Except.ok.injEq] at hAdapted
  subst g
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hFound
  have hNumP : (f.params.toList.map fun e => FirTalos.abiKind e.2).length = 2 := by
    simp [hParams]
  have hNumR : (f.results.toList.map FirTalos.abiKind).length = 1 := by
    simp [hResults]
  have hLocNil : (f.locals.toList.map fun e => FirTalos.abiKind e.2) = [] := by
    simp [hLocals]
  refine Wasm.wp.conseq (Q := fun c => c = .Return b [res]) ?_ ?_
  · intro c hc
    subst hc
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hNumP, hNumR]
  · simpa [Wasm.Function.toLocals, Wasm.Function.numParams, hNumP, hLocNil] using hWp

/-- General runner for a 2-arg pure function with 1 local whose adapted body is `prog`. -/
private theorem terminatesWith_pure2_loc1 {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {f h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Store Unit} {arg0 arg1 locInit res : Wasm.Value} {tail : List Wasm.Value}
    {prog : Wasm.Program}
    (hSame : Same f h) (hSilent : Calls (fun _ => False) f.body)
    (hRet : f.body.getLast? = some .ret)
    (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g)
    (hParams : f.params.size = 2) (hResults : f.results.size = 1)
    (hLocals : (f.locals.toList.map fun e => FirTalos.abiKind e.2).map Wasm.ValueType.zero = [locInit])
    (hProg : FirTalos.instructions sm f [] f.body = .ok prog)
    (hWp : Wasm.wp n prog
      (fun c => c = .Return b [res]) b ⟨[arg0, arg1], [locInit], []⟩ {}) :
    TerminatesWith {} n idx b (arg1 :: arg0 :: tail)
      (fun final values => final = b ∧ values = res :: tail) := by
  rw [function_same_eq hSame hSilent hRet] at hAdapted
  unfold FirTalos.function at hAdapted
  rw [hProg, functionTerminal_of_endsRet sm f hRet] at hAdapted
  simp only [bind, Except.bind, pure, Except.pure, List.append_nil, Except.ok.injEq] at hAdapted
  subst g
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hFound
  have hNumP : (f.params.toList.map fun e => FirTalos.abiKind e.2).length = 2 := by
    simp [hParams]
  have hNumR : (f.results.toList.map FirTalos.abiKind).length = 1 := by
    simp [hResults]
  refine Wasm.wp.conseq (Q := fun c => c = .Return b [res]) ?_ ?_
  · intro c hc
    subst hc
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hNumP, hNumR]
  · simpa [Wasm.Function.toLocals, Wasm.Function.numParams, hNumP, hLocals] using hWp

/-! ### Decode & bit-arithmetic bridge lemmas -/

private theorem decodeWord_not_scalar {s : MemoryState} {w : Word32} {sv : ScalarValue .bits32} :
    decodeWord s w ≠ some (.scalar sv) := by
  unfold decodeWord
  split
  · intro h
    obtain ⟨n, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h
  · intro h
    obtain ⟨o, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  · intro h; cases h
  · intro h; cases h

private theorem decode_uint8 {s : MemoryState} {t : ImpureType} {u : UInt32} {c : Content} {x : UInt8}
    (hd : decode s t (.word32 (Word32.ofUInt32 u)) = some c)
    (hr : (Leaf.read c : Option UInt8) = some x) :
    x = UInt8.ofNat u.toNat := by
  cases t with
  | scalar k =>
    cases k <;> simp only [decode] at hd <;> cases hd <;> simp only [Leaf.read] at hr <;> cases hr
    rfl
  | _ =>
    cases c with
    | scalar sv => exact absurd hd decodeWord_not_scalar
    | _ => simp [Leaf.read] at hr

private theorem decode_uint16 {s : MemoryState} {t : ImpureType} {u : UInt32} {c : Content} {x : UInt16}
    (hd : decode s t (.word32 (Word32.ofUInt32 u)) = some c)
    (hr : (Leaf.read c : Option UInt16) = some x) :
    x = UInt16.ofNat u.toNat := by
  cases t with
  | scalar k =>
    cases k <;> simp only [decode] at hd <;> cases hd <;> simp only [Leaf.read] at hr <;> cases hr
    rfl
  | _ =>
    cases c with
    | scalar sv => exact absurd hd decodeWord_not_scalar
    | _ => simp [Leaf.read] at hr

private theorem decode_uint32 {s : MemoryState} {t : ImpureType} {u : UInt32} {c : Content} {x : UInt32}
    (hd : decode s t (.word32 (Word32.ofUInt32 u)) = some c)
    (hr : (Leaf.read c : Option UInt32) = some x) :
    x = u := by
  cases t with
  | scalar k =>
    cases k <;> simp only [decode] at hd <;> cases hd <;> simp only [Leaf.read] at hr <;> cases hr
    exact UInt32.ofNat_toNat
  | _ =>
    cases c with
    | scalar sv => exact absurd hd decodeWord_not_scalar
    | _ => simp [Leaf.read] at hr

private theorem decode_word {s : MemoryState} {t : ImpureType} {u : UInt32} {c : Content} {x : Word}
    (hd : decode s t (.word32 (Word32.ofUInt32 u)) = some c)
    (hr : (Leaf.read c : Option Word) = some x) :
    x = u.toBitVec := by
  cases t with
  | scalar k =>
    cases k <;> simp only [decode] at hd <;> cases hd <;> simp only [Leaf.read] at hr <;> cases hr
    exact BitVec.eq_of_toNat_eq (by simp [Word32.ofUInt32])
  | _ =>
    cases c with
    | scalar sv => exact absurd hd decodeWord_not_scalar
    | _ => simp [Leaf.read] at hr

private theorem decode_uint64 {s : MemoryState} {t : ImpureType} {u : UInt64} {c : Content} {x : UInt64}
    (hd : decode s t (.word64 u) = some c)
    (hr : (Leaf.read c : Option UInt64) = some x) :
    x = u := by
  cases t with
  | scalar k =>
    cases k <;> simp only [decode] at hd <;> cases hd
    simp only [Leaf.read] at hr; cases hr; rfl
  | _ => simp [decode] at hd

private theorem uint8_ofNat_toNat_eq {u : UInt32} (hu : u.toNat < 256) :
    (UInt8.ofNat u.toNat).toNat = u.toNat :=
  UInt8.toNat_ofNat_of_lt' hu

private theorem uint16_ofNat_toNat_eq {u : UInt32} (hu : u.toNat < 65536) :
    (UInt16.ofNat u.toNat).toNat = u.toNat :=
  UInt16.toNat_ofNat_of_lt' hu

private theorem shl1_or1_eq (u : UInt32) (hu : u.toNat < 2 ^ 31) :
    ((u <<< ((1 : UInt32) % 32)) ||| 1) = UInt32.ofNat (2 * u.toNat + 1) := by
  apply UInt32.toNat_inj.mp
  have h1 : ((1 : UInt32) % 32).toNat = 1 := rfl
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, h1, show (1 : Nat) % 32 = 1 from rfl,
    Nat.shiftLeft_eq]
  have hLt : u.toNat * 2 < 2 ^ 32 := by omega
  have hLt1 : 2 * u.toNat + 1 < UInt32.size := by unfold UInt32.size; omega
  rw [Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' hLt1]
  change (u.toNat * 2) ||| 1 = 2 * u.toNat + 1
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k' =>
    rw [Nat.testBit_or, show Nat.testBit 1 (k' + 1) = false by
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp only [Bool.or_false, Nat.testBit_succ]
    congr 1; omega

private theorem uint8_shr_eq {a b : UInt32} (ha : a.toNat < 256) (hb : b.toNat < 256) :
    a >>> ((b % 8) % 32) =
      UInt32.ofNat (UInt8.shiftRight (UInt8.ofNat a.toNat) (UInt8.ofNat b.toNat)).toNat := by
  apply UInt32.toNat_inj.mp
  have hA := uint8_ofNat_toNat_eq ha
  have hB := uint8_ofNat_toNat_eq hb
  have hMod : ((b % 8) % 32).toNat = b.toNat % 8 := by
    rw [UInt32.toNat_mod, UInt32.toNat_mod]
    change (b.toNat % 8) % 32 = b.toNat % 8
    exact Nat.mod_eq_of_lt (by omega)
  have hMod32 : (((b % 8) % 32).toNat % 32) = b.toNat % 8 := by
    rw [hMod]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_shiftRight, hMod32, Nat.shiftRight_eq_div_pow]
  have hRhs : (UInt8.shiftRight (UInt8.ofNat a.toNat) (UInt8.ofNat b.toNat)).toNat =
      a.toNat / 2 ^ (b.toNat % 8) := by
    change ((UInt8.ofNat a.toNat).toBitVec >>> ((UInt8.ofNat b.toNat).mod 8).toBitVec.toNat).toNat = _
    rw [BitVec.toNat_ushiftRight]
    have hMod8 : ((UInt8.ofNat b.toNat).mod 8).toNat = b.toNat % 8 := by
      change (UInt8.ofNat b.toNat).toNat % (8 : UInt8).toNat = _
      rw [hB]; rfl
    rw [show ((UInt8.ofNat b.toNat).mod 8).toBitVec.toNat = b.toNat % 8 from hMod8,
      show (UInt8.ofNat a.toNat).toBitVec.toNat = a.toNat from hA,
      Nat.shiftRight_eq_div_pow]
  rw [hRhs, UInt32.toNat_ofNat_of_lt' (by
    have := Nat.div_le_self a.toNat (2 ^ (b.toNat % 8)); unfold UInt32.size; omega)]

private theorem uint16_shr_eq {a b : UInt32} (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    a >>> ((b % 16) % 32) =
      UInt32.ofNat (UInt16.shiftRight (UInt16.ofNat a.toNat) (UInt16.ofNat b.toNat)).toNat := by
  apply UInt32.toNat_inj.mp
  have hA := uint16_ofNat_toNat_eq ha
  have hB := uint16_ofNat_toNat_eq hb
  have hMod : ((b % 16) % 32).toNat = b.toNat % 16 := by
    rw [UInt32.toNat_mod, UInt32.toNat_mod]
    change (b.toNat % 16) % 32 = b.toNat % 16
    exact Nat.mod_eq_of_lt (by omega)
  have hMod32 : (((b % 16) % 32).toNat % 32) = b.toNat % 16 := by
    rw [hMod]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_shiftRight, hMod32, Nat.shiftRight_eq_div_pow]
  have hRhs : (UInt16.shiftRight (UInt16.ofNat a.toNat) (UInt16.ofNat b.toNat)).toNat =
      a.toNat / 2 ^ (b.toNat % 16) := by
    change ((UInt16.ofNat a.toNat).toBitVec >>> ((UInt16.ofNat b.toNat).mod 16).toBitVec.toNat).toNat = _
    rw [BitVec.toNat_ushiftRight]
    have hMod16 : ((UInt16.ofNat b.toNat).mod 16).toNat = b.toNat % 16 := by
      change (UInt16.ofNat b.toNat).toNat % (16 : UInt16).toNat = _
      rw [hB]; rfl
    rw [show ((UInt16.ofNat b.toNat).mod 16).toBitVec.toNat = b.toNat % 16 from hMod16,
      show (UInt16.ofNat a.toNat).toBitVec.toNat = a.toNat from hA,
      Nat.shiftRight_eq_div_pow]
  rw [hRhs, UInt32.toNat_ofNat_of_lt' (by
    have := Nat.div_le_self a.toNat (2 ^ (b.toNat % 16)); unfold UInt32.size; omega)]

private theorem uint16_shl_eq {a b : UInt32} (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    (0xffff : UInt32) &&& (a <<< ((b % 16) % 32)) =
      UInt32.ofNat (UInt16.shiftLeft (UInt16.ofNat a.toNat) (UInt16.ofNat b.toNat)).toNat := by
  apply UInt32.toNat_inj.mp
  have hA := uint16_ofNat_toNat_eq ha
  have hB := uint16_ofNat_toNat_eq hb
  have hMod : ((b % 16) % 32).toNat = b.toNat % 16 := by
    rw [UInt32.toNat_mod, UInt32.toNat_mod]
    change (b.toNat % 16) % 32 = b.toNat % 16
    exact Nat.mod_eq_of_lt (by omega)
  have hMod32 : (((b % 16) % 32).toNat % 32) = b.toNat % 16 := by
    rw [hMod]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_and, Nat.and_comm, show (0xffff : UInt32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_shiftLeft, hMod32, Nat.shiftLeft_eq]
  have hModMod : (a.toNat * 2 ^ (b.toNat % 16)) % 2 ^ 32 % 2 ^ 16 =
      (a.toNat * 2 ^ (b.toNat % 16)) % 2 ^ 16 := by
    have hDiv : 2 ^ 16 ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by decide)
    exact Nat.mod_mod_of_dvd _ hDiv
  rw [hModMod]
  have hRhs : (UInt16.shiftLeft (UInt16.ofNat a.toNat) (UInt16.ofNat b.toNat)).toNat =
      (a.toNat * 2 ^ (b.toNat % 16)) % 2 ^ 16 := by
    change ((UInt16.ofNat a.toNat).toBitVec <<< ((UInt16.ofNat b.toNat).mod 16).toBitVec.toNat).toNat = _
    rw [BitVec.toNat_shiftLeft]
    have hMod16 : ((UInt16.ofNat b.toNat).mod 16).toNat = b.toNat % 16 := by
      change (UInt16.ofNat b.toNat).toNat % (16 : UInt16).toNat = _
      rw [hB]; rfl
    rw [show ((UInt16.ofNat b.toNat).mod 16).toBitVec.toNat = b.toNat % 16 from hMod16,
      show (UInt16.ofNat a.toNat).toBitVec.toNat = a.toNat from hA,
      Nat.shiftLeft_eq]
  rw [hRhs, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem uint32_shl_eq (a b : UInt32) :
    a <<< (b % 32) = UInt32.shiftLeft a b := by
  apply UInt32.toNat_inj.mp
  change (a <<< (b % 32)).toNat = (a.toBitVec <<< (b.mod 32).toBitVec.toNat).toNat
  rw [UInt32.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  have hMod : (b % 32).toNat % 32 = b.toNat % 32 := by
    rw [UInt32.toNat_mod]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hMod' : (b.mod 32).toBitVec.toNat = b.toNat % 32 := by
    change b.toNat % (32 : UInt32).toNat = _; rfl
  rw [hMod, hMod']; rfl

private theorem uint32_shr_eq (a b : UInt32) :
    a >>> (b % 32) = UInt32.shiftRight a b := by
  apply UInt32.toNat_inj.mp
  change (a >>> (b % 32)).toNat = (a.toBitVec >>> (b.mod 32).toBitVec.toNat).toNat
  rw [UInt32.toNat_shiftRight, BitVec.toNat_ushiftRight]
  have hMod : (b % 32).toNat % 32 = b.toNat % 32 := by
    rw [UInt32.toNat_mod]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hMod' : (b.mod 32).toBitVec.toNat = b.toNat % 32 := by
    change b.toNat % (32 : UInt32).toNat = _; rfl
  rw [hMod, hMod']; rfl

private theorem uint64_shl_eq (a b : UInt64) :
    a <<< (b % 64) = UInt64.shiftLeft a b := by
  apply UInt64.toNat_inj.mp
  change (a <<< (b % 64)).toNat = (a.toBitVec <<< (b.mod 64).toBitVec.toNat).toNat
  rw [UInt64.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  have hMod : (b % 64).toNat % 64 = b.toNat % 64 := by
    rw [UInt64.toNat_mod]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hMod' : (b.mod 64).toBitVec.toNat = b.toNat % 64 := by
    change b.toNat % (64 : UInt64).toNat = _; rfl
  rw [hMod, hMod']; rfl

private theorem uint64_shr_eq (a b : UInt64) :
    a >>> (b % 64) = UInt64.shiftRight a b := by
  apply UInt64.toNat_inj.mp
  change (a >>> (b % 64)).toNat = (a.toBitVec >>> (b.mod 64).toBitVec.toNat).toNat
  rw [UInt64.toNat_shiftRight, BitVec.toNat_ushiftRight]
  have hMod : (b % 64).toNat % 64 = b.toNat % 64 := by
    rw [UInt64.toNat_mod]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hMod' : (b.mod 64).toBitVec.toNat = b.toNat % 64 := by
    change b.toNat % (64 : UInt64).toNat = _; rfl
  rw [hMod, hMod']; rfl

private theorem uint64_complement_eq (a : UInt64) :
    a ^^^ 0xffffffffffffffff = UInt64.complement a := by
  apply UInt64.toNat_inj.mp
  change (a.toBitVec ^^^ BitVec.allOnes 64).toNat = (~~~a.toBitVec).toNat
  rw [BitVec.xor_allOnes]

private theorem usize_complement_eq (a : UInt32) :
    a ^^^ 0xffffffff = UInt32.ofBitVec (~~~a.toBitVec) := by
  apply UInt32.toNat_inj.mp
  change (a.toBitVec ^^^ BitVec.allOnes 32).toNat = (~~~a.toBitVec).toNat
  rw [BitVec.xor_allOnes]

private theorem uint64_mod_zero (a : UInt64) : UInt64.mod a 0 = a := by
  apply UInt64.toNat_inj.mp
  change a.toNat % 0 = a.toNat
  exact Nat.mod_zero a.toNat

private theorem uint32_mod_zero (a : UInt32) :
    UInt32.ofBitVec (a.toBitVec % (0 : UInt32).toBitVec) = a := by
  apply UInt32.toNat_inj.mp
  change a.toNat % 0 = a.toNat
  exact Nat.mod_zero a.toNat

private theorem uint32_and_ff (a : UInt32) :
    (0xff : UInt32) &&& a = UInt32.ofNat (UInt8.ofNat a.toNat).toNat := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, Nat.and_comm, show (0xff : UInt32).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_ofNat',
    UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem uint32_and_ffff (a : UInt32) :
    (0xffff : UInt32) &&& a = UInt32.ofNat (UInt16.ofNat a.toNat).toNat := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, Nat.and_comm, show (0xffff : UInt32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, UInt16.toNat_ofNat',
    UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem uint64_wrap_and_ff (a : UInt64) :
    (0xff : UInt32) &&& UInt32.ofNat (a.toNat % 2 ^ 32) =
      UInt32.ofNat a.toUInt8.toNat := by
  apply UInt32.toNat_inj.mp
  have hLt32 : a.toNat % 2 ^ 32 < UInt32.size := Nat.mod_lt _ (by decide)
  rw [UInt32.toNat_and, Nat.and_comm, show (0xff : UInt32).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,
    UInt32.toNat_ofNat_of_lt' hLt32,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 8 ≤ 32)),
    UInt64.toNat_toUInt8,
    UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem uint64_wrap_and_ffff (a : UInt64) :
    (0xffff : UInt32) &&& UInt32.ofNat (a.toNat % 2 ^ 32) =
      UInt32.ofNat a.toUInt16.toNat := by
  apply UInt32.toNat_inj.mp
  have hLt32 : a.toNat % 2 ^ 32 < UInt32.size := Nat.mod_lt _ (by decide)
  rw [UInt32.toNat_and, Nat.and_comm, show (0xffff : UInt32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,
    UInt32.toNat_ofNat_of_lt' hLt32,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 16 ≤ 32)),
    UInt64.toNat_toUInt16,
    UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem uint32_and_allOnes (a : UInt32) : (0xffffffff : UInt32) &&& a = a := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, Nat.and_comm, show (0xffffffff : UInt32).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt a.toNat_lt]

private theorem uint8_and_eq {a b : UInt32} (ha : a.toNat < 256) (hb : b.toNat < 256) :
    b &&& a = UInt32.ofNat (UInt8.land (UInt8.ofNat a.toNat) (UInt8.ofNat b.toNat)).toNat := by
  apply UInt32.toNat_inj.mp
  have hA := uint8_ofNat_toNat_eq ha
  have hB := uint8_ofNat_toNat_eq hb
  rw [UInt32.toNat_and, Nat.and_comm]
  change a.toNat &&& b.toNat = (UInt32.ofNat ((UInt8.ofNat a.toNat).toNat &&& (UInt8.ofNat b.toNat).toNat)).toNat
  rw [hA, hB, UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt Nat.and_le_left (by unfold UInt32.size; omega))]

private theorem uint8_or_eq {a b : UInt32} (ha : a.toNat < 256) (hb : b.toNat < 256) :
    a ||| b = UInt32.ofNat (UInt8.lor (UInt8.ofNat a.toNat) (UInt8.ofNat b.toNat)).toNat := by
  apply UInt32.toNat_inj.mp
  have hA := uint8_ofNat_toNat_eq ha
  have hB := uint8_ofNat_toNat_eq hb
  rw [UInt32.toNat_or]
  change a.toNat ||| b.toNat = (UInt32.ofNat ((UInt8.ofNat a.toNat).toNat ||| (UInt8.ofNat b.toNat).toNat)).toNat
  rw [hA, hB, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.or_lt_two_pow (n := 8) ha hb) (by decide))]

private theorem uint16_and_eq {a b : UInt32} (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    b &&& a = UInt32.ofNat (UInt16.land (UInt16.ofNat a.toNat) (UInt16.ofNat b.toNat)).toNat := by
  apply UInt32.toNat_inj.mp
  have hA := uint16_ofNat_toNat_eq ha
  have hB := uint16_ofNat_toNat_eq hb
  rw [UInt32.toNat_and, Nat.and_comm]
  change a.toNat &&& b.toNat = (UInt32.ofNat ((UInt16.ofNat a.toNat).toNat &&& (UInt16.ofNat b.toNat).toNat)).toNat
  rw [hA, hB, UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt Nat.and_le_left (by unfold UInt32.size; omega))]

private theorem uint16_or_eq {a b : UInt32} (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    a ||| b = UInt32.ofNat (UInt16.lor (UInt16.ofNat a.toNat) (UInt16.ofNat b.toNat)).toNat := by
  apply UInt32.toNat_inj.mp
  have hA := uint16_ofNat_toNat_eq ha
  have hB := uint16_ofNat_toNat_eq hb
  rw [UInt32.toNat_or]
  change a.toNat ||| b.toNat = (UInt32.ofNat ((UInt16.ofNat a.toNat).toNat ||| (UInt16.ofNat b.toNat).toNat)).toNat
  rw [hA, hB, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.or_lt_two_pow (n := 16) ha hb) (by decide))]

private theorem uint16_xor_eq {a b : UInt32} (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    a ^^^ b = UInt32.ofNat (UInt16.xor (UInt16.ofNat a.toNat) (UInt16.ofNat b.toNat)).toNat := by
  apply UInt32.toNat_inj.mp
  have hA := uint16_ofNat_toNat_eq ha
  have hB := uint16_ofNat_toNat_eq hb
  rw [UInt32.toNat_xor]
  change a.toNat ^^^ b.toNat = (UInt32.ofNat ((UInt16.ofNat a.toNat).toNat ^^^ (UInt16.ofNat b.toNat).toNat)).toNat
  rw [hA, hB, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.xor_lt_two_pow (n := 16) ha hb) (by decide))]

def uint8PureDecls : Array Name := #[
  `UInt8.toBitVec, `UInt8.toNat, `UInt8.toUInt32, `UInt8.toUInt64, `UInt8.toUSize,
  `UInt8.decEq, `UInt8.decLt, `UInt8.decLe, `UInt8.shiftRight, `UInt8.land, `UInt8.lor]

def uint16PureDecls : Array Name := #[
  `UInt16.shiftRight, `UInt16.toUInt8, `UInt16.toNat, `UInt16.toUInt32,
  `UInt16.toUInt64, `UInt16.decLt, `UInt16.land, `UInt16.xor, `UInt16.shiftLeft, `UInt16.lor]

/-- Canonical upper-bit precondition on physical Wasm arguments:
- `UInt8.*` arguments must lie in `[0, 256)`.
- `UInt16.*` arguments must lie in `[0, 65536)`.
- All 40 `UInt32.*`, `UInt64.*`, and `USize.*` declarations require `True`
  (no restriction at all on 32-bit/64-bit physical lanes). -/
def CanonicalArgs (decl : Name) (args : List Wasm.Value) : Prop :=
  if uint8PureDecls.contains decl then
    ∀ u, Wasm.Value.i32 u ∈ args → u.toNat < 256
  else if uint16PureDecls.contains decl then
    ∀ u, Wasm.Value.i32 u ∈ args → u.toNat < 65536
  else
    True

/-- The **40 full-width pure scalar declarations** (`UInt32` ×14, `UInt64` ×15,
`USize` ×11). Because 32-bit and 64-bit physical lanes carry no unused upper
bits, `CanonicalArgs` is unconditionally `True` on arbitrary Wasm operand
stacks, so every declaration in `FullWidthFixedWidthExt` satisfies
`FirTalos.Linking.ScalarHelperOperation` directly with zero extra stack
preconditions.

(By contrast, `PrimitiveHost.decode` truncates arbitrary `Word32` values via
`UInt8.ofNat`/`UInt16.ofNat` while `ResidentFixedWidth` relies on the compiler's
canonical `< 256` / `< 65536` invariant on narrow lanes; for example on
non-canonical `Wasm.Value.i32 256`, `UInt8.toUInt32` returns `0` in `leafHost`
vs `256` in Wasm. All 61 declarations are proved under `CanonicalArgs`, which
holds for every `SpecValueRel`-encoded value.) -/
def FullWidthFixedWidthExt (decl : Name) : Prop :=
  PureFixedWidthExt decl ∧ uint8PureDecls.contains decl = false ∧ uint16PureDecls.contains decl = false

theorem fullWidth_pure {decl : Name} (h : FullWidthFixedWidthExt decl) : PureFixedWidthExt decl := h.1

theorem fullWidth_canonicalArgs {decl : Name} (h : FullWidthFixedWidthExt decl)
    (args : List Wasm.Value) : CanonicalArgs decl args := by
  unfold CanonicalArgs
  rw [h.2.1, h.2.2]
  trivial

private theorem canonical_uint8 {decl : Name} {args : List Wasm.Value} {u : UInt32}
    (hCan : CanonicalArgs decl args) (hMem : Wasm.Value.i32 u ∈ args)
    (hIn : uint8PureDecls.contains decl = true := by decide +kernel) :
    u.toNat < 256 := by
  unfold CanonicalArgs at hCan
  rw [hIn] at hCan
  exact hCan u hMem

private theorem canonical_uint16 {decl : Name} {args : List Wasm.Value} {u : UInt32}
    (hCan : CanonicalArgs decl args) (hMem : Wasm.Value.i32 u ∈ args)
    (hNot8 : uint8PureDecls.contains decl = false := by decide +kernel)
    (hIn : uint16PureDecls.contains decl = true := by decide +kernel) :
    u.toNat < 65536 := by
  unfold CanonicalArgs at hCan
  rw [hNot8, hIn] at hCan
  exact hCan u hMem

/-- Every `SpecValueRel`-related physical encoding of a `UInt8` scalar is canonical (`< 256`). -/
theorem canonical_of_specValueRel_uint8 {am : AddrMap} {cv : ConcreteValue} {v : UInt8}
    (h : SpecValueRel am cv (.scalar (.uint8 v))) :
    physicalOfLane cv.toLaneValue = .i32 (UInt32.ofNat v.toNat) ∧ (UInt32.ofNat v.toNat).toNat < 256 := by
  cases h
  refine ⟨rfl, ?_⟩
  rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_trans v.toNat_lt (by decide))]
  exact v.toNat_lt

/-- Every `SpecValueRel`-related physical encoding of a `UInt16` scalar is canonical (`< 65536`). -/
theorem canonical_of_specValueRel_uint16 {am : AddrMap} {cv : ConcreteValue} {v : UInt16}
    (h : SpecValueRel am cv (.scalar (.uint16 v))) :
    physicalOfLane cv.toLaneValue = .i32 (UInt32.ofNat v.toNat) ∧ (UInt32.ofNat v.toNat).toNat < 65536 := by
  cases h
  refine ⟨rfl, ?_⟩
  rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_trans v.toNat_lt (by decide))]
  exact v.toNat_lt

private theorem decodeLanes_one {k : AbiKind} {args : List Wasm.Value} {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 [k] args = .ok lanes) :
    ∃ a x, args = [a] ∧ lanes = [x] ∧ decodePhysicalLane k a = .ok x := by
  cases args with
  | nil => simp [decodePhysicalLanes] at h
  | cons a rest =>
    cases rest with
    | cons _ _ =>
      simp only [decodePhysicalLanes] at h
      cases h1 : decodePhysicalLane k a with
      | ok _ => simp [h1, bind, Except.bind] at h
      | error e => cases e <;> simp [h1, bind, Except.bind] at h
    | nil =>
      obtain ⟨x, hx, hdec⟩ := FirTalos.DecrementPass.lanes_one h
      exact ⟨a, x, rfl, hx, hdec⟩

private theorem decodeLanes_two {k l : AbiKind} {args : List Wasm.Value} {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 [k, l] args = .ok lanes) :
    ∃ a b x y, args = [a, b] ∧ lanes = [x, y] ∧
      decodePhysicalLane k a = .ok x ∧ decodePhysicalLane l b = .ok y := by
  cases args with
  | nil => simp [decodePhysicalLanes] at h
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [decodePhysicalLanes] at h
      cases h1 : decodePhysicalLane k a with
      | ok _ => simp [h1, bind, Except.bind] at h
      | error e => cases e <;> simp [h1, bind, Except.bind] at h
    | cons b rest2 =>
      cases rest2 with
      | cons _ _ =>
        simp only [decodePhysicalLanes] at h
        cases h1 : decodePhysicalLane k a with
        | error e => cases e <;> simp [h1, bind, Except.bind] at h
        | ok _ =>
          cases h2 : decodePhysicalLane l b with
          | ok _ => simp [h1, h2, bind, Except.bind] at h
          | error e => cases e <;> simp [h1, h2, bind, Except.bind] at h
      | nil =>
        obtain ⟨x, y, hxy, hda, hdb⟩ := FirTalos.DecrementPass.lanes_two h
        exact ⟨a, b, x, y, rfl, hxy, hda, hdb⟩

private theorem decodeLane_i32 {k : AbiKind} {a : Wasm.Value} {x : LaneValue}
    (hk : k.valueType = .i32) (h : decodePhysicalLane k a = .ok x) :
    ∃ u : UInt32, a = .i32 u ∧ x = .word32 (Word32.ofUInt32 u) := by
  unfold decodePhysicalLane at h
  rw [hk] at h
  cases a with
  | i32 u => cases h; exact ⟨u, rfl, rfl⟩
  | _ => cases h

private theorem decodeLane_i64 {k : AbiKind} {a : Wasm.Value} {x : LaneValue}
    (hk : k.valueType = .i64) (h : decodePhysicalLane k a = .ok x) :
    ∃ u : UInt64, a = .i64 u ∧ x = .word64 u := by
  unfold decodePhysicalLane at h
  rw [hk] at h
  cases a with
  | i64 u => cases h; exact ⟨u, rfl, rfl⟩
  | _ => cases h

private theorem valueType_eq_of_beq {a b : Fir.Wasm.ValueType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem valueTypeList_eq_of_beq :
    ∀ {xs ys : List Fir.Wasm.ValueType}, (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [BEq.beq, List.beq, Bool.and_eq_true] at h
    rw [valueType_eq_of_beq h.1, valueTypeList_eq_of_beq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem decodeLanes_i32_1 {ks : List AbiKind} {args : List Wasm.Value}
    {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 ks args = .ok lanes)
    (hKsB : (ks.map AbiKind.valueType == [.i32]) = true := by decide +kernel) :
    ∃ u : UInt32, args = [.i32 u] ∧ lanes = [.word32 (Word32.ofUInt32 u)] := by
  have hKs := valueTypeList_eq_of_beq hKsB
  cases ks with
  | nil => simp at hKs
  | cons k rest =>
    cases rest with
    | cons _ _ => simp at hKs
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hKs
      obtain ⟨a, x, rfl, rfl, hda⟩ := decodeLanes_one h
      obtain ⟨u, rfl, rfl⟩ := decodeLane_i32 hKs.1 hda
      exact ⟨u, rfl, rfl⟩

private theorem decodeLanes_i64_1 {ks : List AbiKind} {args : List Wasm.Value}
    {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 ks args = .ok lanes)
    (hKsB : (ks.map AbiKind.valueType == [.i64]) = true := by decide +kernel) :
    ∃ u : UInt64, args = [.i64 u] ∧ lanes = [.word64 u] := by
  have hKs := valueTypeList_eq_of_beq hKsB
  cases ks with
  | nil => simp at hKs
  | cons k rest =>
    cases rest with
    | cons _ _ => simp at hKs
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hKs
      obtain ⟨a, x, rfl, rfl, hda⟩ := decodeLanes_one h
      obtain ⟨u, rfl, rfl⟩ := decodeLane_i64 hKs.1 hda
      exact ⟨u, rfl, rfl⟩

private theorem decodeLanes_i32_2 {ks : List AbiKind} {args : List Wasm.Value}
    {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 ks args = .ok lanes)
    (hKsB : (ks.map AbiKind.valueType == [.i32, .i32]) = true := by decide +kernel) :
    ∃ ua ub : UInt32, args = [.i32 ua, .i32 ub] ∧
      lanes = [.word32 (Word32.ofUInt32 ua), .word32 (Word32.ofUInt32 ub)] := by
  have hKs := valueTypeList_eq_of_beq hKsB
  cases ks with
  | nil => simp at hKs
  | cons k rest =>
    cases rest with
    | nil => simp at hKs
    | cons l rest2 =>
      cases rest2 with
      | cons _ _ => simp at hKs
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hKs
        obtain ⟨a, b0, x, y, rfl, rfl, hda, hdb⟩ := decodeLanes_two h
        obtain ⟨ua, rfl, rfl⟩ := decodeLane_i32 hKs.1 hda
        obtain ⟨ub, rfl, rfl⟩ := decodeLane_i32 hKs.2.1 hdb
        exact ⟨ua, ub, rfl, rfl⟩

private theorem decodeLanes_i64_2 {ks : List AbiKind} {args : List Wasm.Value}
    {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 ks args = .ok lanes)
    (hKsB : (ks.map AbiKind.valueType == [.i64, .i64]) = true := by decide +kernel) :
    ∃ ua ub : UInt64, args = [.i64 ua, .i64 ub] ∧
      lanes = [.word64 ua, .word64 ub] := by
  have hKs := valueTypeList_eq_of_beq hKsB
  cases ks with
  | nil => simp at hKs
  | cons k rest =>
    cases rest with
    | nil => simp at hKs
    | cons l rest2 =>
      cases rest2 with
      | cons _ _ => simp at hKs
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hKs
        obtain ⟨a, b0, x, y, rfl, rfl, hda, hdb⟩ := decodeLanes_two h
        obtain ⟨ua, rfl, rfl⟩ := decodeLane_i64 hKs.1 hda
        obtain ⟨ub, rfl, rfl⟩ := decodeLane_i64 hKs.2.1 hdb
        exact ⟨ua, ub, rfl, rfl⟩

private theorem answer_scalar_inv {s h : MemoryState} {w n : Nat} {sv : ScalarValue .bits32}
    {v : ConcreteValue} {o : Option Observed}
    (ha : answer s w (.scalar sv) = .ok v h n o) :
    v = lane sv ∧ h = s ∧ n = w ∧ o = none := by
  cases ha; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem answer_tagged_inv {s h : MemoryState} {w n m : Nat}
    {hm : m ≤ WordSize.bits32.maxTaggedPayload}
    {v : ConcreteValue} {o : Option Observed}
    (ha : answer s w (.tagged m hm) = .ok v h n o) :
    v = .word32 (Word32.encodeImmediate m hm) ∧ h = s ∧ n = w ∧ o = none := by
  cases ha; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Expected parameter signature for every `PureFixedWidthExt` declaration,
matching `ResidentFixedWidth.expectedSignature?` / `ResidentUSize.expectedSignature?`. -/
def pureExpectedParams (decl : Name) : Option (Array AbiKind) :=
  (ResidentFixedWidth.expectedSignature? decl <|> ResidentUSize.expectedSignature? decl).map
    (·.params)

/-- Pure external-call specification: successful non-panicCore external calls of `name`
apply `run` to decoded argument contents and return `answer`'s exact value, heap, and
world. -/
def PureFollows (E : ConcreteExternalImpl) (name : Name)
    (run : List Content → Option Content) : Prop :=
  ∀ {q : ConcreteExternalRequest} {rt : ConcreteRuntimeState} {a : ConcreteExternalResponse},
    q.name = name → q.isPanicCore = false → E.call q rt = .ok a →
    ∃ (types : List ImpureType) (cs : List Content) (c : Content) (v : ConcreteValue)
      (h : MemoryState) (n : Nat) (o : Option Observed),
      (types.zip (q.args.map ConcreteValue.ofLaneValue).toList).mapM
        (fun x => decode rt.heap x.1 x.2) = some cs ∧
      run cs = some c ∧
      answer rt.heap rt.world c = .ok v h n o ∧
      a.value = v.toLaneValue ∧ a.heap = h ∧ a.world = n

/-- Any host built from `leafHost md table` satisfies `PureFollows`. -/
theorem table_pureFollows {md : Spec.Module}
    {table : Name → List Content → Option Content} {oracle : TargetOracle}
    {name : Name} (uses : oracle name = leafHost md table name) :
    PureFollows (externalImplOfOracle oracle) name (table name) := by
  intro q rt a eq _ h
  subst eq
  simp only [externalImplOfOracle, ExternalOracleReply, uses] at h
  split at h
  · next v heap world o reply =>
    cases h
    unfold leafHost at reply
    split at reply
    · cases reply
    · next d found =>
      split at reply
      · split at reply
        · cases reply
        · next c ran =>
          split at reply
          · obtain ⟨cs, args, run⟩ := Option.bind_eq_some_iff.mp ran
            refine ⟨d.params.toList.map paramType, cs, c, v, heap, world, o, ?_, run, reply, rfl, rfl, rfl⟩
            unfold contentsAt at args
            rw [← args, List.zip_map_left, List.mapM_map]
            rfl
          · cases reply
      · cases reply
  all_goals cases h

/-- The full production `tableHost md` (combined with any public host `pub`)
satisfies `PureFollows` for every private `PureFixedWidthExt` declaration. -/
theorem tableHost_pureFollows (md : Spec.Module) (pub : TargetOracle) {decl : Name}
    (hPure : PureFixedWidthExt decl) (hPriv : (md.metaOf decl).publicIO = false)
    {run : List Content → Option Content} (hRun : leafTable decl = some run) :
    PureFollows (externalImplOfOracle (besidePublic md (tableHost md) pub)) decl run := by
  have hNotArr : isArrayRead decl = false := by
    refine pureFixedWidthExt_cases (P := fun d => isArrayRead d = false) hPure
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  have hUses : besidePublic md (tableHost md) pub decl = leafHost md scalarTable decl := by
    funext args s w
    simp [besidePublic, hPriv, tableHost, hNotArr]
  have hTab : scalarTable decl = run := by
    funext cs
    simp [scalarTable, hRun]
  rw [← hTab]
  exact fun _ _ _ eq hp h => table_pureFollows hUses eq hp h

open private retypeI32Result retypeI64Result retypedI32Function retypedI64Function
  boundedToNat32Function widenI32Function extendI32Function decisionI32Function
  binaryI32Function binaryI64Function narrowUInt32Function narrowUInt64Function
  valueParam leftParam rightParam raw64Local from Fir.Wasm.Emit.ResidentFixedWidth in
local macro "adapt_fw_fixed" : tactic => `(tactic| (
  simp [ResidentFixedWidth.uint8ToBitVecFunction, ResidentFixedWidth.uint8ToNatFunction,
    ResidentFixedWidth.uint8ToUInt32Function, ResidentFixedWidth.uint8ToUInt64Function,
    ResidentFixedWidth.uint8ToUSizeFunction, ResidentFixedWidth.uint8DecEqFunction,
    ResidentFixedWidth.uint8DecLtFunction, ResidentFixedWidth.uint8DecLeFunction,
    ResidentFixedWidth.uint8ShiftRightFunction, ResidentFixedWidth.uint8LandFunction,
    ResidentFixedWidth.uint8LorFunction, ResidentFixedWidth.shiftRightFunction,
    ResidentFixedWidth.toUInt8Function, ResidentFixedWidth.uint16ToNatFunction,
    ResidentFixedWidth.uint16ToUInt32Function, ResidentFixedWidth.uint16ToUInt64Function,
    ResidentFixedWidth.uint16DecLtFunction, ResidentFixedWidth.landFunction,
    ResidentFixedWidth.xorFunction, ResidentFixedWidth.shiftLeftFunction,
    ResidentFixedWidth.lorFunction, ResidentFixedWidth.uint32ToUInt8Function,
    ResidentFixedWidth.uint32ToUInt16Function, ResidentFixedWidth.uint32ToUInt64Function,
    ResidentFixedWidth.uint32ToUSizeFunction, ResidentFixedWidth.uint32AddFunction,
    ResidentFixedWidth.uint32SubFunction, ResidentFixedWidth.uint32LandFunction,
    ResidentFixedWidth.uint32XorFunction, ResidentFixedWidth.uint32ShiftRightFunction,
    ResidentFixedWidth.uint32DecLtFunction, ResidentFixedWidth.uint32DecLeFunction,
    ResidentFixedWidth.uint32ShiftLeftFunction, ResidentFixedWidth.uint32LorFunction,
    ResidentFixedWidth.uint32MulFunction, ResidentFixedWidth.uint64ToUInt8Function,
    ResidentFixedWidth.uint64ToUInt16Function, ResidentFixedWidth.uint64ToUSizeFunction,
    ResidentFixedWidth.uint64ShiftLeftFunction, ResidentFixedWidth.uint64ShiftRightFunction,
    ResidentFixedWidth.uint64DecEqFunction, ResidentFixedWidth.uint64AddFunction,
    ResidentFixedWidth.uint64SubFunction, ResidentFixedWidth.uint64LandFunction,
    ResidentFixedWidth.uint64LorFunction, ResidentFixedWidth.uint64XorFunction,
    ResidentFixedWidth.uint64ComplementFunction, ResidentFixedWidth.uint64DecLtFunction,
    ResidentFixedWidth.uint64MulFunction, ResidentFixedWidth.uint64ModFunction,
    retypeI32Result, retypeI64Result, retypedI32Function, retypedI64Function,
    boundedToNat32Function, widenI32Function, extendI32Function, decisionI32Function,
    binaryI32Function, binaryI64Function, narrowUInt32Function, narrowUInt64Function,
    valueParam, leftParam, rightParam, raw64Local,
    FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
    Bind.bind, Except.bind, pure, Except.pure]; rfl))

open private retypeUInt8 retypeUSize retypeUInt32 binaryFunction decisionFunction
  valueParam leftParam rightParam raw32Local from Fir.Wasm.Emit.ResidentUSize in
local macro "adapt_fw_usize" : tactic => `(tactic| (
  simp [ResidentUSize.decLtFunction, ResidentUSize.addFunction, ResidentUSize.subFunction,
    ResidentUSize.toUInt32Function, ResidentUSize.landFunction, ResidentUSize.shiftLeftFunction,
    ResidentUSize.decLeFunction, ResidentUSize.decEqFunction, ResidentUSize.complementFunction,
    ResidentUSize.shiftRightFunction, ResidentUSize.modFunction,
    retypeUInt8, retypeUSize, retypeUInt32, binaryFunction, decisionFunction,
    valueParam, leftParam, rightParam, raw32Local,
    FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
    Bind.bind, Except.bind, pure, Except.pure]; rfl))

local macro "adapt_fw" : tactic => `(tactic| (first | adapt_fw_fixed | adapt_fw_usize))

private theorem fixedWidth_runs_leafTable_aux {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx : Nat} (decl : Name) (hPure : PureFixedWidthExt decl) :
    ∀ {f h : Fir.Wasm.Function} {g : Wasm.Function}
      {s s' : MemoryState} {w w' : Nat} {b : Store Unit}
      {args tail : List Wasm.Value} {lanes : List LaneValue} {types : List ImpureType}
      {cs : List Content} {c : Content} {v : ConcreteValue} {obs : Option Observed}
      {run : List Content → Option Content},
      emittedHelper decl = some f → Same f h → FirTalos.function sm h = .ok g →
      n.imports[idx]? = none → n.funcs[idx - n.imports.length]? = some g →
      leafTable decl = some run →
      decodePhysicalLanes 0 (f.params.map (·.2)).toList args = .ok lanes →
      CanonicalArgs decl args →
      (types.zip (lanes.map ConcreteValue.ofLaneValue)).mapM
        (fun x => decode s x.1 x.2) = some cs →
      run cs = some c → answer s w c = .ok v s' w' obs →
      Calls (fun _ => False) f.body → f.body.getLast? = some .ret →
      s' = s ∧ w' = w ∧ obs = none ∧
      TerminatesWith {} n idx b (args.reverse ++ tail)
        (fun final values => final = b ∧ values = physicalOfLane v.toLaneValue :: tail) := by
  refine pureFixedWidthExt_cases
    (P := fun decl => ∀ {f h : Fir.Wasm.Function} {g : Wasm.Function}
      {s s' : MemoryState} {w w' : Nat} {b : Store Unit}
      {args tail : List Wasm.Value} {lanes : List LaneValue} {types : List ImpureType}
      {cs : List Content} {c : Content} {v : ConcreteValue} {obs : Option Observed}
      {run : List Content → Option Content},
      emittedHelper decl = some f → Same f h → FirTalos.function sm h = .ok g →
      n.imports[idx]? = none → n.funcs[idx - n.imports.length]? = some g →
      leafTable decl = some run →
      decodePhysicalLanes 0 (f.params.map (·.2)).toList args = .ok lanes →
      CanonicalArgs decl args →
      (types.zip (lanes.map ConcreteValue.ofLaneValue)).mapM
        (fun x => decode s x.1 x.2) = some cs →
      run cs = some c → answer s w c = .ok v s' w' obs →
      Calls (fun _ => False) f.body → f.body.getLast? = some .ret →
      s' = s ∧ w' = w ∧ obs = none ∧
      TerminatesWith {} n idx b (args.reverse ++ tail)
        (fun final values => final = b ∧ values = physicalOfLane v.toLaneValue :: tail))
    hPure
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  -- 1. UInt8.toBitVec
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    have hu : u.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint8 hd hr; subst hx
    have hBound : (UInt8.ofNat u.toNat).toNat ≤ WordSize.bits32.maxTaggedPayload := by
      rw [uint8_ofNat_toNat_eq hu]; simp [WordSize.maxTaggedPayload]; omega
    have hGive : (Leaf.give (UInt8.ofNat u.toNat).toNat : Content) = .tagged _ hBound :=
      dite_eq_left hBound
    rw [hGive] at hAns
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_tagged_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_or_cons]
    refine wp_retypeI32 ?_
    rw [shl1_or1_eq u (by omega)]
    simp only [physicalOfLane, ConcreteValue.toLaneValue, Word32.encodeImmediate,
      uint8_ofNat_toNat_eq hu]
    congr 1; congr 1; congr 1
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (show 2 * u.toNat + 1 < UInt32.size by unfold UInt32.size; omega),
      UInt32.toNat_ofNat_of_lt' (show u.toNat * 2 + 1 < UInt32.size by unfold UInt32.size; omega)]
    omega
  -- 2. UInt8.toNat
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    have hu : u.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint8 hd hr; subst hx
    have hBound : (UInt8.ofNat u.toNat).toNat ≤ WordSize.bits32.maxTaggedPayload := by
      rw [uint8_ofNat_toNat_eq hu]; simp [WordSize.maxTaggedPayload]; omega
    have hGive : (Leaf.give (UInt8.ofNat u.toNat).toNat : Content) = .tagged _ hBound :=
      dite_eq_left hBound
    rw [hGive] at hAns
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_tagged_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_or_cons]
    refine wp_retypeI32 ?_
    rw [shl1_or1_eq u (by omega)]
    simp only [physicalOfLane, ConcreteValue.toLaneValue, Word32.encodeImmediate,
      uint8_ofNat_toNat_eq hu]
    congr 1; congr 1; congr 1
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (show 2 * u.toNat + 1 < UInt32.size by unfold UInt32.size; omega),
      UInt32.toNat_ofNat_of_lt' (show u.toNat * 2 + 1 < UInt32.size by unfold UInt32.size; omega)]
    omega
  -- 3. UInt8.toUInt32
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    have hu : u.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint8 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, uint32_and_allOnes]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32]
    congr 1; congr 1; congr 1
    apply UInt32.toNat_inj.mp
    rw [UInt8.toNat_toUInt32, uint8_ofNat_toNat_eq hu]
  -- 4. UInt8.toUInt64
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    have hu : u.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint8 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_extendUI32_cons]
    refine wp_ret_single ?_
    have hEq : UInt64.ofNat u.toNat = (UInt8.ofNat u.toNat).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt8.toNat_toUInt64, uint8_ofNat_toNat_eq hu,
        UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, hEq]
  -- 5. UInt8.toUSize
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    have hu : u.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint8 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, uint32_and_allOnes]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32_bitvec]
    congr 1; congr 1; congr 1
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofBitVec, BitVec.toNat_setWidth]
    change u.toNat = (UInt8.ofNat u.toNat).toNat % 2 ^ 32
    rw [uint8_ofNat_toNat_eq hu, Nat.mod_eq_of_lt u.toNat_lt]
  -- 6. UInt8.decEq
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 256 := canonical_uint8 hCan (by simp)
    have hub : ub.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint8 hd1 hr1; have h2 := decode_uint8 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_eq_cons]
    refine wp_retypeI32 ?_
    have hIff : (UInt8.ofNat ua.toNat = UInt8.ofNat ub.toNat) ↔ (ua = ub) := by
      rw [← UInt32.toNat_inj, ← UInt8.toNat_inj, uint8_ofNat_toNat_eq hua, uint8_ofNat_toNat_eq hub]
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8, hIff]
    by_cases he : ua = ub <;> simp [he]
  -- 7. UInt8.decLt
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 256 := canonical_uint8 hCan (by simp)
    have hub : ub.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint8 hd1 hr1; have h2 := decode_uint8 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_ltU_cons]
    refine wp_retypeI32 ?_
    have hIff : (UInt8.ofNat ua.toNat < UInt8.ofNat ub.toNat) ↔ (ua < ub) := by
      rw [UInt32.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt,
        uint8_ofNat_toNat_eq hua, uint8_ofNat_toNat_eq hub]
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8, hIff]
    by_cases he : ua < ub <;> simp [he]
  -- 8. UInt8.decLe
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 256 := canonical_uint8 hCan (by simp)
    have hub : ub.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint8 hd1 hr1; have h2 := decode_uint8 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_leU_cons]
    refine wp_retypeI32 ?_
    have hIff : (UInt8.ofNat ua.toNat ≤ UInt8.ofNat ub.toNat) ↔ (ua ≤ ub) := by
      rw [UInt32.le_iff_toNat_le, UInt8.le_iff_toNat_le,
        uint8_ofNat_toNat_eq hua, uint8_ofNat_toNat_eq hub]
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8, hIff]
    by_cases he : ua ≤ ub <;> simp [he]
  -- 9. UInt8.shiftRight
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 256 := canonical_uint8 hCan (by simp)
    have hub : ub.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint8 hd1 hr1; have h2 := decode_uint8 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_const_cons, Wasm.wp_remU_cons, show ((8 : UInt32) = 0) = False from by decide,
      ite_false, Wasm.wp_shrU_cons]
    refine wp_retypeI32 ?_
    simp [uint8_shr_eq hua hub, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 10. UInt8.land
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 256 := canonical_uint8 hCan (by simp)
    have hub : ub.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint8 hd1 hr1; have h2 := decode_uint8 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_and_cons]
    refine wp_retypeI32 ?_
    simp [uint8_and_eq hua hub, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 11. UInt8.lor
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 256 := canonical_uint8 hCan (by simp)
    have hub : ub.toNat < 256 := canonical_uint8 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint8 hd1 hr1; have h2 := decode_uint8 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_or_cons]
    refine wp_retypeI32 ?_
    simp [uint8_or_eq hua hub, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 12. UInt16.shiftRight
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 65536 := canonical_uint16 hCan (by simp)
    have hub : ub.toNat < 65536 := canonical_uint16 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint16 hd1 hr1; have h2 := decode_uint16 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_const_cons, Wasm.wp_remU_cons, show ((16 : UInt32) = 0) = False from by decide,
      ite_false, Wasm.wp_shrU_cons]
    refine wp_retypeI32 ?_
    simp [uint16_shr_eq hua hub, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt16]
  -- 13. UInt16.toUInt8
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    have hu : u.toNat < 65536 := canonical_uint16 hCan (by simp)
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint16 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, uint32_and_ff]
    refine wp_retypeI32 ?_
    have hEq : (UInt16.ofNat u.toNat).toUInt8.toNat = (UInt8.ofNat u.toNat).toNat := by
      rw [UInt16.toNat_toUInt8, uint16_ofNat_toNat_eq hu, UInt8.toNat_ofNat']
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8, hEq]
  -- 14. UInt16.toNat
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    have hu : u.toNat < 65536 := canonical_uint16 hCan (by simp)
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint16 hd hr; subst hx
    have hBound : (UInt16.ofNat u.toNat).toNat ≤ WordSize.bits32.maxTaggedPayload := by
      rw [uint16_ofNat_toNat_eq hu]; simp [WordSize.maxTaggedPayload]; omega
    have hGive : (Leaf.give (UInt16.ofNat u.toNat).toNat : Content) = .tagged _ hBound :=
      dite_eq_left hBound
    rw [hGive] at hAns
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_tagged_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_or_cons]
    refine wp_retypeI32 ?_
    rw [shl1_or1_eq u (by omega)]
    simp only [physicalOfLane, ConcreteValue.toLaneValue, Word32.encodeImmediate,
      uint16_ofNat_toNat_eq hu]
    congr 1; congr 1; congr 1
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (show 2 * u.toNat + 1 < UInt32.size by unfold UInt32.size; omega),
      UInt32.toNat_ofNat_of_lt' (show u.toNat * 2 + 1 < UInt32.size by unfold UInt32.size; omega)]
    omega
  -- 15. UInt16.toUInt32
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    have hu : u.toNat < 65536 := canonical_uint16 hCan (by simp)
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint16 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, uint32_and_allOnes]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32]
    congr 1; congr 1; congr 1
    apply UInt32.toNat_inj.mp
    rw [UInt16.toNat_toUInt32, uint16_ofNat_toNat_eq hu]
  -- 16. UInt16.toUInt64
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    have hu : u.toNat < 65536 := canonical_uint16 hCan (by simp)
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint16 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_extendUI32_cons]
    refine wp_ret_single ?_
    have hEq : UInt64.ofNat u.toNat = (UInt16.ofNat u.toNat).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt16.toNat_toUInt64, uint16_ofNat_toNat_eq hu,
        UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, hEq]
  -- 17. UInt16.decLt
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 65536 := canonical_uint16 hCan (by simp)
    have hub : ub.toNat < 65536 := canonical_uint16 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint16 hd1 hr1; have h2 := decode_uint16 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_ltU_cons]
    refine wp_retypeI32 ?_
    have hIff : (UInt16.ofNat ua.toNat < UInt16.ofNat ub.toNat) ↔ (ua < ub) := by
      rw [UInt32.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt,
        uint16_ofNat_toNat_eq hua, uint16_ofNat_toNat_eq hub]
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8, hIff]
    by_cases he : ua < ub <;> simp [he]
  -- 18. UInt16.land
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 65536 := canonical_uint16 hCan (by simp)
    have hub : ub.toNat < 65536 := canonical_uint16 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint16 hd1 hr1; have h2 := decode_uint16 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_and_cons]
    refine wp_retypeI32 ?_
    simp [uint16_and_eq hua hub, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt16]
  -- 19. UInt16.xor
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 65536 := canonical_uint16 hCan (by simp)
    have hub : ub.toNat < 65536 := canonical_uint16 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint16 hd1 hr1; have h2 := decode_uint16 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_xor_cons]
    refine wp_retypeI32 ?_
    simp [uint16_xor_eq hua hub, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt16]
  -- 20. UInt16.shiftLeft
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 65536 := canonical_uint16 hCan (by simp)
    have hub : ub.toNat < 65536 := canonical_uint16 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint16 hd1 hr1; have h2 := decode_uint16 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_const_cons, Wasm.wp_remU_cons, show ((16 : UInt32) = 0) = False from by decide,
      ite_false, Wasm.wp_shl_cons, Wasm.wp_and_cons]
    refine wp_retypeI32 ?_
    simp [uint16_shl_eq hua hub, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt16]
  -- 21. UInt16.lor
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn hCan hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    have hua : ua.toNat < 65536 := canonical_uint16 hCan (by simp)
    have hub : ub.toNat < 65536 := canonical_uint16 hCan (by simp)
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint16 hd1 hr1; have h2 := decode_uint16 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_or_cons]
    refine wp_retypeI32 ?_
    simp [uint16_or_eq hua hub, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt16]
  -- 22. UInt32.toUInt8
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint32 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, uint32_and_ff]
    refine wp_retypeI32 ?_
    simp [physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8, UInt32.toNat_toUInt8]
  -- 23. UInt32.toUInt16
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint32 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, uint32_and_ffff]
    refine wp_retypeI32 ?_
    simp [physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt16, UInt32.toNat_toUInt16]
  -- 24. UInt32.toUInt64
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint32 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_extendUI32_cons]
    refine wp_ret_single ?_
    have hEq : UInt64.ofNat n0.toNat = n0.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt32.toNat_toUInt64, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans n0.toNat_lt (by decide))]
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, hEq]
  -- 25. UInt32.toUSize
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint32 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, uint32_and_allOnes]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32_bitvec]
  -- 26. UInt32.add
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint32 hd1 hr1; have h2 := decode_uint32 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_add_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32, UInt32.add_comm]; rfl
  -- 27. UInt32.sub
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint32 hd1 hr1; have h2 := decode_uint32 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_sub_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32]; rfl
  -- 28. UInt32.land
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint32 hd1 hr1; have h2 := decode_uint32 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_and_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32, UInt32.and_comm]; rfl
  -- 29. UInt32.xor
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint32 hd1 hr1; have h2 := decode_uint32 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_xor_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32]; rfl
  -- 30. UInt32.shiftRight
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint32 hd1 hr1; have h2 := decode_uint32 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_shrU_cons]
    refine wp_retypeI32 ?_
    simp only [uint32_shr_eq, physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32]
  -- 31. UInt32.decLt
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint32 hd1 hr1; have h2 := decode_uint32 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_ltU_cons]
    refine wp_retypeI32 ?_
    by_cases he : n1 < n2 <;>
      simp [he, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 32. UInt32.decLe
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint32 hd1 hr1; have h2 := decode_uint32 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_leU_cons]
    refine wp_retypeI32 ?_
    by_cases he : n1 ≤ n2 <;>
      simp [he, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 33. UInt32.shiftLeft
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint32 hd1 hr1; have h2 := decode_uint32 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_shl_cons]
    refine wp_retypeI32 ?_
    simp only [uint32_shl_eq, physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32]
  -- 34. UInt32.lor
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint32 hd1 hr1; have h2 := decode_uint32 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_or_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32]; rfl
  -- 35. UInt32.mul
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint32 hd1 hr1; have h2 := decode_uint32 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_mul_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32, UInt32.mul_comm]; rfl
  -- 36. UInt64.toUInt8
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i64_1 hLn
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint64 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_wrapI64_cons, Wasm.wp_const_cons, Wasm.wp_and_cons,
      uint64_wrap_and_ff]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 37. UInt64.toUInt16
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i64_1 hLn
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint64 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_wrapI64_cons, Wasm.wp_const_cons, Wasm.wp_and_cons,
      uint64_wrap_and_ffff]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt16]
  -- 38. UInt64.toUSize
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i64_1 hLn
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint64 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_wrapI64_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32_bitvec]
    congr 1; congr 1; congr 1
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofBitVec, BitVec.toNat_setWidth]
    rw [UInt32.toNat_ofNat_of_lt' (show n0.toNat % 2 ^ 32 < UInt32.size from Nat.mod_lt _ (by decide))]
    rfl
  -- 39. UInt64.shiftLeft
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_shlI64_cons]
    refine wp_ret_single ?_
    simp only [uint64_shl_eq, physicalOfLane, ConcreteValue.toLaneValue, lane]
  -- 40. UInt64.shiftRight
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_shrUI64_cons]
    refine wp_ret_single ?_
    simp only [uint64_shr_eq, physicalOfLane, ConcreteValue.toLaneValue, lane]
  -- 41. UInt64.decEq
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_eqI64_cons]
    refine wp_retypeI32 ?_
    by_cases he : n1 = n2 <;>
      simp [he, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 42. UInt64.add
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_addI64_cons]
    refine wp_ret_single ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane]; rfl
  -- 43. UInt64.sub
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_subI64_cons]
    refine wp_ret_single ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane]; rfl
  -- 44. UInt64.land
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_andI64_cons]
    refine wp_ret_single ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane]; rfl
  -- 45. UInt64.lor
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_orI64_cons]
    refine wp_ret_single ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane]; rfl
  -- 46. UInt64.xor
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_xorI64_cons]
    refine wp_ret_single ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane]; rfl
  -- 47. UInt64.complement
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i64_1 hLn
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_uint64 hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_constI64_cons, Wasm.wp_xorI64_cons]
    refine wp_ret_single ?_
    simp only [uint64_complement_eq, physicalOfLane, ConcreteValue.toLaneValue, lane]
  -- 48. UInt64.decLt
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_ltUI64_cons]
    refine wp_retypeI32 ?_
    by_cases he : n1 < n2 <;>
      simp [he, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 49. UInt64.mul
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_mulI64_cons]
    refine wp_ret_single ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane]; rfl
  -- 50. UInt64.mod
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i64_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_uint64 hd1 hr1; have h2 := decode_uint64 hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2_loc1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      one_lt_two_add, ite_true, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Wasm.wp_eqzI64_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hz : n2 = 0
    · subst hz
      simp only [ite_true, show ((1 : UInt32) ≠ 0) = True from by decide,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.zero_lt_succ, List.getElem?_cons_zero, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        show ¬ (2 < 0 + 1 + 1) from by decide, ite_false,
        show (2 < 0 + 1 + 1 + (0 + 1)) from by decide, Nat.sub_self, List.set_cons_zero]
      apply Wasm.wp_nil.mpr
      simp only [List.length_cons, List.length_nil,
        show ¬ (2 < 0 + 1 + 1) from by decide, ite_false,
        show (2 < 0 + 1 + 1 + (0 + 1)) from by decide, ite_true, Nat.sub_self,
        List.getElem?_cons_zero]
      refine wp_ret_single ?_
      simp only [uint64_mod_zero, physicalOfLane, ConcreteValue.toLaneValue, lane]
    · simp only [hz, ite_false, show ((0 : UInt32) ≠ 0) = False from by decide,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wasm.wp_remUI64_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        show ¬ (2 < 0 + 1 + 1) from by decide,
        show (2 < 0 + 1 + 1 + (0 + 1)) from by decide, Nat.sub_self, List.set_cons_zero]
      apply Wasm.wp_nil.mpr
      simp only [List.length_cons, List.length_nil,
        show ¬ (2 < 0 + 1 + 1) from by decide, ite_false,
        show (2 < 0 + 1 + 1 + (0 + 1)) from by decide, ite_true, Nat.sub_self,
        List.getElem?_cons_zero]
      refine wp_ret_single ?_
      simp only [physicalOfLane, ConcreteValue.toLaneValue, lane]; rfl
  -- 51. USize.decLt
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_word hd1 hr1; have h2 := decode_word hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_ltU_cons]
    refine wp_retypeI32 ?_
    have hIff : (ua < ub) ↔ (ua.toBitVec < ub.toBitVec) := Iff.rfl
    by_cases he : ua < ub
    · simp [he, hIff.mp he, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
    · simp [he, mt hIff.mpr he, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 52. USize.add
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_word hd1 hr1; have h2 := decode_word hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_add_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32_bitvec,
      UInt32.add_comm]; rfl
  -- 53. USize.sub
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_word hd1 hr1; have h2 := decode_word hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_sub_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32_bitvec]; rfl
  -- 54. USize.toUInt32
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_word hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32]
  -- 55. USize.land
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_word hd1 hr1; have h2 := decode_word hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_and_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32_bitvec,
      UInt32.and_comm]; rfl
  -- 56. USize.shiftLeft
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_word hd1 hr1; have h2 := decode_word hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_shl_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32_bitvec,
      uint32_shl_eq]; rfl
  -- 57. USize.decLe
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_word hd1 hr1; have h2 := decode_word hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_leU_cons]
    refine wp_retypeI32 ?_
    have hIff : (ua ≤ ub) ↔ (ua.toBitVec ≤ ub.toBitVec) := Iff.rfl
    by_cases he : ua ≤ ub
    · simp [he, hIff.mp he, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
    · simp [he, mt hIff.mpr he, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 58. USize.decEq
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_word hd1 hr1; have h2 := decode_word hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_eq_cons]
    refine wp_retypeI32 ?_
    have hIff : (ua = ub) ↔ (ua.toBitVec = ub.toBitVec) :=
      ⟨congrArg UInt32.toBitVec, fun hEq => by cases ua; cases ub; cases hEq; rfl⟩
    by_cases he : ua = ub
    · simp [he, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
    · simp [he, mt hIff.mpr he, physicalOfLane, ConcreteValue.toLaneValue, lane, Word32.ofUInt8]
  -- 59. USize.complement
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨u, rfl, rfl⟩ := decodeLanes_i32_1 hLn
    obtain ⟨t, ca, n0, hd, hr, rfl⟩ := FirTalos.DecrementPass.run_one hDec hRun
    have hx := decode_word hd hr; subst hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_xor_cons]
    refine wp_retypeI32 ?_
    simp only [usize_complement_eq, physicalOfLane, ConcreteValue.toLaneValue, lane,
      uint32_of_word32_bitvec]
  -- 60. USize.shiftRight
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_word hd1 hr1; have h2 := decode_word hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_shrU_cons]
    refine wp_retypeI32 ?_
    simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32_bitvec,
      uint32_shr_eq]; rfl
  -- 61. USize.mod
  · intro f h g s s' w w' b args tail lanes types cs c v obs run
      hf hSame hAd hNI hFd hTab hLn _ hDec hRun hAns hSil hRet
    cases hf; cases hTab
    obtain ⟨ua, ub, rfl, rfl⟩ := decodeLanes_i32_2 hLn
    obtain ⟨t1, t2, c1, c2, n1, n2, hd1, hd2, hr1, hr2, rfl⟩ := FirTalos.DecrementPass.run_two hDec hRun
    have h1 := decode_word hd1 hr1; have h2 := decode_word hd2 hr2; subst h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer_scalar_inv hAns
    refine ⟨rfl, rfl, rfl, ?_⟩
    refine terminatesWith_pure2_loc1 hSame hSil hRet hAd hNI hFd rfl rfl rfl (by adapt_fw) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      one_lt_two_add, ite_true, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Wasm.wp_eqz_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hz : ub = 0
    · subst hz
      simp only [ite_true, show ((1 : UInt32) ≠ 0) = True from by decide,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.zero_lt_succ, List.getElem?_cons_zero, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
        extend_wrap_i32, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        show ¬ (2 < 0 + 1 + 1) from by decide, ite_false,
        show (2 < 0 + 1 + 1 + (0 + 1)) from by decide, Nat.sub_self, List.set_cons_zero]
      apply Wasm.wp_nil.mpr
      simp only [List.length_cons, List.length_nil,
        show ¬ (2 < 0 + 1 + 1) from by decide, ite_false,
        show (2 < 0 + 1 + 1 + (0 + 1)) from by decide, ite_true, Nat.sub_self,
        List.getElem?_cons_zero]
      refine wp_ret_single ?_
      simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32_bitvec]
      congr 1; congr 1; congr 1
      have h0 : ua % 0 = ua := uint32_mod_zero ua
      exact h0.symm
    · simp only [hz, ite_false, show ((0 : UInt32) ≠ 0) = False from by decide,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.zero_lt_succ, one_lt_two_add, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wasm.wp_remU_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        show ¬ (2 < 0 + 1 + 1) from by decide,
        show (2 < 0 + 1 + 1 + (0 + 1)) from by decide, Nat.sub_self, List.set_cons_zero]
      apply Wasm.wp_nil.mpr
      simp only [List.length_cons, List.length_nil,
        show ¬ (2 < 0 + 1 + 1) from by decide, ite_false,
        show (2 < 0 + 1 + 1 + (0 + 1)) from by decide, ite_true, Nat.sub_self,
        List.getElem?_cons_zero]
      refine wp_retypeI32 ?_
      simp only [physicalOfLane, ConcreteValue.toLaneValue, lane, uint32_of_word32_bitvec]; rfl

/-- **Master Wasm Execution Refinement Theorem (all 61 `PureFixedWidthExt` declarations):**
For any `decl` satisfying `PureFixedWidthExt decl`, its emitted helper `f` (or any
linker-preserved copy `h` with `Same f h`), adapted into Talos function `g` at
non-import index `idx` of `n`:
whenever physical arguments `args` satisfy `CanonicalArgs decl args`, decode to
`lanes` at `f`'s parameter signature and to `cs` via `decode`, and `leafTable decl`
computes `c` with `answer s w c = .ok v s' w' obs`, then:
1. `s' = s ∧ w' = w ∧ obs = none` (zero heap/world/observation side effects), and
2. calling `idx` on `args.reverse ++ tail` terminates deterministically with
   zero traps, unchanged store `b`, and exact result `physicalOfLane v.toLaneValue :: tail`. -/
theorem fixedWidth_runs_leafTable {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {decl : Name} {f h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {s s' : MemoryState} {w w' : Nat} {b : Store Unit}
    {args tail : List Wasm.Value} {lanes : List LaneValue} {types : List ImpureType}
    {cs : List Content} {c : Content} {v : ConcreteValue} {obs : Option Observed}
    {run : List Content → Option Content}
    (hPure : PureFixedWidthExt decl)
    (hf : emittedHelper decl = some f)
    (hSame : Same f h)
    (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g)
    (hTable : leafTable decl = some run)
    (hLanes : decodePhysicalLanes 0 (f.params.map (·.2)).toList args = .ok lanes)
    (hCanon : CanonicalArgs decl args)
    (hDecode : (types.zip (lanes.map ConcreteValue.ofLaneValue)).mapM
      (fun x => decode s x.1 x.2) = some cs)
    (hRun : run cs = some c)
    (hAns : answer s w c = .ok v s' w' obs) :
    s' = s ∧ w' = w ∧ obs = none ∧
    TerminatesWith {} n idx b (args.reverse ++ tail)
      (fun final values => final = b ∧ values = physicalOfLane v.toLaneValue :: tail) :=
  fixedWidth_runs_leafTable_aux decl hPure hf hSame hAdapted hNotImp hFound hTable hLanes hCanon
    hDecode hRun hAns (emittedHelper_silent hPure hf) (emittedHelper_endsRet hPure hf)

private theorem fn1_ne_leaf {α β : Type} [Leaf α] [Leaf β] {f : α → β} {cs : List Content}
    {o : HeapObject .bits32} (hNo : ∀ a : α, ∀ o', (Leaf.give (f a) : Content) ≠ .leaf o')
    (h : fn1 f cs = some (.leaf o)) : False := by
  cases cs with
  | nil => cases h
  | cons x xs =>
    cases xs with
    | cons _ _ => cases h
    | nil =>
      unfold fn1 fn1? at h
      cases hx : (Leaf.read x : Option α) with
      | none => simp [hx] at h
      | some a =>
        simp [hx] at h
        exact hNo a o h

private theorem fn2_ne_leaf {α β γ : Type} [Leaf α] [Leaf β] [Leaf γ] {f : α → β → γ}
    {cs : List Content} {o : HeapObject .bits32}
    (hNo : ∀ a : α, ∀ b : β, ∀ o', (Leaf.give (f a b) : Content) ≠ .leaf o')
    (h : fn2 f cs = some (.leaf o)) : False := by
  cases cs with
  | nil => cases h
  | cons x xs =>
    cases xs with
    | nil => cases h
    | cons y ys =>
      cases ys with
      | cons _ _ => cases h
      | nil =>
        unfold fn2 fn2? at h
        cases hx : (Leaf.read x : Option α) with
        | none => simp [hx] at h
        | some a =>
          cases hy : (Leaf.read y : Option β) with
          | none => simp [hx, hy] at h
          | some b =>
            simp [hx, hy] at h
            exact hNo a b o h

private theorem nat_give_ne_leaf {m : Nat} (hm : m ≤ WordSize.bits32.maxTaggedPayload)
    (o : HeapObject .bits32) : (Leaf.give m : Content) ≠ .leaf o := by
  change (if h : m ≤ WordSize.bits32.maxTaggedPayload then Content.tagged m h else Content.leaf (.natural m)) ≠ Content.leaf o
  rw [dite_eq_left hm]
  intro h; cases h

/-- Pure fixed-width and `USize` primitives in `leafTable` never produce a heap
object (`Content.leaf`). -/
theorem pureFixedWidthExt_noLeaf {decl : Name} (hPure : PureFixedWidthExt decl)
    {run : List Content → Option Content} {cs : List Content} {o : HeapObject .bits32}
    (hTab : leafTable decl = some run) (hRun : run cs = some (.leaf o)) : False := by
  have key : ∀ d, PureFixedWidthExt d → ∀ {run : List Content → Option Content} {cs : List Content},
      leafTable d = some run → run cs = some (.leaf o) → False := by
    intro d hd
    refine pureFixedWidthExt_cases
      (P := fun d => ∀ {run : List Content → Option Content} {cs : List Content},
        leafTable d = some run → run cs = some (.leaf o) → False) hd
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      intro run cs hTab' hRun'
      cases hTab'
      first
        | exact fn1_ne_leaf (fun (a : UInt8) o' => nat_give_ne_leaf
            (by have := a.toNat_lt; simp [WordSize.maxTaggedPayload]; omega) o') hRun'
        | exact fn1_ne_leaf (fun (a : UInt16) o' => nat_give_ne_leaf
            (by have := a.toNat_lt; simp [WordSize.maxTaggedPayload]; omega) o') hRun'
        | exact fn1_ne_leaf (fun a _ => by simp [Leaf.give]) hRun'
        | exact fn2_ne_leaf (fun a b _ => by simp [Leaf.give]) hRun'
  exact key decl hPure hTab hRun

/-- **`SpecValueRel` Refinement Corollary:**
On any `SpecValueRel`-related physical arguments (which automatically satisfy
`CanonicalArgs`), running the adapted helper returns the exact physical
`Wasm.Value` related by `SpecValueRel` to `Fir.Compiler.Primitives.build hSpec c`,
leaving both heap and Wasm store completely unchanged. -/
theorem fixedWidth_runs_specValueRel {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {decl : Name} {f h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {am : AddrMap} {hSpec : Spec.Heap .bits32} {s : MemoryState} {w : Nat} {b : Store Unit}
    {args tail : List Wasm.Value} {lanes : List LaneValue} {types : List ImpureType}
    {cs : List Content} {c : Content} {v : ConcreteValue} {s' : MemoryState} {w' : Nat}
    {obs : Option Observed} {run : List Content → Option Content}
    (hPure : PureFixedWidthExt decl)
    (hf : emittedHelper decl = some f)
    (hSame : Same f h)
    (hAdapted : FirTalos.function sm h = .ok g)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some g)
    (hTable : leafTable decl = some run)
    (hLanes : decodePhysicalLanes 0 (f.params.map (·.2)).toList args = .ok lanes)
    (hCanon : CanonicalArgs decl args)
    (hDecode : (types.zip (lanes.map ConcreteValue.ofLaneValue)).mapM
      (fun x => decode s x.1 x.2) = some cs)
    (hRun : run cs = some c)
    (hAns : answer s w c = .ok v s' w' obs) :
    s' = s ∧ w' = w ∧ obs = none ∧
    (build hSpec c).1 = hSpec ∧
    SpecValueRel am v (build hSpec c).2 ∧
    TerminatesWith {} n idx b (args.reverse ++ tail)
      (fun final values => final = b ∧ values = physicalOfLane v.toLaneValue :: tail) := by
  obtain ⟨hs', hw', hobs, hTerm⟩ :=
    fixedWidth_runs_leafTable hPure hf hSame hAdapted hNotImp hFound hTable hLanes hCanon
      hDecode hRun hAns
  have hBuild : (build hSpec c).1 = hSpec ∧ SpecValueRel am v (build hSpec c).2 := by
    cases c with
    | erased =>
      cases hAns; exact ⟨rfl, .erased⟩
    | scalar sv =>
      cases hAns; exact ⟨rfl, lane_rel sv⟩
    | tagged m hm =>
      cases hAns; exact ⟨rfl, .tagged m hm⟩
    | leaf o =>
      exact (pureFixedWidthExt_noLeaf hPure hTable hRun).elim
  exact ⟨hs', hw', hobs, hBuild.1, hBuild.2, hTerm⟩

/-- **Unified `Linking.Operation` Theorem for All 61 `PureFixedWidthExt` Declarations:**
Packages every `PureFixedWidthExt` helper (up to `HelperStays.Same`) as a
`Linking.Operation` over any store relation `R` that is invariant under
zero-heap/zero-world external trace steps, paired with `PureFollows` against
`Fir.Compiler.Primitives.leafTable`. -/
theorem operation_fixedWidth {V : Type} {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i : Nat} {imp : Wasm.ImportDecl}
    {op : ExternalOperation} {kind : AbiKind}
    {sm : Fir.Wasm.Module} {f h : Fir.Wasm.Function} {g : Wasm.Function}
    {run : List Content → Option Content}
    (hPure : PureFixedWidthExt op.name)
    (hNotPanic : op.isPanicCore = false)
    (hf : emittedHelper op.name = some f)
    (hSame : Same f h)
    (hTable : leafTable op.name = some run)
    (hSigParams : op.signature.params = f.params.map (·.2))
    (silentExternal : ∀ {a b q resp},
      q.name = op.name → q.isPanicCore = false →
      resp.heap = a.host.runtime.heap → resp.world = a.host.runtime.world →
      R a b → R (replaceRuntime a (a.host.runtime.applyExternalResponse q resp)) b)
    (follows : ∀ {a b}, R a b → PureFollows a.host.externals op.name run)
    (canonical : ∀ {a b args vs a'}, R a b →
      (externalFn op kind).invoke a args = .Return vs a' → CanonicalArgs op.name args)
    (fault : ReadFault R ends (externalFn op kind))
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm h = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op kind)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  have hCan := canonical rel ran
  simp only [externalFn, externalStep] at ran
  cases hLanes : decodePhysicalLanes 0 op.signature.params.toList args with
  | error e => rw [hLanes] at ran; simp [trap] at ran
  | ok lanes =>
    rw [hLanes] at ran
    dsimp only at ran
    unfold ConcreteExternalImpl.invoke at ran
    cases hCall : a.host.externals.call (concreteExternalRequest op kind lanes.toArray) a.host.runtime with
    | error e => rw [hCall] at ran; simp [trap] at ran
    | ok resp =>
      rw [hCall] at ran
      simp only [bind, Except.bind, pure, Except.pure] at ran
      split at ran
      · cases ran
        obtain ⟨types, cs, c, v, hHeap, nWorld, obs, hDec, hRun, hAns, hVal, hHeapEq, hWorldEq⟩ :=
          follows rel rfl hNotPanic hCall
        have hLanes' : decodePhysicalLanes 0 (f.params.map (·.2)).toList args = .ok lanes := by
          rwa [← hSigParams]
        have hDec' : (types.zip (lanes.map ConcreteValue.ofLaneValue)).mapM
            (fun x => decode a.host.runtime.heap x.1 x.2) = some cs := by
          simpa [concreteExternalRequest] using hDec
        obtain ⟨hs', hw', _, hTerm⟩ :=
          fixedWidth_runs_leafTable (b := b) (tail := tail) hPure hf hSame adapted
            (by rw [closed]; rfl) (by rw [closed]; exact found) hTable hLanes' hCan hDec' hRun hAns
        obtain ⟨N, hTerm⟩ := hTerm
        refine ⟨N, fun fuel hle => ?_⟩
        obtain ⟨out, st, hExec, hSt, hOut⟩ := hTerm fuel hle
        subst st
        refine ⟨out, b, hExec, ?_, ?_⟩
        · rw [hOut, hVal, resultsLen]; rfl
        · exact silentExternal rfl hNotPanic (hHeapEq.trans hs') (hWorldEq.trans hw') rel
      · simp [trap] at ran

/-! ### Astra-aligned `ScalarExternalNoLeaf`, `Pinned`, `ScalarStore` & `ScalarHelperOperation` -/

/-- Every `PureFixedWidthExt` (all 61) declaration satisfies
`Fir.Compiler.Primitives.ScalarExternalNoLeaf` (zero heap leaf allocation). -/
theorem fixedWidth_scalarExternalNoLeaf :
    Fir.Compiler.Primitives.ScalarExternalNoLeaf PureFixedWidthExt := by
  intro decl hPure args c hTable o hEq
  obtain ⟨run, hTab⟩ := Option.isSome_iff_exists.mp (pureFixedWidthExt_leafTable_isSome hPure)
  have hRun : run args = some c := by simpa [scalarTable, hTab] using hTable
  exact pureFixedWidthExt_noLeaf hPure hTab (hEq ▸ hRun)

/-- Every `FullWidthFixedWidthExt` (all 40) declaration satisfies
`Fir.Compiler.Primitives.ScalarExternalNoLeaf`. -/
theorem fullWidth_scalarExternalNoLeaf :
    Fir.Compiler.Primitives.ScalarExternalNoLeaf FullWidthFixedWidthExt :=
  fun decl hFull => fixedWidth_scalarExternalNoLeaf decl hFull.1

/-- `withPublicHost mod scalarTable pub` on any private `PureFixedWidthExt`
declaration never exhausts memory and whenever it succeeds returns `obs = none`
with unchanged heap and world. -/
theorem withPublicHost_pureFixedWidth_reply (mod : Spec.Module) (pub : TargetOracle)
    {decl : Name} (hPure : PureFixedWidthExt decl) (hPriv : (mod.metaOf decl).publicIO = false)
    (args : Array ConcreteValue) (s : MemoryState) (w : Nat) :
    (∀ witness, withPublicHost mod scalarTable pub decl args s w ≠ .exhausted witness) ∧
    (∀ v s' w' obs, withPublicHost mod scalarTable pub decl args s w = .ok v s' w' obs →
      s' = s ∧ w' = w ∧ obs = none) := by
  obtain ⟨run, hTab⟩ := Option.isSome_iff_exists.mp (pureFixedWidthExt_leafTable_isSome hPure)
  have hEq : withPublicHost mod scalarTable pub decl args s w =
      leafHost mod scalarTable decl args s w := by
    simp [withPublicHost, hPriv]
  rw [hEq]
  unfold leafHost
  split
  · simp
  · split
    · split
      · simp
      · next c hRan =>
        split
        · obtain ⟨cs, _, hRun⟩ := Option.bind_eq_some_iff.mp hRan
          have hRun' : run cs = some c := by simpa [scalarTable, hTab] using hRun
          cases c with
          | erased => simp [answer]
          | scalar sv => simp [answer]
          | tagged m hm => simp [answer]
          | leaf o => exact (pureFixedWidthExt_noLeaf hPure hTab hRun').elim
        · simp
    · simp

/-- Any non-panicCore `PureFixedWidthExt` call in `hostedServices.externals (withPublicHost mod scalarTable pub)`
satisfies `PureFollows` for `leafTable decl`. -/
theorem hostedServices_pureFixedWidth_pureFollows (mod : Spec.Module) (pub : TargetOracle)
    {decl : Name} (hPure : PureFixedWidthExt decl) (hPriv : (mod.metaOf decl).publicIO = false)
    {run : List Content → Option Content} (hTab : leafTable decl = some run) :
    PureFollows (hostedServices.externals (withPublicHost mod scalarTable pub)) decl run := by
  intro q rt a hName hNotPanic hCall
  subst hName
  simp only [hostedServices, hNotPanic, Bool.false_eq_true, ↓reduceIte] at hCall
  have hExt : (externalImplOfOracle (withPublicHost mod scalarTable pub)).call q rt = .ok a := by
    simp only [externalImplOfOracle]
    cases hRep : ExternalOracleReply (withPublicHost mod scalarTable pub) q rt with
    | ok v h w o => rw [hRep] at hCall; exact hCall
    | refuse r => rw [hRep] at hCall; cases hCall
    | panic msg => rw [hRep] at hCall; cases hCall
    | exhausted wit => rw [hRep] at hCall; cases hCall
  have hUses : withPublicHost mod scalarTable pub q.name = leafHost mod scalarTable q.name := by
    funext args s w; simp [withPublicHost, hPriv]
  have hRunEq : scalarTable q.name = run := by
    funext cs; simp [scalarTable, hTab]
  rw [← hRunEq]
  exact table_pureFollows hUses rfl hNotPanic hExt

/-- Every non-panicCore private `PureFixedWidthExt` event is hidden (not observed
by `hostedServices.observe (withPublicHost mod scalarTable pub)`). -/
theorem hostedServices_pureFixedWidth_observe_none (mod : Spec.Module) (pub : TargetOracle)
    {e : ConcreteExternalEvent} (hPure : PureFixedWidthExt e.name)
    (hNotPanic : e.isPanicCore = false) (hPriv : (mod.metaOf e.name).publicIO = false) :
    hostedServices.observe (withPublicHost mod scalarTable pub) e = none := by
  simp only [hostedServices, hNotPanic, Bool.false_eq_true, ↓reduceIte]
  cases hRep : withPublicHost mod scalarTable pub e.name
      (e.args.map ConcreteValue.ofLaneValue) e.heapBefore e.worldBefore with
  | ok v s' w' obs =>
    exact ((withPublicHost_pureFixedWidth_reply mod pub hPure hPriv _ _ _).2 v s' w' obs hRep).2.2
  | refuse _ => rfl
  | panic _ => rfl
  | exhausted _ => rfl

private theorem decodePhysicalLane_not_runtime {k : AbiKind} {v : Wasm.Value} {e : HostFailure}
    (h : decodePhysicalLane k v = .error e) (t : ConcreteTrap) : e ≠ .runtime t := by
  unfold decodePhysicalLane at h
  cases hk : k.valueType <;> rw [hk] at h <;> cases v <;> cases h <;> intro hEq <;> cases hEq

private theorem decodePhysicalLanes_not_runtime :
    ∀ {idx : Nat} {ks : List AbiKind} {args : List Wasm.Value} {e : HostFailure} (t : ConcreteTrap),
      decodePhysicalLanes idx ks args = .error e → e ≠ .runtime t
  | _, [], [], _, _, h => by simp [decodePhysicalLanes] at h
  | _, [], _ :: _, _, _, h => by
    simp [decodePhysicalLanes] at h; subst h; intro hEq; cases hEq
  | _, _ :: _, [], _, _, h => by
    simp [decodePhysicalLanes] at h; subst h; intro hEq; cases hEq
  | idx, k :: ks, a :: args, e, t, h => by
    simp only [decodePhysicalLanes] at h
    cases h1 : decodePhysicalLane k a with
    | error e1 =>
      rw [h1] at h
      cases e1 with
      | laneMismatch _ expected =>
        simp [bind, Except.bind] at h; subst h; intro hEq; cases hEq
      | _ =>
        have hNe := decodePhysicalLane_not_runtime h1 t
        simp [bind, Except.bind] at h; subst h; exact hNe
    | ok _ =>
      rw [h1] at h
      simp only [bind, Except.bind] at h
      cases h2 : decodePhysicalLanes (idx + 1) ks args with
      | ok _ => rw [h2] at h; cases h
      | error e2 =>
        rw [h2] at h; cases h
        exact decodePhysicalLanes_not_runtime t h2

/-- Unconditional `ReadFault` for `Pinned (hostedServices.externals (withPublicHost mod scalarTable pub)) R`
and `HostedExhausted`: a private `PureFixedWidthExt` call never produces a memory
or host exhaustion trap. -/
theorem hostedServices_pureFixedWidth_readFault (mod : Spec.Module) (pub : TargetOracle)
    {R : Store Host → Store Unit → Prop} {op : ExternalOperation} {kind : AbiKind}
    (hPure : PureFixedWidthExt op.name) (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false) :
    ReadFault (Pinned (hostedServices.externals (withPublicHost mod scalarTable pub)) R)
      HostedExhausted (externalFn op kind) := by
  intro a b args a' msg rel hTrap hEx
  have hExt := rel.2
  simp only [externalFn, externalStep] at hTrap
  cases hLanes : decodePhysicalLanes 0 op.signature.params.toList args with
  | error e =>
    rw [hLanes] at hTrap
    cases hTrap
    rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · simp only [Option.some.injEq] at hEq
      exact decodePhysicalLanes_not_runtime _ hLanes hEq
    · simp only [Option.some.injEq] at hEq
      exact decodePhysicalLanes_not_runtime _ hLanes hEq
  | ok lanes =>
    rw [hLanes] at hTrap
    dsimp only at hTrap
    unfold ConcreteExternalImpl.invoke at hTrap
    cases hCall : a.host.externals.call (concreteExternalRequest op kind lanes.toArray) a.host.runtime with
    | error e =>
      rw [hCall] at hTrap
      cases hTrap
      rw [hExt] at hCall
      have hPC : (concreteExternalRequest op kind lanes.toArray).isPanicCore = false := hNotPanic
      simp only [hostedServices, hPC, Bool.false_eq_true, ↓reduceIte] at hCall
      cases hRep : ExternalOracleReply (withPublicHost mod scalarTable pub)
          (concreteExternalRequest op kind lanes.toArray) a.host.runtime with
      | ok _ _ _ _ => rw [hRep] at hCall; cases hCall
      | refuse r =>
        rw [hRep] at hCall; cases hCall
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [ConcreteError.toTrap] at hEq
      | panic m =>
        rw [hRep] at hCall; cases hCall
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [ConcreteError.toTrap] at hEq
      | exhausted wit =>
        exact (withPublicHost_pureFixedWidth_reply mod pub hPure hPriv _ _ _).1 wit hRep
    | ok resp =>
      rw [hCall] at hTrap
      simp only [bind, Except.bind, pure, Except.pure] at hTrap
      split at hTrap
      · cases hTrap
      · cases hTrap
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp at hEq

/-- `HostedStoreRel` pinned to `hostedServices.externals (withPublicHost mod scalarTable pub)`
is preserved across a silent private `PureFixedWidthExt` call even though
`applyExternalResponse` appends a hidden concrete event to `a.host.runtime.trace`
(discharged via `ReportImage.silent`). -/
theorem hostedStoreRel_pinned_silentExternal (mod : Spec.Module) (pub : TargetOracle)
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit} {q : ConcreteExternalRequest} {resp : ConcreteExternalResponse}
    (hPure : PureFixedWidthExt q.name) (hNotPanic : q.isPanicCore = false)
    (hPriv : (mod.metaOf q.name).publicIO = false)
    (hHeap : resp.heap = a.host.runtime.heap) (hWorld : resp.world = a.host.runtime.world)
    (rel : Pinned (hostedServices.externals (withPublicHost mod scalarTable pub))
      (HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (withPublicHost mod scalarTable pub)))) a b) :
    Pinned (hostedServices.externals (withPublicHost mod scalarTable pub))
      (HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (withPublicHost mod scalarTable pub))))
      (replaceRuntime a (a.host.runtime.applyExternalResponse q resp)) b := by
  refine ⟨?_, rel.2⟩
  have hr := rel.1
  have hEventObs :
      hostedServices.observe (withPublicHost mod scalarTable pub)
        (q.event a.host.runtime.heap a.host.runtime.world resp.value resp.world) = none :=
    hostedServices_pureFixedWidth_observe_none mod pub hPure hNotPanic hPriv
  refine {
    store := {
      memory := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using hr.store.memory
      lists := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using hr.store.lists
      frontier := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using hr.store.frontier
    }
    startBase := hr.startBase
    startLe := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using hr.startLe
    releasedAbove := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using hr.releasedAbove
    frontier := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using hr.frontier
    pageAlign := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hHeap] using hr.pageAlign
    zeroTail := hr.zeroTail
    cap := hr.cap
    separate := hr.separate
    distinct := hr.distinct
    globals := hr.globals
    world := by simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse, hWorld] using hr.world
    low := by
      simpa [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse]
        using hr.low.silent hEventObs
    dispatchEq := hr.dispatchEq
    descriptorsEq := hr.descriptorsEq
    noFailure := rfl
  }

/-- **Astra-Aligned `Pinned` / `HostedStoreRel` `Operation` Theorem (arbitrary public host):**
Instantiates `operation_fixedWidth` directly on
`Pinned (hostedServices.externals tgt) (HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n (hostedServices.observe tgt)))`
with `tgt = withPublicHost mod scalarTable pub` and `ends = HostedExhausted`,
handling hidden private events via `ReportImage.silent` and proving `ReadFault`
unconditionally. -/
theorem operation_fixedWidth_pinned {V : Type}
    (mod : Spec.Module) (pub : TargetOracle)
    {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {T : Table} {start gSlot world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {imp : Wasm.ImportDecl}
    {sm : Fir.Wasm.Module} {op : ExternalOperation} {kind : AbiKind}
    {f h : Fir.Wasm.Function} {g : Wasm.Function}
    (hPure : PureFixedWidthExt op.name)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hf : emittedHelper op.name = some f)
    (hSame : Same f h)
    (hSigParams : op.signature.params = f.params.map (·.2))
    (canonical : ∀ {a b args vs a'},
      Pinned (hostedServices.externals (withPublicHost mod scalarTable pub))
        (HostedStoreRel n T start gSlot world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (withPublicHost mod scalarTable pub)))) a b →
      (externalFn op kind).invoke a args = .Return vs a' → CanonicalArgs op.name args)
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm h = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op kind)) :
    let tgt := withPublicHost mod scalarTable pub
    Operation m n env
      (Pinned (hostedServices.externals tgt)
        (HostedStoreRel n T start gSlot world0 dispatch descriptors
          (ReportImage n (hostedServices.observe tgt))))
      view full HostedExhausted z k [.call i] := by
  obtain ⟨run, hTab⟩ := Option.isSome_iff_exists.mp (pureFixedWidthExt_leafTable_isSome hPure)
  exact operation_fixedWidth hPure hNotPanic hf hSame hTab hSigParams
    (fun hName hNP hHeap hWorld rel =>
      hostedStoreRel_pinned_silentExternal mod pub (hName ▸ hPure) hNP (hName ▸ hPriv) hHeap hWorld rel)
    (fun rel => rel.2 ▸ hostedServices_pureFixedWidth_pureFollows mod pub hPure hPriv hTab)
    canonical
    (hostedServices_pureFixedWidth_readFault mod pub hPure hNotPanic hPriv)
    closed emitted adapted found imported resultsLen host

/-- **Exact No-Public-Host Corollary (`scalarExternalTarget mod`):**
Specializes `operation_fixedWidth_pinned` to Astra's
`scalarExternalTarget mod = withPublicHost mod scalarTable (fun _ _ _ _ => .refuse "no public host")`. -/
theorem operation_fixedWidth_hosted {V : Type}
    (mod : Spec.Module)
    {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {T : Table} {start gSlot world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {imp : Wasm.ImportDecl}
    {sm : Fir.Wasm.Module} {op : ExternalOperation} {kind : AbiKind}
    {f h : Fir.Wasm.Function} {g : Wasm.Function}
    (hPure : PureFixedWidthExt op.name)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hf : emittedHelper op.name = some f)
    (hSame : Same f h)
    (hSigParams : op.signature.params = f.params.map (·.2))
    (canonical : ∀ {a b args vs a'},
      Pinned (hostedServices.externals (scalarExternalTarget mod))
        (HostedStoreRel n T start gSlot world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarExternalTarget mod)))) a b →
      (externalFn op kind).invoke a args = .Return vs a' → CanonicalArgs op.name args)
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm h = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op kind)) :
    Operation m n env
      (Pinned (hostedServices.externals (scalarExternalTarget mod))
        (HostedStoreRel n T start gSlot world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarExternalTarget mod)))))
      view full HostedExhausted z k [.call i] :=
  operation_fixedWidth_pinned mod (fun _ _ _ _ => .refuse "no public host") hPure hNotPanic hPriv
    hf hSame hSigParams canonical closed emitted adapted found imported resultsLen host

/-- General `ReadFault` for any `ScalarStore` (covers both `scalarStore_resident`
and `scalarStore_room` in one shot). -/
theorem hostedServices_pureFixedWidth_readFault_of_scalarStore (mod : Spec.Module) (pub : TargetOracle)
    {start g : Nat} {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    (store : ScalarStore (withPublicHost mod scalarTable pub) start g R ends)
    {op : ExternalOperation} {kind : AbiKind}
    (hPure : PureFixedWidthExt op.name) (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false) :
    ReadFault R ends (externalFn op kind) := fun rel hTrap endAt =>
  hostedServices_pureFixedWidth_readFault mod pub hPure hNotPanic hPriv
    ⟨rel, store.pinned rel⟩ hTrap (store.exhausted _ endAt)

/-- Syntactic match between a source module's external import for `decl` and its
emitted pure helper `helper` (matching signature and non-panicCore attribute). -/
def FixedWidthImportMatches (source : Fir.Wasm.Module) (decl : Name) (helper : Fir.Wasm.Function) : Prop :=
  ∀ srcImp ∈ source.imports, srcImp.key = .external decl →
    srcImp.signature.params = helper.params.map (·.2) ∧
    srcImp.signature.results = helper.results ∧
    (∀ t, srcImp.externalTypes? = some t → t.isPanicCore = false)

/-- **Direct `FirTalos.Linking.ScalarHelperOperation` Proof (all 40 `FullWidthFixedWidthExt` ops):**
Polymorphic over any `ScalarStore` (serving BOTH `scalarStore_resident` and
`scalarStore_room` simultaneously) so it plugs directly into
`FirTalos.Linking.ExtPlaced` and `binaryMeetsContract_regular_with_externals`. -/
theorem fixedWidth_scalarHelperOperation
    {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    {mod : Spec.Module} {decl : Name} {l : Nat} {helper : Fir.Wasm.Function}
    (hFull : FullWidthFixedWidthExt decl)
    (hf : emittedHelper decl = some helper)
    (hPriv : (mod.metaOf decl).publicIO = false)
    (hImp : FixedWidthImportMatches art.source decl helper) :
    ScalarHelperOperation art hosted (scalarExternalTarget mod) decl l helper := by
  intro rows decoded hosts d same resolved imp srcImp orig impAt key i actual adapted
    sameFn adapt func g heap R ends store V view full z
  have hPure := hFull.1
  have hSrcMem : srcImp ∈ art.source.imports := same ▸ Array.mem_of_getElem? orig
  obtain ⟨hParams, hResults, hNotPanicOf⟩ := hImp srcImp hSrcMem key
  obtain ⟨types, rKind?, host, hExtTypes, hResEq, _, hHostAt, hHostFn⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at resolved orig key
  have hResSize : helper.results.size = 1 := emittedHelper_results_size hPure hf
  cases rKind? with
  | none =>
    rw [hResults] at hResEq
    have hSz := congrArg Array.size hResEq
    simp [hResSize] at hSz
  | some rKind =>
    have hNP : types.isPanicCore = false := hNotPanicOf types hExtTypes
    have hEnvAt : hosts.env.funcs[l]? = some (externalFn {
        name := decl
        paramTypes := types.params
        resultType := types.result
        signature := srcImp.signature
        isPanicCore := types.isPanicCore } rKind) := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hHostAt, hHostFn]
    have hImpDecl : imp = FirTalos.importDecl srcImp := by
      have hRowsImp := (Linker.rows hosted.adaptedFromSource).imports
      rw [hRowsImp, List.getElem?_map, Array.getElem?_toList, orig] at impAt
      exact (Option.some.inj impAt).symm
    have hImpResLen : imp.results.length = 1 := by
      rw [hImpDecl]
      simp [FirTalos.importDecl, hResults, hResSize]
    obtain ⟨run, hTab⟩ := Option.isSome_iff_exists.mp (pureFixedWidthExt_leafTable_isSome hPure)
    exact operation_fixedWidth
      (op := { name := decl, paramTypes := types.params, resultType := types.result,
               signature := srcImp.signature, isPanicCore := types.isPanicCore })
      (kind := rKind) hPure hNP hf sameFn hTab hParams
      (fun {_ _ q _} hName hNP' hHeap hWorld rel =>
        store.response rel hHeap hWorld
          (hostedServices_pureFixedWidth_observe_none mod _ (by
            change PureFixedWidthExt q.name
            rw [hName]
            exact hPure) hNP' (by
            change (mod.metaOf q.name).publicIO = false
            rw [hName]
            exact hPriv)))
      (fun rel =>
        store.pinned rel ▸ hostedServices_pureFixedWidth_pureFollows mod _ hPure hPriv hTab)
      (fun _ _ => fullWidth_canonicalArgs hFull _)
      (hostedServices_pureFixedWidth_readFault_of_scalarStore mod _ store hPure hNP hPriv)
      (by simp [FirTalos.Binary.CompiledTransport.translated, d.closed])
      (FirTalos.ExecSteps.functions_fit d.translated)
      adapt func impAt hImpResLen hEnvAt

/-- **Frozen Source Condition Bridge (`Interprets mod scalarPrimitives src`):**
Under `Interprets mod scalarPrimitives src`, any well-formed private
`PureFixedWidthExt` source request is evaluated identically by `src` and by
`scalarPrimitives.meaning` (which aligns with `withPublicHost mod scalarTable pub`
via `Fir.Compiler.Primitives.leaf_hosts`). -/
theorem interprets_scalarPrimitives_pureFixedWidth {mod : Spec.Module}
    {src : Spec.ExternalOracle .bits32}
    (hInterp : Fir.Compiler.Contract.Interprets mod scalarPrimitives src)
    {req : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (hWF : req.wellFormed mod) (hPriv : req.publicIO = false) :
    src req h w = scalarPrimitives.meaning req h w :=
  hInterp req h w hWF hPriv

end WasmExecution

/-! ## 3. `ExternalOperationCode` Placement Layer -/

section ExternalPlacement

/-- The helper that belongs to an external declaration, and the code that calls it. -/
abbrev ExtMaker := Name → List Instruction → Fir.Wasm.Function → Prop

/-- `FixedWidthMaker` maps each `PureFixedWidthExt` declaration to its emitted
helper and direct call `[.call (.declaration f.name)]`. -/
def FixedWidthMaker : ExtMaker := fun decl p f =>
  PureFixedWidthExt decl ∧ emittedHelper decl = some f ∧ p = [.call (.declaration f.name)]

/-- `p` stands for external declaration `decl`: it is either the original
declaration call or a call to the rooted helper made by `G`. -/
def ExtStands (G : ExtMaker) (a : Array Fir.Wasm.Function) (decl : Name)
    (p : List Instruction) : Prop :=
  p = [.call (.declaration decl)] ∨
    ∃ f, G decl p f ∧ Rooted a f ∧ Calls (fun n => n = f.name) p

theorem ExtStands.next {G : ExtMaker} {a b : Array Fir.Wasm.Function} {decl : Name}
    {p : List Instruction} (h : ExtStands G a decl p) (stay : Stay a b) (names : Names a b) :
    ExtStands G b decl p := by
  rcases h with h | ⟨f, made, rooted, calls⟩
  · exact .inl h
  · exact .inr ⟨f, made, rooted.next stay names, calls⟩

/-- What one linker step does to probe blocks calling `.declaration decl`. -/
def ExtDoesAt (G : ExtMaker) (decl : Name) (step : ResidentLinker.Step)
    (m : Fir.Wasm.Module) : Prop :=
  ∀ out : Fir.Wasm.Module, applyStep false step m = .ok out →
    ∃ p, ExtStands G out.functions decl p ∧
      ∀ (i : Nat) f, m.functions[i]? = some f → Cells f →
        ∃ g, out.functions[i]? = some g ∧
          ∀ (j : Nat) l, f.body[j]? = some (.block l [.call (.declaration decl)]) →
            g.body[j]? = some (.block l p)

def ExtDoes (G : ExtMaker) (decl : Name) (step : ResidentLinker.Step) : Prop :=
  ∀ m, ExtDoesAt G decl step m

/-- For every external declaration in `D`, step `s` (when non-tail-call) either
installs its helper or leaves its probe block untouched. -/
def ExtKnown (G : ExtMaker) (D : Name → Prop) (s : ResidentLinker.Step) : Prop :=
  isTailCallStep s = false → ∀ decl, D decl → ExtDoes G decl s

/-! ### Tracking `.block l [.call (.declaration decl)]` through non-target steps -/

/-- A function transformation preserves blocks calling only declarations in `P`
(with zero runtime operations). -/
structure ExtBeside (P : Name → Prop) (f g : Fir.Wasm.Function) : Prop where
  name : g.name = f.name
  cells : Cells g
  stays : ∀ (j : Nat) l b, f.body[j]? = some (.block l b) → Calls P b →
    g.body[j]? = some (.block l b)

/-- Array-level preservation of `ExtBeside P` at identical indices. -/
def ExtTrack (P : Name → Prop) (a b : Array Fir.Wasm.Function) : Prop :=
  ∀ (i : Nat) f, a[i]? = some f → Cells f → ∃ g, b[i]? = some g ∧ ExtBeside P f g

private theorem ExtBeside.refl {P : Name → Prop} {f : Fir.Wasm.Function} (c : Cells f) :
    ExtBeside P f f :=
  ⟨rfl, c, fun _ _ _ h _ => h⟩

private theorem ExtBeside.trans {P : Name → Prop} {f g h : Fir.Wasm.Function}
    (a : ExtBeside P f g) (b : ExtBeside P g h) : ExtBeside P f h :=
  ⟨b.name.trans a.name, b.cells, fun j l p at_ c => b.stays j l p (a.stays j l p at_ c) c⟩

private theorem ExtTrack.refl {P : Name → Prop} (a : Array Fir.Wasm.Function) : ExtTrack P a a :=
  fun _ f at_ c => ⟨f, at_, .refl c⟩

private theorem ExtTrack.trans {P : Name → Prop} {a b c : Array Fir.Wasm.Function}
    (x : ExtTrack P a b) (y : ExtTrack P b c) : ExtTrack P a c := fun i f at_ cf => by
  obtain ⟨g, atg, fg⟩ := x i f at_ cf
  obtain ⟨h, ath, gh⟩ := y i g atg fg.cells
  exact ⟨h, ath, fg.trans gh⟩

private theorem ExtTrack.append {P : Name → Prop} {a b : Array Fir.Wasm.Function}
    (c : Array Fir.Wasm.Function) (x : ExtTrack P a b) : ExtTrack P a (b ++ c) := fun i f at_ cf => by
  obtain ⟨g, atg, fg⟩ := x i f at_ cf
  exact ⟨g, by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp atg).1]; exact atg, fg⟩

private theorem ExtTrack.push {P : Name → Prop} {a b : Array Fir.Wasm.Function}
    (c : Fir.Wasm.Function) (x : ExtTrack P a b) : ExtTrack P a (b.push c) := by
  rw [Array.push_eq_append]; exact x.append _

private theorem ExtTrack.map {P : Name → Prop} {a : Array Fir.Wasm.Function}
    {φ : Fir.Wasm.Function → Fir.Wasm.Function}
    (h : ∀ f, Cells f → ExtBeside P f (φ f)) : ExtTrack P a (a.map φ) :=
  fun i f at_ cf => ⟨φ f, by rw [Array.getElem?_map, at_]; rfl, h f cf⟩

private theorem ExtTrack.mapM {P : Name → Prop} {ε : Type} {a b : Array Fir.Wasm.Function}
    {φ : Fir.Wasm.Function → Except ε Fir.Wasm.Function}
    (h : ∀ f g, Cells f → φ f = .ok g → ExtBeside P f g) (ok : a.mapM φ = .ok b) :
    ExtTrack P a b := fun i f at_ cf => by
  have list : ∀ (xs ys : List Fir.Wasm.Function), xs.mapM φ = .ok ys →
      ∀ (i : Nat) f, xs[i]? = some f → ∃ g, ys[i]? = some g ∧ φ f = .ok g := by
    intro xs
    induction xs with
    | nil => intro _ _ i f at_; simp at at_
    | cons x xs ih =>
      intro ys ok i f at_
      rw [List.mapM_cons] at ok
      obtain ⟨y, hy, ok⟩ := bind_ok ok
      obtain ⟨zs, hz, ok⟩ := bind_ok ok
      cases ok
      cases i with
      | zero => cases at_; exact ⟨y, rfl, hy⟩
      | succ i => exact ih zs hz i f at_
  obtain ⟨g, at_, eq⟩ := list _ _ (FirTalos.Binary.CompiledAbi.mapM_at ok) i f (by simpa using at_)
  exact ⟨g, by simpa using at_, h f g cf eq⟩

private theorem ExtTrack.foldlM {P : Name → Prop} {ε α : Type}
    {φ : Array Fir.Wasm.Function → α → Except ε (Array Fir.Wasm.Function)}
    (each : ∀ a x b, φ a x = .ok b → ExtTrack P a b) {xs : Array α}
    {a b : Array Fir.Wasm.Function} (ok : xs.foldlM φ a = .ok b) : ExtTrack P a b := by
  rw [← Array.foldlM_toList] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; exact .refl _
  | cons x xs ih =>
    intro a ok
    rw [List.foldlM_cons] at ok
    obtain ⟨c, first, ok⟩ := bind_ok ok
    exact (each _ _ _ first).trans (ih ok)

private theorem ExtTrack.forInOf {P : Name → Prop} {ε α σ : Type}
    (π : σ → Array Fir.Wasm.Function) {φ : α → σ → Except ε (ForInStep σ)}
    (each : ∀ x a r, φ x a = .ok r → ExtTrack P (π a) (π r.value)) {xs : Array α}
    {a b : σ} (ok : forIn xs a φ = .ok b) : ExtTrack P (π a) (π b) := by
  rw [← Array.toArray_toList (xs := xs)] at ok
  simp only [List.forIn_toArray] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; exact .refl _
  | cons x xs ih =>
    intro a ok
    rw [List.forIn_cons] at ok
    obtain ⟨r, first, ok⟩ := bind_ok ok
    have one := each _ _ _ first
    cases r with
    | done c => cases ok; exact one
    | yield c => exact one.trans (ih ok)

private theorem ExtTrack.forIn {P : Name → Prop} {ε α : Type}
    {φ : α → Array Fir.Wasm.Function → Except ε (ForInStep (Array Fir.Wasm.Function))}
    (each : ∀ x a r, φ x a = .ok r → ExtTrack P a r.value) {xs : Array α}
    {a b : Array Fir.Wasm.Function} (ok : forIn xs a φ = .ok b) : ExtTrack P a b :=
  ExtTrack.forInOf id each ok

private theorem extBeside_of_rewriter {P : Name → Prop} {φ : Instruction → Instruction}
    (w : Rewriter φ)
    (calls : ∀ n, P n → φ (.call (.declaration n)) = .call (.declaration n))
    (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside P f { f with body := f.body.map φ } where
  name := rfl
  cells := ⟨cf.name, fun i mem => by
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := cf.blocks j inside
    exact ⟨l, b.map φ, w.block l b⟩⟩
  stays j l b at_ c := by
    rw [List.getElem?_map, at_]
    exact congrArg some ((w.block l b).trans (congrArg (Fir.Wasm.Instruction.block l)
      (w.fixed calls (W := fun _ => False) (fun _ h => h.elim) b c)))

private theorem extBeside_of_rewriterMany {P : Name → Prop}
    {ψ : List Instruction → List Instruction} {φ : Instruction → List Instruction}
    (w : RewriterMany ψ φ)
    (calls : ∀ n, P n → φ (.call (.declaration n)) = [.call (.declaration n)])
    (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside P f { f with body := ψ f.body } := by
  have shape : ψ f.body = f.body.map fun i => (φ i).headD i := by
    rw [w.list]
    have key : ∀ p : List Instruction, (∀ i ∈ p, ∃ l b, i = .block l b) →
        p.flatMap φ = p.map fun i => (φ i).headD i := by
      intro p
      induction p with
      | nil => intro _; rfl
      | cons i p ih =>
        intro all
        obtain ⟨l, b, rfl⟩ := all i (by simp)
        rw [List.flatMap_cons, List.map_cons, ih fun j mem => all j (by simp [mem]), w.block]
        rfl
    exact key _ cf.blocks
  refine ⟨rfl, ⟨cf.name, ?_⟩, ?_⟩
  · rw [shape]
    intro i mem
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := cf.blocks j inside
    exact ⟨l, ψ b, by simp [w.block]⟩
  · intro j l b at_ c
    rw [shape, List.getElem?_map, at_]
    simp [w.block, w.fixed calls (W := fun _ => False) (fun _ h => h.elim) b c]

/-- Call-site rewrites whose targets avoid `P` preserve `ExtTrack P`. -/
private def ExtOutside (P : Name → Prop) (r : Array ResidentCallSite.Rewrite) : Prop :=
  ∀ x ∈ r, ∀ n, P n → x.target ≠ .declaration n

private theorem ExtOutside.filter {P : Name → Prop} {r : Array ResidentCallSite.Rewrite}
    (h : ExtOutside P r) (p : ResidentCallSite.Rewrite → Bool) : ExtOutside P (r.filter p) :=
  fun x mem => h x (Array.mem_filter.mp mem).1

private theorem ExtOutside.ite {P : Name → Prop} {r : Array ResidentCallSite.Rewrite}
    (h : ExtOutside P r) (c : Bool) : ExtOutside P (if c then r else #[]) := by
  cases c
  · intro x mem; simp at mem
  · exact h

section CallSiteExtTrack
open private rewriteInstructions rewriteInstruction from Fir.Wasm.Emit.ResidentCallSite
open Fir.Wasm.Emit.ResidentCallSite (rewriteFunction)

private theorem extTrack_callSites {P : Name → Prop} {r : Array ResidentCallSite.Rewrite}
    (out : ExtOutside P r) {m : Fir.Wasm.Module} {b : Array Fir.Wasm.Function}
    (ok : ResidentCallSite.rewriteModuleFunctions r m = .ok b) :
    ExtTrack P m.functions b := by
  unfold ResidentCallSite.rewriteModuleFunctions at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  refine ExtTrack.mapM (fun f g cf hg => ?_) ok
  unfold rewriteFunction at hg
  obtain ⟨x, reserved, hg⟩ := bind_ok hg
  cases hg
  have hRef := refine_same r f
  have hRefBeside : ExtBeside P f (ResidentCallSite.refineFunctionLocals r f) :=
    ⟨hRef.name, ⟨by rw [hRef.name]; exact cf.name, by rw [hRef.body]; exact cf.blocks⟩,
      fun j l p at_ _ => by rw [hRef.body]; exact at_⟩
  have hResKeep := FirTalos.Linker.reserveLocals_keeps reserved
  have hResBody : x.body = (ResidentCallSite.refineFunctionLocals r f).body := by
    rw [hResKeep.body, FirTalos.Linker.subst_keep]
  have hResBeside : ExtBeside P (ResidentCallSite.refineFunctionLocals r f) x :=
    ⟨hResKeep.name,
      ⟨by rw [hResKeep.name]; exact hRefBeside.cells.name,
        by rw [hResBody]; exact hRefBeside.cells.blocks⟩,
      fun j l p at_ _ => by rw [hResBody]; exact at_⟩
  have hRewrite : ExtBeside P x { x with body := rewriteInstructions r x.body } := by
    refine extBeside_of_rewriterMany (φ := rewriteInstruction r)
      (by rewriterMany rewriteInstructions rewriteInstruction) (fun n hn => ?_) x hResBeside.cells
    rw [rewriteInstruction]
    have hNone : r.find? (·.target == .declaration n) = none := by
      rw [Array.find?_eq_none]
      exact fun y mem eq => out y mem n hn (beq_iff_eq.mp eq)
    rw [hNone]
  exact (hRefBeside.trans hResBeside).trans hRewrite
end CallSiteExtTrack

/-- Any `ExtTrack (· = decl)` step gives `ExtDoes G decl step` (leaves the probe
block `[.call (.declaration decl)]` untouched). -/
private theorem extDoes_of_extTrack {G : ExtMaker} {decl : Name} {step : ResidentLinker.Step}
    (h : ∀ m, Post (fun out => ExtTrack (· = decl) m.functions out.functions)
      (applyStep false step m)) :
    ExtDoes G decl step := fun m out ok =>
  ⟨_, .inl rfl, fun i f at_ cf => by
    obtain ⟨g, atg, bes⟩ := h m out ok i f at_ cf
    exact ⟨g, atg, fun j l block => bes.stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩)⟩⟩

private theorem extAbsent {ds : Array Name} (none : ds.all (fun n => !allPureFixedWidthDecls.contains n) = true)
    {n : Name} (h : PureFixedWidthExt n) : ds.contains n = false := by
  rw [Bool.eq_false_iff]
  intro mem
  have := Array.all_eq_true_iff_forall_mem.mp none n (Array.contains_iff_mem.mp mem)
  simp [PureFixedWidthExt] at h
  simp [h] at this

private theorem extAbsent_filter {ds : Array Name}
    (none : ds.all (fun n => !allPureFixedWidthDecls.contains n) = true) (p : Name → Bool) :
    (ds.filter p).all (fun n => !allPureFixedWidthDecls.contains n) = true := by
  rw [Array.all_eq_true_iff_forall_mem] at none ⊢
  exact fun n mem => none n (Array.mem_filter.mp mem).1

private theorem extOutside_of {r : Array ResidentCallSite.Rewrite}
    (h : (r.all fun x => match x.target with
      | .declaration n => !allPureFixedWidthDecls.contains n
      | _ => true) = true) :
    ExtOutside PureFixedWidthExt r := by
  intro x mem n hn eq
  have hX := Array.all_eq_true_iff_forall_mem.mp h x mem
  rw [eq] at hX
  simp [PureFixedWidthExt] at hn
  simp [hn] at hX

/-! ### Disjointness of all non-FixedWidth / non-USize emitter registries from `PureFixedWidthExt` -/

private theorem numeric_disjoint_fw :
    (ResidentNumeric.externalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem numeric_extNames_disjoint_fw :
    ((ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).all fun n =>
      !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem hash_disjoint_fw :
    (ResidentHash.externalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem string_disjoint_fw :
    (ResidentString.externalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem string_avail_disjoint_fw :
    (ResidentString.availableExternalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem natArith_disjoint_fw :
    (ResidentNatArithmetic.externalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem float_disjoint_fw :
    (ResidentFloat.externalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem array_disjoint_fw :
    (ResidentArray.externalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem array_avail_disjoint_fw :
    (ResidentArray.availableExternalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem byteArray_disjoint_fw :
    (ResidentByteArray.externalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem fallback_disjoint_fw :
    (ResidentFallback.externalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel
private theorem scalarBox_disjoint_fw :
    (ResidentScalarBox.externalDeclarations.all fun n => !allPureFixedWidthDecls.contains n) = true := by
  decide +kernel

private theorem runtime_extOutside : ExtOutside PureFixedWidthExt ResidentRuntime.callSiteRewrites :=
  extOutside_of (by decide +kernel)
private theorem natArith_extOutside : ExtOutside PureFixedWidthExt ResidentNatArithmetic.callSiteRewrites :=
  extOutside_of (by decide +kernel)
private theorem natShift_extOutside : ExtOutside PureFixedWidthExt ResidentNatShift.callSiteRewrites :=
  extOutside_of (by decide +kernel)
private theorem usize_extOutside : ExtOutside PureFixedWidthExt ResidentUSize.callSiteRewrites :=
  extOutside_of (by decide +kernel)
private theorem array_extOutside : ExtOutside PureFixedWidthExt ResidentArray.trustedCallSiteRewrites :=
  extOutside_of (by decide +kernel)
open Fir.Wasm.Emit.ResidentBigNumeric (internalCallSiteRewrites) in
private theorem big_extOutside : ExtOutside PureFixedWidthExt internalCallSiteRewrites :=
  extOutside_of (by decide +kernel)

private theorem pure_ne_named {n target : Name} (h : PureFixedWidthExt n)
    (hOut : allPureFixedWidthDecls.contains target = false) : n ≠ target := by
  rintro rfl
  unfold PureFixedWidthExt at h
  rw [h] at hOut; cases hOut

private theorem ExtTrack.imp {P Q : Name → Prop} {a b : Array Fir.Wasm.Function}
    (h : ∀ n, P n → Q n) (t : ExtTrack Q a b) : ExtTrack P a b := fun i f at_ cf => by
  obtain ⟨g, atg, bes⟩ := t i f at_ cf
  exact ⟨g, atg, bes.name, bes.cells, fun j l p atp cp => bes.stays j l p atp (cp.imp h _)⟩

local macro "ext_added" : tactic => `(tactic| repeat' first
  | with_reducible exact ExtTrack.refl _
  | refine ExtTrack.append _ ?_
  | refine ExtTrack.push _ ?_
  | split)

/-! ### `ExtTrack PureFixedWidthExt` for every non-target, non-tail-call, non-`cacheSets` step -/

section NonTargetSteps

private theorem extTrack_allocator (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentAllocator.install m false) := by
  unfold ResidentAllocator.install
  simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentConstructor
open Fir.Wasm.Emit.ResidentConstructor (installBinding)
private theorem ctor_extRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFixedWidthExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by exact .mapCalls _ _)
    (fun _ _ => by simp [rewriteInstruction, Instruction.mapCalls]) f cf

private theorem ctor_extInstalls {a b : Array Fir.Wasm.Function} {x : _}
    (ok : installBinding a x = .ok b) : ExtTrack PureFixedWidthExt a b := by
  have : Post (fun b => ExtTrack PureFixedWidthExt a b) (installBinding a x) := by
    unfold installBinding; post; all_goals ext_added
  exact this _ ok

private theorem extTrack_constructors (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentConstructor.internalizeConstructors m false) := by
  unfold ResidentConstructor.internalizeConstructors
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    exact .trans (ExtTrack.map (ctor_extRewrites _))
      (ExtTrack.foldlM (fun _ _ _ => ctor_extInstalls) (by assumption))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentLiteral
open Fir.Wasm.Emit.ResidentLiteral (installBinding internalizeMatching)
private theorem lit_extRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFixedWidthExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by exact .mapCalls _ _)
    (fun _ _ => by simp [rewriteInstruction, Instruction.mapCalls]) f cf

private theorem lit_extInstalls {a b : Array Fir.Wasm.Function} {x : _}
    (ok : installBinding a x = .ok b) : ExtTrack PureFixedWidthExt a b := by
  have : Post (fun b => ExtTrack PureFixedWidthExt a b) (installBinding a x) := by
    unfold installBinding; post; all_goals ext_added
  exact this _ ok

private theorem extTrack_literals (p : RuntimeOp → Bool) (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (internalizeMatching p m false) := by
  unfold internalizeMatching
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    exact .trans (ExtTrack.map (lit_extRewrites _))
      (ExtTrack.foldlM (fun _ _ _ => lit_extInstalls) (by assumption))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentScalarBox
open Fir.Wasm.Emit.ResidentScalarBox (installBinding)
private theorem box_extRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFixedWidthExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by exact .mapCalls _ _)
    (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, extAbsent scalarBox_disjoint_fw hn]; rfl) f cf

private theorem box_extInstalls {a b : Array Fir.Wasm.Function} {x : _}
    (ok : installBinding a x = .ok b) : ExtTrack PureFixedWidthExt a b := by
  have : Post (fun b => ExtTrack PureFixedWidthExt a b) (installBinding a x) := by
    unfold installBinding; post; all_goals ext_added
  exact this _ ok

private theorem extTrack_scalarBoxes_ops (m : Fir.Wasm.Module) (ops : Array RuntimeOp) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentScalarBox.internalizeOperations m ops false) := by
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    ext_added
    all_goals
      exact .trans (ExtTrack.map (box_extRewrites _))
        (ExtTrack.foldlM (fun _ _ _ => box_extInstalls) (by assumption))

private theorem extTrack_scalarBoxes (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentScalarBox.internalizeAvailable m false) :=
  extTrack_scalarBoxes_ops m _
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentReferenceCount
private theorem inc_extRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFixedWidthExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by exact .mapCalls _ _)
    (fun _ _ => by simp [rewriteInstruction, Instruction.mapCalls]) f cf

private theorem extTrack_increments (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentReferenceCount.internalizeIncrements m false) := by
  unfold ResidentReferenceCount.internalizeIncrements
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine ((ExtTrack.refl _).push _).trans
      ((ExtTrack.map (inc_extRewrites _)).trans
        (ExtTrack.forIn (fun x a r ok => ?_) (by assumption)))
    revert r
    change Post (fun r : ForInStep (Array Fir.Wasm.Function) => ExtTrack PureFixedWidthExt a r.value) _
    post; all_goals ext_added
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementInstructions)
private theorem specialize_extFixed (ls : LocalKinds) :
    ∀ p, Calls PureFixedWidthExt p → specializeCheckedDecrementInstructions ls p = p
  | [], _ => by rw [specializeCheckedDecrementInstructions]
  | i :: is, ok => by
    rw [Calls] at ok
    have rest := specialize_extFixed ls is ok.2
    have away : ∀ a o q, is ≠ .call (.runtime (.dec a true o)) :: q := by
      intro a o q e; rw [e, Calls, CallsOne] at ok; exact ok.2.1
    cases i
    case block l b =>
      rw [CallsOne] at ok
      rw [specializeCheckedDecrementInstructions, rest, specialize_extFixed ls b ok.1]
    case loop l b =>
      rw [CallsOne] at ok
      rw [specializeCheckedDecrementInstructions, rest, specialize_extFixed ls b ok.1]
    case ifElse a b =>
      rw [CallsOne] at ok
      rw [specializeCheckedDecrementInstructions, rest,
        specialize_extFixed ls a ok.1.1, specialize_extFixed ls b ok.1.2]
    all_goals
      rw [specializeCheckedDecrementInstructions, rest] <;>
        first | (intros; contradiction) | (intros; exact away _ _ _ (by assumption))
termination_by p => sizeOf p

private theorem rel_extRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFixedWidthExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by exact .mapCalls _ _)
    (fun _ _ => by simp [rewriteInstruction, Instruction.mapCalls]) f cf

private theorem extTrack_releases (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentRelease.internalizeReleases m false) := by
  unfold ResidentRelease.internalizeReleases
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    ext_added
    all_goals
      refine (ExtTrack.map fun f cf => ?_).trans
        (ExtTrack.map (rel_extRewrites _))
      have hBlk := specialize_blocks (ResidentRelease.droppableKinds f) f.body cf.blocks
      refine ⟨rfl, ⟨cf.name, ?_⟩, ?_⟩
      · intro i mem
        rw [show (ResidentRelease.specializeCheckedDecrementFunction f).body =
          specializeCheckedDecrementInstructions (ResidentRelease.droppableKinds f) f.body from rfl,
          hBlk] at mem
        obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
        obtain ⟨l, b, rfl⟩ := cf.blocks j inside
        exact ⟨l, _, rfl⟩
      · intro j l b at_ c
        change (specializeCheckedDecrementInstructions (ResidentRelease.droppableKinds f) f.body)[j]? = _
        rw [hBlk, List.getElem?_map, at_, Option.map_some]
        dsimp only
        rw [specialize_extFixed _ b c]
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentMutation
open Fir.Wasm.Emit.ResidentMutation (internalizeBindings)
private theorem mut_extRewrites (bs : _) (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFixedWidthExt f { f with body := f.body.map (rewriteInstruction bs) } :=
  extBeside_of_rewriter (by exact .mapCalls _ _)
    (fun _ _ => by simp [rewriteInstruction, Instruction.mapCalls]) f cf

private theorem extTrack_mutation_bindings (bs : _) (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (internalizeBindings bs m) := by
  unfold internalizeBindings
  post
  all_goals
    refine (ExtTrack.map (mut_extRewrites _)).trans
      (ExtTrack.forIn (fun x a r ok => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep (Array Fir.Wasm.Function) => ExtTrack PureFixedWidthExt a r.value) _
    post; all_goals ext_added

private theorem extTrack_setters (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentMutation.internalizeSetters m false) := by
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post; all_goals exact extTrack_mutation_bindings _ _ _ ‹_›

private theorem extTrack_tagSetters (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentMutation.internalizeTagSetters m false) := by
  unfold ResidentMutation.internalizeTagSetters
  simp only [Bool.false_eq_true, ite_false]
  post; all_goals exact extTrack_mutation_bindings _ _ _ ‹_›
end

section
open private rewriteInstructions rewriteInstruction from Fir.Wasm.Emit.ResidentClosureAllocation
private theorem extTrack_partialApplications (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentClosureAllocation.internalizePartialApplications m false) := by
  unfold ResidentClosureAllocation.internalizePartialApplications
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    ext_added
    all_goals exact ExtTrack.map (extBeside_of_rewriterMany (φ := rewriteInstruction _)
      (by rewriterMany rewriteInstructions rewriteInstruction)
      (fun n _ => by rw [rewriteInstruction] <;> simp))
end

section
open private internalizeOperation internalizeOperationWithCallSiteRewrites
  installClosureApplicationGlobals rewriteRuntimeInstructionBatch
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (internalizeOperationUnchecked internalizeOperationsUnchecked
  validateOutput rewriteRuntimeInstruction)

private theorem extTrack_runtime_output {a : Array Fir.Wasm.Function} (m : Fir.Wasm.Module)
    (h : ExtTrack PureFixedWidthExt a m.functions) :
    Post (fun out => ExtTrack PureFixedWidthExt a out.functions) (validateOutput false m) := by
  unfold validateOutput; simp only [Bool.false_eq_true, ite_false]; exact .pure h

private theorem extTrack_runtime_op (op : RuntimeOp) (n : Name) (f : Fir.Wasm.Function) (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (internalizeOperationUnchecked op n f m) := by
  unfold internalizeOperationUnchecked
  post
  all_goals
    ext_added
    all_goals exact ExtTrack.map (extBeside_of_rewriter (φ := rewriteRuntimeInstruction _ _)
      (Rewriter.mapCalls _ _)
      (fun d _ => by simp [rewriteRuntimeInstruction, Instruction.mapCalls]))

private theorem extTrack_runtime_batch (bs : _) (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure (.refl _)) (fun _ => ?_)
  post
  all_goals
    refine (ExtTrack.map (extBeside_of_rewriter (φ := rewriteRuntimeInstructionBatch _)
      (Rewriter.mapCalls _ _)
      (fun d _ => by simp [rewriteRuntimeInstructionBatch, Instruction.mapCalls]))).trans
      (ExtTrack.forInOf Prod.fst (fun x a r ok => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep _ => ExtTrack PureFixedWidthExt _ _) _
    post
    all_goals first | exact ExtTrack.refl _ | exact (ExtTrack.refl _).push _

private theorem extTrack_getTag (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentRuntime.internalizeGetTag m false) := by
  unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
  post
  rename_i first _ e
  have kept := extTrack_runtime_op .getTag _ _ _ _ e
  exact extTrack_runtime_output _
    ((Post.mapError (P := fun b => ExtTrack PureFixedWidthExt m.functions b)
      (fun _ => extTrack_callSites runtime_extOutside) _ (by assumption)).trans kept)

private theorem extTrack_isShared (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentRuntime.internalizeIsShared m false) := by
  unfold ResidentRuntime.internalizeIsShared internalizeOperation
  post
  exact extTrack_runtime_output _ (extTrack_runtime_op .isShared _ _ _ _ ‹_›)

private theorem extTrack_getObjTagNat (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentRuntime.internalizeGetObjTagNat m false) := by
  unfold ResidentRuntime.internalizeGetObjTagNat
  post; all_goals first | exact extTrack_runtime_output _ ((ExtTrack.refl _).push _) | ext_added

private theorem extTrack_readProjections (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentRuntime.internalizeReadProjections m false) := by
  unfold ResidentRuntime.internalizeReadProjections
  post
  exact extTrack_runtime_output _ (extTrack_runtime_batch _ _ _ ‹_›)

private theorem extTrack_closureProjections (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentRuntime.internalizeClosureProjections m false) := by
  unfold ResidentRuntime.internalizeClosureProjections
  have same : ∀ (c : Bool) g, (if c then installClosureApplicationGlobals m else (m, g)).1.functions = m.functions := by
    intro c g; cases c <;> rfl
  post
  all_goals
    have kept := extTrack_runtime_batch _ _ _ ‹_›
    rw [same] at kept
    exact extTrack_runtime_output _ kept

private theorem extTrack_closureMatches (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentRuntime.internalizeClosureMatches m false) := by
  unfold ResidentRuntime.internalizeClosureMatches
  post
  all_goals first
    | with_reducible exact ExtTrack.refl _
    | rename_i e
      have kept := extTrack_runtime_batch _ _ _ e
      first | exact extTrack_runtime_output _ kept
            | exact extTrack_runtime_output _ (((ExtTrack.refl _).push _).trans kept)
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNumeric
private theorem extTrack_numeric (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentNumeric.internalize m false) := by
  unfold ResidentNumeric.internalize; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
      (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, extAbsent (extAbsent_filter numeric_disjoint_fw _) hn]; rfl))

private theorem extTrack_numericAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentNumeric.internalizeAvailable m false) := by
  unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
      (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, extAbsent (extAbsent_filter numeric_disjoint_fw _) hn]; rfl))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentBigNumeric
open Fir.Wasm.Emit.ResidentBigNumeric (rewriteFunction replacementNames)
private theorem big_ext_replaced (n : Name) (h : PureFixedWidthExt n) :
    replacementNames.get? n = none := by
  have out : ∀ d ∈ ResidentNumeric.externalDeclarations, ResidentNumeric.externalName d ≠ n := by
    intro d mem e
    have hD := Array.all_eq_true_iff_forall_mem.mp numeric_extNames_disjoint_fw
      (ResidentNumeric.externalName d) (Array.mem_map_of_mem mem)
    rw [e] at hD
    simp [PureFixedWidthExt] at h
    simp [h] at hD
  unfold replacementNames
  rw [← Array.foldl_toList]
  have key : ∀ (xs : List Name) (a : Std.HashMap Name Name),
      (∀ d ∈ xs, ResidentNumeric.externalName d ≠ n) → a.get? n = none →
      (xs.foldl (fun names d => names.insert (ResidentNumeric.externalName d) (ResidentBigNumeric.externalName d)) a).get? n = none := by
    intro xs
    induction xs with
    | nil => intro a _ h; exact h
    | cons x xs ih =>
      intro a out h
      refine ih _ (fun d mem => out d (by simp [mem])) ?_
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      have := out x (by simp)
      simpa [this] using h
  exact key _ _ (fun d mem => out d (by simpa using mem)) (by simp)

private theorem extTrack_bigNumeric (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentBigNumeric.internalize m false) := by
  unfold ResidentBigNumeric.internalize; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact (Post.mapError (P := fun b => ExtTrack PureFixedWidthExt m.functions b)
      (fun _ => extTrack_callSites big_extOutside) _ (by assumption)).trans
      (ExtTrack.map (extBeside_of_rewriter (φ := rewriteInstruction replacementNames)
        (Rewriter.mapCalls _ _) (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, big_ext_replaced n hn]; rfl)))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic
private theorem extTrack_natArith (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentNatArithmetic.internalizeAvailable m false) := by
  unfold ResidentNatArithmetic.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact (Post.mapError (P := fun b => ExtTrack PureFixedWidthExt m.functions b)
      (fun _ => extTrack_callSites (natArith_extOutside.filter _)) _ (by assumption)).trans
      (ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
        (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, extAbsent (extAbsent_filter natArith_disjoint_fw _) hn]; rfl)))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatMod
private theorem extTrack_natMod (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentNatMod.internalize m false) := by
  unfold ResidentNatMod.internalize; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
      (fun n hn => by
        rw [rewriteInstruction, Instruction.mapCalls, ite_eq_right]
        intro e; exact pure_ne_named hn (by decide +kernel) (beq_iff_eq.mp e)))

private theorem extTrack_natModAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentNatMod.internalizeAvailable m false) := by
  unfold ResidentNatMod.internalizeAvailable; post
  all_goals first | exact extTrack_natMod _ | ext_added
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift
private theorem extTrack_natShift (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentNatShift.internalizeAvailable m false) := by
  unfold ResidentNatShift.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact (Post.mapError (P := fun b => ExtTrack PureFixedWidthExt m.functions b)
      (fun _ => extTrack_callSites (natShift_extOutside.ite _)) _ (by assumption)).trans
      (ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
        (fun n hn => by
          rw [rewriteInstruction, Instruction.mapCalls, ite_eq_right, ite_eq_right] <;>
            intro e <;>
            exact pure_ne_named hn (by decide +kernel) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).2))))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentPlatform
private theorem extTrack_platform (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentPlatform.internalizeAvailable m false) := by
  unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
  simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
      (fun n hn => by
        rw [rewriteInstruction, Instruction.mapCalls, ite_eq_right]
        intro e; exact pure_ne_named hn (by decide +kernel) (beq_iff_eq.mp e)))
end

private theorem extTrack_ensureString (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentString.ensureHelpers m ds) := by
  unfold ResidentString.ensureHelpers; post; all_goals ext_added

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentName
private theorem extTrack_name (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentName.internalizeAvailable m false) := by
  unfold ResidentName.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact (Post.mapError (extTrack_ensureString _ _) _ (by assumption)).trans
      (ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
        (fun n hn => by
          rw [rewriteInstruction, Instruction.mapCalls, ite_eq_right]
          intro e; exact pure_ne_named hn (by decide +kernel) (beq_iff_eq.mp e))))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentHash
private theorem extTrack_hash (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentHash.internalizeAvailable m false) := by
  unfold ResidentHash.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals first
    | exact ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
        (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, extAbsent (extAbsent_filter hash_disjoint_fw _) hn]; rfl))
    | exact (Post.mapError (extTrack_ensureString _ _) _ (by assumption)).trans
        (ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
          (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, extAbsent (extAbsent_filter hash_disjoint_fw _) hn]; rfl)))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentString
open Fir.Wasm.Emit.ResidentString (internalizeSelected)
private theorem str_extRewrites (ds : Array Name)
    (hDisj : ds.all (fun n => !allPureFixedWidthDecls.contains n) = true)
    (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFixedWidthExt f { f with body := f.body.map (rewriteInstruction ds) } :=
  extBeside_of_rewriter (by exact .mapCalls _ _)
    (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, extAbsent hDisj hn]; rfl) f cf

private theorem extTrack_stringSelected (m : Fir.Wasm.Module) (ds : Array Name)
    (hDisj : ds.all (fun n => !allPureFixedWidthDecls.contains n) = true) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (internalizeSelected m ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals first
    | exact ExtTrack.map (str_extRewrites ds hDisj)
    | exact ((Post.mapError (extTrack_increments _) _ (by assumption)).trans
        (Post.mapError (extTrack_scalarBoxes_ops _ _) _ (by assumption))).trans
        (ExtTrack.map (str_extRewrites ds hDisj))
    | exact (Post.mapError (extTrack_increments _) _ (by assumption)).trans
        (ExtTrack.map (str_extRewrites ds hDisj))
    | exact (Post.mapError (extTrack_scalarBoxes_ops _ _) _ (by assumption)).trans
        (ExtTrack.map (str_extRewrites ds hDisj))

private theorem extTrack_stringStrict (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentString.internalize m false) :=
  extTrack_stringSelected m _ string_disjoint_fw

private theorem extTrack_stringAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentString.internalizeAvailable m false) := by
  unfold ResidentString.internalizeAvailable; post
  all_goals first
    | exact extTrack_stringSelected _ _ (extAbsent_filter string_avail_disjoint_fw _)
    | ext_added
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentFallback
open Fir.Wasm.Emit.ResidentFallback (internalizeSelected)
private theorem extTrack_fallbackSelected (m : Fir.Wasm.Module) (ds : Array Name)
    (hDisj : ds.all (fun n => !allPureFixedWidthDecls.contains n) = true) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (internalizeSelected m ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
      (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, extAbsent hDisj hn]; rfl))

private theorem extTrack_fallbacks (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentFallback.internalize m false) := by
  unfold ResidentFallback.internalize; post
  all_goals first | exact extTrack_fallbackSelected _ _ fallback_disjoint_fw | ext_added

private theorem extTrack_fallbacksAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentFallback.internalizeAvailable m false) := by
  unfold ResidentFallback.internalizeAvailable; post
  all_goals first | exact extTrack_fallbackSelected _ _ (extAbsent_filter fallback_disjoint_fw _) | ext_added
end

section
open private rewriteExternalInstruction from Fir.Wasm.Emit.ResidentFloat
open Fir.Wasm.Emit.ResidentFloat (rewriteRuntimeInstruction internalizeRuntimeOne
  internalizeRuntime)
private theorem extTrack_floatOne (m : Fir.Wasm.Module) (op : RuntimeOp) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (internalizeRuntimeOne m op) := by
  unfold internalizeRuntimeOne; post; all_goals ext_added; all_goals
    exact ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
      (fun n _ => by simp [rewriteRuntimeInstruction, Instruction.mapCalls]))

private theorem extTrack_floatRuntime (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (internalizeRuntime m) := by
  unfold internalizeRuntime
  intro out ok
  dsimp only at ok
  rw [← Array.foldlM_toList] at ok
  revert ok
  generalize (Array.toList _) = xs
  intro ok
  induction xs generalizing m with
  | nil => cases ok; exact .refl _
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨c, first, ok⟩ := bind_ok ok
    exact (extTrack_floatOne _ _ _ first).trans (ih _ ok)

private theorem extTrack_floatStrict (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentFloat.internalize m false) := by
  unfold ResidentFloat.internalize; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact (extTrack_floatRuntime _ _ (by assumption)).trans
      (ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
        (fun n hn => by rw [rewriteExternalInstruction, Instruction.mapCalls, extAbsent float_disjoint_fw hn]; rfl)))

private theorem extTrack_floatAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentFloat.internalizeAvailable m false) := by
  unfold ResidentFloat.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact (extTrack_floatRuntime _ _ (by assumption)).trans
      (ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
        (fun n hn => by rw [rewriteExternalInstruction, Instruction.mapCalls, extAbsent (extAbsent_filter float_disjoint_fw _) hn]; rfl)))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentArray
open Fir.Wasm.Emit.ResidentArray (internalizeSelected)
private theorem arr_extRewrites (ds : Array Name)
    (hDisj : ds.all (fun n => !allPureFixedWidthDecls.contains n) = true)
    (f : Fir.Wasm.Function) (cf : Cells f) :
    ExtBeside PureFixedWidthExt f { f with body := f.body.map (rewriteInstruction ds) } :=
  extBeside_of_rewriter (by exact .mapCalls _ _)
    (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, extAbsent hDisj hn]; rfl) f cf

private theorem extTrack_arraySelected (m : Fir.Wasm.Module) (ds : Array Name)
    (hDisj : ds.all (fun n => !allPureFixedWidthDecls.contains n) = true) (c : _) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (internalizeSelected m ds c false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    refine (Post.mapError (P := fun b => ExtTrack PureFixedWidthExt m.functions b)
      (fun _ => extTrack_callSites ?_) _ (by assumption)).trans
      (ExtTrack.map (arr_extRewrites ds hDisj))
    all_goals
      intro x mem
      first
        | exact array_extOutside.filter _ x mem
        | (simp at mem; done)
        | (split at mem <;> first | exact array_extOutside.filter _ x mem | (simp at mem; done))

private theorem extTrack_arraysStrict (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentArray.internalize m false) := by
  unfold ResidentArray.internalize; post; all_goals exact extTrack_arraySelected _ _ array_disjoint_fw _

private theorem extTrack_arraysTrusted (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentArray.internalizeTrusted m false) := by
  unfold ResidentArray.internalizeTrusted; post; all_goals exact extTrack_arraySelected _ _ array_disjoint_fw _

private theorem extTrack_arraysAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentArray.internalizeAvailable m false) := by
  unfold ResidentArray.internalizeAvailable; post
  all_goals first
    | with_reducible exact ExtTrack.refl _
    | exact extTrack_arraySelected _ _ (extAbsent_filter array_avail_disjoint_fw _) _

private theorem extTrack_arraysAvailTrusted (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentArray.internalizeAvailableTrusted m false) := by
  unfold ResidentArray.internalizeAvailableTrusted; post
  all_goals first
    | with_reducible exact ExtTrack.refl _
    | exact extTrack_arraySelected _ _ (extAbsent_filter array_avail_disjoint_fw _) _
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentByteArray
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected)
private theorem extTrack_byteArraySelected (m : Fir.Wasm.Module) (ds : Array Name)
    (hDisj : ds.all (fun n => !allPureFixedWidthDecls.contains n) = true) (c : _) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (internalizeSelected m ds c false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post; all_goals ext_added; all_goals
    exact ExtTrack.map (extBeside_of_rewriter (by exact .mapCalls _ _)
      (fun n hn => by rw [rewriteInstruction, Instruction.mapCalls, extAbsent hDisj hn]; rfl))

private theorem extTrack_byteArraysAvail (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentByteArray.internalizeAvailable m false) := by
  unfold ResidentByteArray.internalizeAvailable; post
  all_goals first
    | with_reducible exact ExtTrack.refl _
    | exact extTrack_byteArraySelected _ _ (extAbsent_filter byteArray_disjoint_fw _) _
    | exact Post.imp (extTrack_byteArraySelected _ _ (extAbsent_filter byteArray_disjoint_fw _) _)
        fun h => (Post.mapError (extTrack_scalarBoxes_ops _ _) _ (by assumption)).trans h

private theorem extTrack_byteArraysTrusted (m : Fir.Wasm.Module) :
    Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
      (ResidentByteArray.internalizeAvailableTrusted m false) := by
  unfold ResidentByteArray.internalizeAvailableTrusted; post
  all_goals first
    | with_reducible exact ExtTrack.refl _
    | exact extTrack_byteArraySelected _ _ (extAbsent_filter byteArray_disjoint_fw _) _
    | exact Post.imp (extTrack_byteArraySelected _ _ (extAbsent_filter byteArray_disjoint_fw _) _)
        fun h => (Post.mapError (extTrack_scalarBoxes_ops _ _) _ (by assumption)).trans h
end

end NonTargetSteps

/-! ### Active Placement Steps: `.fixedWidthAvailable` and `.usizeAvailable` -/

section ActiveSteps

open private rewriteInstruction from Fir.Wasm.Emit.ResidentFixedWidth in
open Fir.Wasm.Emit.ResidentFixedWidth (internalizeSelected) in
/-- Placement theorem for `ResidentLinker.Step.fixedWidthAvailable`:
- For `decl ∈ pureFixedWidthDecls`: either `decl` is not imported (block stays
  `[.call (.declaration decl)]`) or `decl` is internalized to
  `[.call (.declaration f.name)]` with `f ∈ out.functions` rooted.
- For `decl ∈ pureUSizeDecls`: `decl` is disjoint from
  `ResidentFixedWidth.externalDeclarations`, so its block stays untouched. -/
theorem fixedWidth_does_fixedWidthAvailable {decl : Name} (hPure : PureFixedWidthExt decl) :
    ExtDoes FixedWidthMaker decl .fixedWidthAvailable := by
  intro m out ok
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentFixedWidth.internalizeAvailable at ok
  dsimp only at ok
  set ds := ResidentFixedWidth.externalDeclarations.filter fun d =>
    m.imports.any (·.declaration? == some d)
  by_cases hEmpty : ds.isEmpty = true
  · simp only [hEmpty, ite_true] at ok
    cases ok
    exact ⟨_, .inl rfl, fun i f at_ _ => ⟨f, at_, fun _ _ h => h⟩⟩
  · simp only [hEmpty] at ok
    unfold internalizeSelected at ok
    simp only [Bool.false_eq_true, ite_false] at ok
    have hRes : out.functions =
        (m.functions.map fun fn => { fn with body := fn.body.map (rewriteInstruction ds) }) ++
        (ResidentFixedWidth.functions.filter fun fn => (ds.map ResidentFixedWidth.externalName).contains fn.name) := by
      revert out
      change Post (fun o : Fir.Wasm.Module => o.functions = _) _
      post; all_goals rfl
    have hMapBlock : ∀ (i : Nat) (fn : Fir.Wasm.Function), m.functions[i]? = some fn →
        ∃ g, out.functions[i]? = some g ∧
          ∀ (j : Nat) (l : FVarId), fn.body[j]? = some (.block l [.call (.declaration decl)]) →
            g.body[j]? = some (.block l [rewriteInstruction ds (.call (.declaration decl))]) := by
      intro i fn at_
      have hLt : i < m.functions.size := (Array.getElem?_eq_some_iff.mp at_).1
      refine ⟨{ fn with body := fn.body.map (rewriteInstruction ds) }, ?_, ?_⟩
      · rw [hRes, Array.getElem?_append_left (by simp only [Array.size_map]; exact hLt),
          Array.getElem?_map, at_]; rfl
      · intro j l block
        simp only [List.getElem?_map, block, Option.map_some, rewriteInstruction, Instruction.mapCalls,
          List.map_cons, List.map_nil]
    by_cases hIn : ds.contains decl = true
    · have hMemDs : decl ∈ ds := Array.contains_iff_mem.mp hIn
      have hInFW : decl ∈ pureFixedWidthDecls := by
        rcases pureFixedWidthExt_mem_iff.mp hPure with hFW | hUS
        · exact hFW
        · have hDisj := Array.all_eq_true_iff_forall_mem.mp fixedWidth_usize_disjoint.2 decl hUS
          have hMemExt : decl ∈ ResidentFixedWidth.externalDeclarations := (Array.mem_filter.mp hMemDs).1
          simp at hDisj
          exact absurd hMemExt hDisj
      cases hF : emittedHelper decl with
      | none =>
        have hS := emittedHelper_isSome hPure; rw [hF] at hS; cases hS
      | some helper =>
        have hName := (emittedHelper_name hPure hF).1
        have hInFns := emittedHelper_mem_fixedWidth hInFW hF
        have hNameIn : (ds.map ResidentFixedWidth.externalName).contains helper.name = true := by
          rw [hName, Array.contains_iff_mem]
          exact Array.mem_map_of_mem hMemDs
        have hHelperMem : helper ∈ out.functions := by
          rw [hRes]
          exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hInFns, hNameIn⟩)
        have hRw : rewriteInstruction ds (.call (.declaration decl)) =
            .call (.declaration helper.name) := by
          simp only [rewriteInstruction, Instruction.mapCalls, hIn, ite_true, hName]
        refine ⟨[.call (.declaration helper.name)], .inr ⟨helper, ⟨hPure, hF, rfl⟩,
            emittedHelper_rooted hPure hF hHelperMem,
            by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩⟩, ?_⟩
        intro i fn at_ _
        obtain ⟨g, atg, hBlk⟩ := hMapBlock i fn at_
        exact ⟨g, atg, fun j l block => by rw [← hRw]; exact hBlk j l block⟩
    · have hRw : rewriteInstruction ds (.call (.declaration decl)) = .call (.declaration decl) := by
        have hF : ds.contains decl = false := Bool.eq_false_iff.mpr hIn
        simp only [rewriteInstruction, Instruction.mapCalls, hF, Bool.false_eq_true, ite_false]
      refine ⟨[.call (.declaration decl)], .inl rfl, fun i fn at_ _ => ?_⟩
      obtain ⟨g, atg, hBlk⟩ := hMapBlock i fn at_
      exact ⟨g, atg, fun j l block => by rw [← hRw]; exact hBlk j l block⟩

open private rewriteInstruction from Fir.Wasm.Emit.ResidentUSize in
/-- Placement theorem for `ResidentLinker.Step.usizeAvailable`:
- `ResidentUSize.callSiteRewrites` (`USize.ofNat`, `USize.toNat`) are disjoint
  from `PureFixedWidthExt`, so caller rewrites leave every `PureFixedWidthExt`
  probe block intact.
- For `decl ∈ pureUSizeDecls`: either `decl` is not imported (block stays
  `[.call (.declaration decl)]`) or `decl` is internalized to
  `[.call (.declaration f.name)]` with `f ∈ out.functions` rooted.
- For `decl ∈ pureFixedWidthDecls`: `decl` is disjoint from
  `ResidentUSize.externalDeclarations`, so its block stays untouched. -/
theorem fixedWidth_does_usizeAvailable {decl : Name} (hPure : PureFixedWidthExt decl) :
    ExtDoes FixedWidthMaker decl .usizeAvailable := by
  intro m out ok
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentUSize.internalizeAvailable at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  set present := ResidentUSize.externalDeclarations.filter fun d =>
    m.imports.any (·.declaration? == some d)
  set callerRewrites := ResidentUSize.callSiteRewrites.filter fun rw =>
    match rw.target with
    | .declaration d => present.contains d
    | .runtime _ => false
  have hShape : ∃ cr : Array Fir.Wasm.Function,
      ResidentCallSite.rewriteModuleFunctions callerRewrites m = .ok cr ∧
      out.functions =
        (cr.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) ++
        (ResidentUSize.functions.filter fun fn => (present.map ResidentUSize.externalName).contains fn.name) := by
    revert out
    change Post (fun o : Fir.Wasm.Module => ∃ cr : Array Fir.Wasm.Function,
      ResidentCallSite.rewriteModuleFunctions callerRewrites m = .ok cr ∧
      o.functions = _) _
    post
    all_goals exact ⟨_, FirTalos.Binary.CompiledAbi.mapError_ok ‹_›, rfl⟩
  obtain ⟨cr, hCR, hOutFns⟩ := hShape
  have hTrackCR : ExtTrack PureFixedWidthExt m.functions cr :=
    extTrack_callSites (usize_extOutside.filter _) hCR
  have hMapBlock : ∀ (i : Nat) (fn : Fir.Wasm.Function), m.functions[i]? = some fn → Cells fn →
      ∃ g, out.functions[i]? = some g ∧
        ∀ (j : Nat) (l : FVarId), fn.body[j]? = some (.block l [.call (.declaration decl)]) →
          g.body[j]? = some (.block l [rewriteInstruction present (.call (.declaration decl))]) := by
    intro i fn at_ cf
    obtain ⟨fn', at', bes⟩ := hTrackCR i fn at_ cf
    have hLt : i < cr.size := (Array.getElem?_eq_some_iff.mp at').1
    refine ⟨{ fn' with body := fn'.body.map (rewriteInstruction present) }, ?_, ?_⟩
    · rw [hOutFns, Array.getElem?_append_left (by simp only [Array.size_map]; exact hLt),
        Array.getElem?_map, at']; rfl
    · intro j l block
      have hStayed := bes.stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨hPure, trivial⟩)
      simp only [List.getElem?_map, hStayed, Option.map_some, rewriteInstruction, Instruction.mapCalls,
        List.map_cons, List.map_nil]
  by_cases hIn : present.contains decl = true
  · have hMemP : decl ∈ present := Array.contains_iff_mem.mp hIn
    have hInUS : decl ∈ pureUSizeDecls := by
      rcases pureFixedWidthExt_mem_iff.mp hPure with hFW | hUS
      · have hDisj := Array.all_eq_true_iff_forall_mem.mp fixedWidth_usize_disjoint.1 decl hFW
        have hMemExt : decl ∈ ResidentUSize.externalDeclarations := (Array.mem_filter.mp hMemP).1
        simp at hDisj
        exact absurd hMemExt hDisj
      · exact hUS
    cases hF : emittedHelper decl with
    | none =>
      have hS := emittedHelper_isSome hPure; rw [hF] at hS; cases hS
    | some helper =>
      have hName := (emittedHelper_name hPure hF).2
      have hInFns := emittedHelper_mem_usize hInUS hF
      have hNameIn : (present.map ResidentUSize.externalName).contains helper.name = true := by
        rw [hName, Array.contains_iff_mem]
        exact Array.mem_map_of_mem hMemP
      have hHelperMem : helper ∈ out.functions := by
        rw [hOutFns]
        exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hInFns, hNameIn⟩)
      have hRw : rewriteInstruction present (.call (.declaration decl)) =
          .call (.declaration helper.name) := by
        simp only [rewriteInstruction, Instruction.mapCalls, hIn, ite_true, hName]
      refine ⟨[.call (.declaration helper.name)], .inr ⟨helper, ⟨hPure, hF, rfl⟩,
          emittedHelper_rooted hPure hF hHelperMem,
          by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩⟩, ?_⟩
      intro i fn at_ cf
      obtain ⟨g, atg, hBlk⟩ := hMapBlock i fn at_ cf
      exact ⟨g, atg, fun j l block => by rw [← hRw]; exact hBlk j l block⟩
  · have hRw : rewriteInstruction present (.call (.declaration decl)) = .call (.declaration decl) := by
      have hF : present.contains decl = false := Bool.eq_false_iff.mpr hIn
      simp only [rewriteInstruction, Instruction.mapCalls, hF, Bool.false_eq_true, ite_false]
    refine ⟨[.call (.declaration decl)], .inl rfl, fun i fn at_ cf => ?_⟩
    obtain ⟨g, atg, hBlk⟩ := hMapBlock i fn at_ cf
    exact ⟨g, atg, fun j l block => by rw [← hRw]; exact hBlk j l block⟩

/-- **Complete Step Coverage (`ExtKnown`):**
Every non-`cacheSets`, non-tail-call step in `ResidentLinker.Step` is either
`.fixedWidthAvailable` / `.usizeAvailable` (installing the rooted pure helper)
or leaves every `PureFixedWidthExt` probe block completely untouched. -/
theorem fixedWidth_known (s : ResidentLinker.Step) (hNotCache : s ≠ .cacheSets) :
    ExtKnown FixedWidthMaker PureFixedWidthExt s := by
  intro hPlain decl hPure
  have ofPost : ∀ {step : ResidentLinker.Step},
      (∀ m, Post (fun out => ExtTrack PureFixedWidthExt m.functions out.functions)
        (applyStep false step m)) → ExtDoes FixedWidthMaker decl step :=
    fun h => extDoes_of_extTrack (fun m => Post.imp (h m) (ExtTrack.imp (fun n hn => hn ▸ hPure)))
  cases s with
  | fixedWidthAvailable => exact fixedWidth_does_fixedWidthAvailable hPure
  | usizeAvailable => exact fixedWidth_does_usizeAvailable hPure
  | cacheSets => exact absurd rfl hNotCache
  | directSelfTailCallsRequired | directSelfTailCallsAvailable =>
    simp [isTailCallStep] at hPlain
  | getTag => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_getTag m))
  | isShared => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_isShared m))
  | getObjTagNatAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_getObjTagNat m))
  | readProjections => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_readProjections m))
  | closureProjections => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_closureProjections m))
  | closureMatches => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_closureMatches m))
  | allocator => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_allocator m))
  | constructors => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_constructors m))
  | immediateNaturals => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_literals _ m))
  | partialApplications => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_partialApplications m))
  | setters => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_setters m))
  | increments => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_increments m))
  | releases => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_releases m))
  | tagSetters => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_tagSetters m))
  | scalarBoxesAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_scalarBoxes m))
  | numericStrict => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_numeric m))
  | numericAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_numericAvail m))
  | bigNumeric => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_bigNumeric m))
  | natArithmeticAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_natArith m))
  | stringOperations => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_stringStrict m))
  | stringOperationsAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_stringAvail m))
  | hashAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_hash m))
  | nameAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_name m))
  | stringLiterals => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_literals _ m))
  | fallbacks => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_fallbacks m))
  | fallbacksAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_fallbacksAvail m))
  | floatStrict => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_floatStrict m))
  | floatAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_floatAvail m))
  | arraysStrict => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_arraysStrict m))
  | arraysAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_arraysAvail m))
  | arraysTrustedStrict => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_arraysTrusted m))
  | arraysTrustedAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_arraysAvailTrusted m))
  | byteArraysAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_byteArraysAvail m))
  | byteArraysTrustedAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_byteArraysTrusted m))
  | natModStrict => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_natMod m))
  | natModAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_natModAvail m))
  | natShiftAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_natShift m))
  | platformAvailable => exact ofPost (fun m => by unfold applyStep; exact HelperExports.transform_post (extTrack_platform m))

end ActiveSteps

end ExternalPlacement

end FirTalos.Binary.LinkerFixedWidth
